#include "model_check.hpp"

#include <algorithm>
#include <chrono>
#include <deque>
#include <map>
#include <stdint.h>
#include <stdio.h>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace odin_verify {
namespace vir {
namespace mc_impl {

static uint64_t mc_elapsed_ms(std::chrono::steady_clock::time_point start) {
	std::chrono::steady_clock::time_point now = std::chrono::steady_clock::now();
	return (uint64_t)std::chrono::duration_cast<std::chrono::milliseconds>(now - start).count();
}

static uint64_t mc_mask64(uint32_t w) {
	if (w == 0) return 0;
	if (w >= 64) return ~uint64_t(0);
	return (uint64_t(1) << w) - 1;
}

static U128 mc_u128_mask(U128 v, uint32_t w) {
	if (w == 0) return U128(0, 0);
	if (w < 64) return U128(0, v.lo & mc_mask64(w));
	if (w == 64) return U128(0, v.lo);
	if (w < 128) return U128(v.hi & mc_mask64(w - 64), v.lo);
	return v;
}

static bool mc_u128_sign_bit(U128 v, uint32_t w) {
	if (w == 0) return false;
	if (w <= 64) return ((v.lo >> (w - 1)) & 1ULL) != 0;
	return ((v.hi >> (w - 65)) & 1ULL) != 0;
}

static U128 mc_u128_sext(U128 v, uint32_t src_w, uint32_t dst_w) {
	v = mc_u128_mask(v, src_w);
	if (dst_w <= src_w) return mc_u128_mask(v, dst_w);
	if (!mc_u128_sign_bit(v, src_w)) return v;
	if (src_w < 64) {
		v.lo |= ~mc_mask64(src_w);
		v.hi = ~uint64_t(0);
	} else if (src_w == 64) {
		v.hi = ~uint64_t(0);
	} else if (src_w < 128) {
		v.hi |= ~mc_mask64(src_w - 64);
	}
	return mc_u128_mask(v, dst_w);
}

static U128 mc_u128_add(U128 a, U128 b) {
	uint64_t lo = a.lo + b.lo;
	uint64_t carry = lo < a.lo ? 1ULL : 0ULL;
	return U128(a.hi + b.hi + carry, lo);
}

static U128 mc_u128_neg(U128 a) {
	return mc_u128_add(U128(~a.hi, ~a.lo), U128(0, 1));
}

static U128 mc_u128_sub(U128 a, U128 b) {
	return mc_u128_add(a, mc_u128_neg(b));
}

static U128 mc_u128_shl(U128 a, uint32_t s) {
	if (s >= 128) return U128(0, 0);
	if (s == 0) return a;
	if (s >= 64) return U128(a.lo << (s - 64), 0);
	return U128((a.hi << s) | (a.lo >> (64 - s)), a.lo << s);
}

static U128 mc_u128_lshr(U128 a, uint32_t s) {
	if (s >= 128) return U128(0, 0);
	if (s == 0) return a;
	if (s >= 64) return U128(0, a.hi >> (s - 64));
	return U128(a.hi >> s, (a.lo >> s) | (a.hi << (64 - s)));
}

static U128 mc_u128_ashr(U128 a, uint32_t w, uint32_t s) {
	bool neg = mc_u128_sign_bit(a, w);
	if (s >= w) return neg ? mc_u128_mask(U128(~uint64_t(0), ~uint64_t(0)), w) : U128(0, 0);
	U128 r = mc_u128_lshr(mc_u128_mask(a, w), s);
	if (neg) {
		r = mc_u128_sext(r, w - s, w);
	}
	return r;
}

static bool mc_u128_ult(U128 a, U128 b) {
	return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo;
}

static bool mc_u128_slt(U128 a, U128 b, uint32_t w) {
	bool na = mc_u128_sign_bit(a, w);
	bool nb = mc_u128_sign_bit(b, w);
	if (na != nb) return na;
	return mc_u128_ult(mc_u128_mask(a, w), mc_u128_mask(b, w));
}

static U128 mc_u128_mul(U128 a, U128 b) {
	uint64_t a0 = a.lo & 0xffffffffULL;
	uint64_t a1 = a.lo >> 32;
	uint64_t b0 = b.lo & 0xffffffffULL;
	uint64_t b1 = b.lo >> 32;

	uint64_t p00 = a0 * b0;
	uint64_t p01 = a0 * b1;
	uint64_t p10 = a1 * b0;
	uint64_t p11 = a1 * b1;

	uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
	uint64_t lo = (p00 & 0xffffffffULL) | (mid << 32);
	uint64_t hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
	hi += a.lo * b.hi + a.hi * b.lo;
	return U128(hi, lo);
}

static bool mc_u128_udivmod(U128 a, U128 b, U128 *q_out, U128 *r_out) {
	if (b.is_zero()) return false;
	U128 q(0, 0);
	U128 r(0, 0);
	for (int i = 127; i >= 0; i--) {
		r = mc_u128_shl(r, 1);
		uint64_t bit = (i >= 64) ? ((a.hi >> (i - 64)) & 1ULL) : ((a.lo >> i) & 1ULL);
		r.lo |= bit;
		if (!mc_u128_ult(r, b)) {
			r = mc_u128_sub(r, b);
			if (i >= 64) q.hi |= (uint64_t(1) << (i - 64));
			else q.lo |= (uint64_t(1) << i);
		}
	}
	if (q_out) *q_out = q;
	if (r_out) *r_out = r;
	return true;
}

static uint32_t mc_u128_clz(U128 v, uint32_t w) {
	v = mc_u128_mask(v, w);
	uint32_t count = 0;
	for (int i = (int)w - 1; i >= 0; i--) {
		uint64_t bit = (i >= 64) ? ((v.hi >> (i - 64)) & 1ULL) : ((v.lo >> i) & 1ULL);
		if (bit) break;
		count++;
	}
	return count;
}

static uint32_t mc_u128_ctz(U128 v, uint32_t w) {
	v = mc_u128_mask(v, w);
	uint32_t count = 0;
	for (uint32_t i = 0; i < w; i++) {
		uint64_t bit = (i >= 64) ? ((v.hi >> (i - 64)) & 1ULL) : ((v.lo >> i) & 1ULL);
		if (bit) break;
		count++;
	}
	return count;
}

static uint32_t mc_u128_popcount(U128 v, uint32_t w) {
	v = mc_u128_mask(v, w);
	uint32_t count = 0;
	for (uint32_t i = 0; i < w; i++) {
		uint64_t bit = (i >= 64) ? ((v.hi >> (i - 64)) & 1ULL) : ((v.lo >> i) & 1ULL);
		if (bit) count++;
	}
	return count;
}

static std::string mc_u128_dec(U128 v) {
	if (v.is_zero()) return "0";
	std::string rev;
	while (!v.is_zero()) {
		uint64_t rem = 0;
		uint64_t parts[4] = {v.hi >> 32, v.hi & 0xffffffffULL, v.lo >> 32, v.lo & 0xffffffffULL};
		for (int i = 0; i < 4; i++) {
			uint64_t cur = (rem << 32) | parts[i];
			parts[i] = cur / 10ULL;
			rem = cur % 10ULL;
		}
		v.hi = (parts[0] << 32) | parts[1];
		v.lo = (parts[2] << 32) | parts[3];
		rev.push_back((char)('0' + rem));
	}
	return std::string(rev.rbegin(), rev.rend());
}

static bool mc_parse_dec_u128(const std::string &s, bool *neg_out, U128 *val_out) {
	if (s.empty()) return false;
	size_t idx = 0;
	bool neg = false;
	if (s[0] == '-') {
		neg = true;
		idx = 1;
	}
	if (idx >= s.size()) return false;
	U128 v(0, 0);
	for (; idx < s.size(); idx++) {
		char c = s[idx];
		if (c < '0' || c > '9') return false;
		U128 t1 = mc_u128_mul(v, U128(0, 10));
		v = mc_u128_add(t1, U128(0, (uint64_t)(c - '0')));
	}
	*neg_out = neg;
	*val_out = v;
	return true;
}

static U128 mc_u128_max(uint32_t w, bool is_signed) {
	if (w == 0) return U128(0, 0);
	if (!is_signed) return mc_u128_mask(U128(~uint64_t(0), ~uint64_t(0)), w);
	return mc_u128_mask(U128(~uint64_t(0), ~uint64_t(0)), w - 1);
}

static U128 mc_u128_min_signed(uint32_t w) {
	if (w == 0) return U128(0, 0);
	return mc_u128_shl(U128(0, 1), w - 1);
}

static const Type &mc_unwrap_ref(const Type &t) {
	const Type *cur = &t;
	while (cur->kind == TY_REF && cur->elem) {
		cur = cur->elem.get();
	}
	return *cur;
}

struct McValue {
	enum Kind {
		MV_UNIT = 0,
		MV_BOOL,
		MV_BV,
		MV_INT,
		MV_ENUM,
		MV_STRUCT,
		MV_UNION,
		MV_SLICE,
	};

	Kind kind;
	bool b;
	U128 bv;
	uint32_t bv_width;
	bool is_signed;
	int64_t iv;
	std::string type_name;
	std::vector<std::pair<std::string, McValue>> fields;
	int union_tag;
	std::vector<McValue> elems;
	uint64_t cap;
	Type type;

	McValue() : kind(MV_UNIT), b(false), bv_width(0), is_signed(false), iv(0), union_tag(0), cap(0) {}

	static McValue make_unit() { return McValue(); }
	static McValue make_bool(bool v) {
		McValue r; r.kind = MV_BOOL; r.b = v; r.type = Type::make_bool(); return r;
	}
	static McValue make_bv(U128 v, uint32_t w, bool s) {
		McValue r; r.kind = MV_BV; r.bv = mc_u128_mask(v, w); r.bv_width = w; r.is_signed = s;
		r.type = Type::make_bv(w, s); return r;
	}
	static McValue make_int(int64_t v) {
		McValue r; r.kind = MV_INT; r.iv = v; r.type = Type::make_math_int(); return r;
	}
	static McValue make_enum(const std::string &name, U128 v, uint32_t w, bool s) {
		McValue r; r.kind = MV_ENUM; r.type_name = name; r.bv = mc_u128_mask(v, w);
		r.bv_width = w; r.is_signed = s; r.type = Type::make_enum(name, w, s); return r;
	}

	bool as_bv(U128 *out, uint32_t *w_out, bool *s_out) const {
		if (kind == MV_BV || kind == MV_ENUM) {
			if (out) *out = bv;
			if (w_out) *w_out = bv_width;
			if (s_out) *s_out = is_signed;
			return true;
		}
		if (kind == MV_INT) {
			if (out) *out = iv < 0 ? U128(~uint64_t(0), (uint64_t)iv) : U128(0, (uint64_t)iv);
			if (w_out) *w_out = 64;
			if (s_out) *s_out = true;
			return true;
		}
		return false;
	}

	int64_t as_int64() const {
		if (kind == MV_INT) return iv;
		if (kind == MV_BV || kind == MV_ENUM) {
			if (is_signed && bv_width > 0 && bv_width < 64 && mc_u128_sign_bit(bv, bv_width)) {
				return (int64_t)(bv.lo | ~mc_mask64(bv_width));
			}
			return (int64_t)bv.lo;
		}
		if (kind == MV_BOOL) return b ? 1 : 0;
		return 0;
	}

	bool equals(const McValue &o) const {
		if (kind != o.kind) return false;
		switch (kind) {
		case MV_UNIT: return true;
		case MV_BOOL: return b == o.b;
		case MV_BV:
		case MV_ENUM: return bv == o.bv && bv_width == o.bv_width && type_name == o.type_name;
		case MV_INT: return iv == o.iv;
		case MV_STRUCT:
			if (type_name != o.type_name || fields.size() != o.fields.size()) return false;
			for (size_t i = 0; i < fields.size(); i++) {
				if (fields[i].first != o.fields[i].first || !fields[i].second.equals(o.fields[i].second)) return false;
			}
			return true;
		case MV_UNION:
			if (type_name != o.type_name || union_tag != o.union_tag || elems.size() != o.elems.size()) return false;
			for (size_t i = 0; i < elems.size(); i++) {
				if (!elems[i].equals(o.elems[i])) return false;
			}
			return true;
		case MV_SLICE:
			if (elems.size() != o.elems.size()) return false;
			for (size_t i = 0; i < elems.size(); i++) {
				if (!elems[i].equals(o.elems[i])) return false;
			}
			return true;
		}
		return false;
	}
};

static std::string mc_format_bv(U128 v, uint32_t w, bool s) {
	v = mc_u128_mask(v, w);
	if (s && mc_u128_sign_bit(v, w)) {
		U128 mag = mc_u128_mask(mc_u128_neg(v), w);
		return "-" + mc_u128_dec(mag);
	}
	return mc_u128_dec(v);
}

static std::string mc_format_value(const Program &prog, const McValue &v) {
	char buf[64];
	switch (v.kind) {
	case McValue::MV_UNIT: return "{}";
	case McValue::MV_BOOL: return v.b ? "true" : "false";
	case McValue::MV_BV: return mc_format_bv(v.bv, v.bv_width, v.is_signed);
	case McValue::MV_INT:
		snprintf(buf, sizeof(buf), "%lld", (long long)v.iv);
		return buf;
	case McValue::MV_ENUM: {
		const EnumDef *def = prog.find_enum(v.type_name);
		if (def) {
			int64_t dv = v.as_int64();
			for (size_t i = 0; i < def->variants.size(); i++) {
				if (def->variants[i].value == dv) {
					return "." + def->variants[i].name;
				}
			}
		}
		return v.type_name + "(" + mc_format_bv(v.bv, v.bv_width, v.is_signed) + ")";
	}
	case McValue::MV_STRUCT: {
		std::string out = v.type_name + "{";
		for (size_t i = 0; i < v.fields.size(); i++) {
			if (i > 0) out += ", ";
			out += v.fields[i].first + " = " + mc_format_value(prog, v.fields[i].second);
		}
		out += "}";
		return out;
	}
	case McValue::MV_UNION: {
		snprintf(buf, sizeof(buf), "%d", v.union_tag);
		std::string out = v.type_name + "{tag=" + buf;
		if (!v.elems.empty()) {
			out += ", payload=" + mc_format_value(prog, v.elems[0]);
		}
		out += "}";
		return out;
	}
	case McValue::MV_SLICE: {
		snprintf(buf, sizeof(buf), "%zu", v.elems.size());
		std::string out = "[len=" + std::string(buf);
		for (size_t i = 0; i < v.elems.size() && i < 8; i++) {
			out += ", " + mc_format_value(prog, v.elems[i]);
		}
		if (v.elems.size() > 8) out += ", ...";
		out += "]";
		return out;
	}
	}
	return "?";
}

static void mc_serialize_value(const McValue &v, std::string *out) {
	char buf[96];
	switch (v.kind) {
	case McValue::MV_UNIT:
		out->append("U;");
		break;
	case McValue::MV_BOOL:
		out->append(v.b ? "B1;" : "B0;");
		break;
	case McValue::MV_BV:
		snprintf(buf, sizeof(buf), "V%u:%llx:%llx;", v.bv_width, (unsigned long long)v.bv.hi, (unsigned long long)v.bv.lo);
		out->append(buf);
		break;
	case McValue::MV_INT:
		snprintf(buf, sizeof(buf), "I%lld;", (long long)v.iv);
		out->append(buf);
		break;
	case McValue::MV_ENUM:
		snprintf(buf, sizeof(buf), "E%s:%llx:%llx;", v.type_name.c_str(), (unsigned long long)v.bv.hi, (unsigned long long)v.bv.lo);
		out->append(buf);
		break;
	case McValue::MV_STRUCT:
		out->append("S" + v.type_name + "{");
		for (size_t i = 0; i < v.fields.size(); i++) {
			out->append(v.fields[i].first + "=");
			mc_serialize_value(v.fields[i].second, out);
		}
		out->append("}");
		break;
	case McValue::MV_UNION:
		snprintf(buf, sizeof(buf), "N%s:%d{", v.type_name.c_str(), v.union_tag);
		out->append(buf);
		if (!v.elems.empty()) mc_serialize_value(v.elems[0], out);
		out->append("}");
		break;
	case McValue::MV_SLICE:
		snprintf(buf, sizeof(buf), "L%zu[", v.elems.size());
		out->append(buf);
		for (size_t i = 0; i < v.elems.size(); i++) {
			mc_serialize_value(v.elems[i], out);
		}
		out->append("]");
		break;
	}
}

static McValue mc_default_value(const Program &prog, const Type &t_in, int depth = 0) {
	if (depth > 6) return McValue::make_unit();
	const Type &t = mc_unwrap_ref(t_in);
	switch (t.kind) {
	case TY_UNIT: return McValue::make_unit();
	case TY_BOOL: return McValue::make_bool(false);
	case TY_MATH_INT: return McValue::make_int(0);
	case TY_BV: return McValue::make_bv(U128(0, 0), t.bv_width, t.is_signed);
	case TY_BIT_SET: return McValue::make_bv(U128(0, 0), t.bv_width, false);
	case TY_FLOAT: return McValue::make_bv(U128(0, 0), t.bv_width > 0 ? t.bv_width : 64, false);
	case TY_ENUM: {
		const EnumDef *def = prog.find_enum(t.name);
		if (def && !def->variants.empty()) {
			return McValue::make_enum(t.name, U128(0, (uint64_t)def->variants[0].value), def->bv_width, def->is_signed);
		}
		return McValue::make_enum(t.name, U128(0, 0), t.bv_width > 0 ? t.bv_width : 64, t.is_signed);
	}
	case TY_STRUCT: {
		McValue r;
		r.kind = McValue::MV_STRUCT;
		r.type_name = t.name;
		r.type = t;
		const StructDef *def = prog.find_struct(t.name);
		if (def) {
			for (size_t i = 0; i < def->fields.size(); i++) {
				r.fields.push_back(std::make_pair(def->fields[i].name, mc_default_value(prog, def->fields[i].type, depth + 1)));
			}
		}
		return r;
	}
	case TY_UNION: {
		McValue r;
		r.kind = McValue::MV_UNION;
		r.type_name = t.name;
		r.type = t;
		r.union_tag = 0;
		const UnionDef *def = prog.find_union(t.name);
		if (def && !def->variants.empty()) {
			r.elems.push_back(mc_default_value(prog, def->variants[0], depth + 1));
		}
		return r;
	}
	case TY_SLICE:
	case TY_DYN_ARRAY: {
		McValue r;
		r.kind = McValue::MV_SLICE;
		r.type = t;
		r.cap = 0;
		return r;
	}
	case TY_FIXED_ARRAY: {
		McValue r;
		r.kind = McValue::MV_SLICE;
		r.type = t;
		r.cap = t.array_len;
		if (t.elem) {
			McValue dv = mc_default_value(prog, *t.elem, depth + 1);
			uint64_t n = t.array_len > 64 ? 64 : t.array_len;
			r.elems.assign((size_t)n, dv);
		}
		return r;
	}
	case TY_MAP:
	case TY_REF:
		return McValue::make_unit();
	}
	return McValue::make_unit();
}

static void mc_add_unique_bv(std::vector<McValue> *out, U128 v, uint32_t w, bool s) {
	v = mc_u128_mask(v, w);
	for (size_t i = 0; i < out->size(); i++) {
		if ((*out)[i].bv == v) return;
	}
	out->push_back(McValue::make_bv(v, w, s));
}

static std::vector<McValue> mc_gen_domain(const Program &prog, const Type &t_in, uint64_t max_len, int depth = 0) {
	std::vector<McValue> out;
	if (depth > 4) {
		out.push_back(mc_default_value(prog, t_in, depth));
		return out;
	}
	const Type &t = mc_unwrap_ref(t_in);
	switch (t.kind) {
	case TY_UNIT:
		out.push_back(McValue::make_unit());
		return out;
	case TY_BOOL:
		out.push_back(McValue::make_bool(false));
		out.push_back(McValue::make_bool(true));
		return out;
	case TY_ENUM: {
		const EnumDef *def = prog.find_enum(t.name);
		if (def && !def->variants.empty()) {
			for (size_t i = 0; i < def->variants.size(); i++) {
				out.push_back(McValue::make_enum(t.name, U128(0, (uint64_t)def->variants[i].value), def->bv_width, def->is_signed));
			}
			return out;
		}
		out.push_back(mc_default_value(prog, t));
		return out;
	}
	case TY_BV: {
		uint32_t w = t.bv_width;
		if (w == 0) {
			out.push_back(McValue::make_bv(U128(0, 0), 0, t.is_signed));
			return out;
		}
		if (w <= 4) {
			uint64_t count = uint64_t(1) << w;
			for (uint64_t i = 0; i < count; i++) {
				out.push_back(McValue::make_bv(U128(0, i), w, t.is_signed));
			}
			return out;
		}
		for (uint64_t i = 0; i <= 7; i++) {
			mc_add_unique_bv(&out, U128(0, i), w, t.is_signed);
		}
		U128 max_v = mc_u128_max(w, t.is_signed);
		mc_add_unique_bv(&out, mc_u128_sub(max_v, U128(0, 1)), w, t.is_signed);
		mc_add_unique_bv(&out, max_v, w, t.is_signed);
		if (t.is_signed) {
			U128 min_v = mc_u128_min_signed(w);
			mc_add_unique_bv(&out, min_v, w, t.is_signed);
			mc_add_unique_bv(&out, mc_u128_add(min_v, U128(0, 1)), w, t.is_signed);
			mc_add_unique_bv(&out, mc_u128_neg(U128(0, 1)), w, t.is_signed);
			mc_add_unique_bv(&out, mc_u128_neg(U128(0, 2)), w, t.is_signed);
		}
		return out;
	}
	case TY_MATH_INT: {
		static const int64_t vals[] = {-2, -1, 0, 1, 2, 3, 7};
		for (size_t i = 0; i < sizeof(vals) / sizeof(vals[0]); i++) {
			out.push_back(McValue::make_int(vals[i]));
		}
		return out;
	}
	case TY_BIT_SET: {
		uint32_t w = t.bv_width > 0 ? t.bv_width : 64;
		mc_add_unique_bv(&out, U128(0, 0), w, false);
		uint32_t bits = w > 4 ? 4 : w;
		for (uint32_t i = 0; i < bits; i++) {
			mc_add_unique_bv(&out, mc_u128_shl(U128(0, 1), i), w, false);
		}
		mc_add_unique_bv(&out, mc_u128_max(w, false), w, false);
		return out;
	}
	case TY_FLOAT: {
		uint32_t w = t.bv_width > 0 ? t.bv_width : 64;
		mc_add_unique_bv(&out, U128(0, 0), w, false);
		return out;
	}
	case TY_STRUCT: {
		const StructDef *def = prog.find_struct(t.name);
		if (!def || def->fields.empty()) {
			out.push_back(mc_default_value(prog, t));
			return out;
		}
		McValue base;
		base.kind = McValue::MV_STRUCT;
		base.type_name = t.name;
		base.type = t;
		out.push_back(base);
		for (size_t i = 0; i < def->fields.size(); i++) {
			std::vector<McValue> fdom = mc_gen_domain(prog, def->fields[i].type, max_len, depth + 1);
			std::vector<McValue> next;
			for (size_t j = 0; j < out.size() && next.size() < 64; j++) {
				for (size_t k = 0; k < fdom.size() && next.size() < 64; k++) {
					McValue s = out[j];
					s.fields.push_back(std::make_pair(def->fields[i].name, fdom[k]));
					next.push_back(std::move(s));
				}
			}
			out.swap(next);
		}
		return out;
	}
	case TY_UNION: {
		const UnionDef *def = prog.find_union(t.name);
		if (!def || def->variants.empty()) {
			out.push_back(mc_default_value(prog, t));
			return out;
		}
		for (size_t i = 0; i < def->variants.size() && out.size() < 64; i++) {
			std::vector<McValue> vdom = mc_gen_domain(prog, def->variants[i], max_len, depth + 1);
			for (size_t j = 0; j < vdom.size() && out.size() < 64; j++) {
				McValue u;
				u.kind = McValue::MV_UNION;
				u.type_name = t.name;
				u.type = t;
				u.union_tag = (int)i;
				u.elems.push_back(vdom[j]);
				out.push_back(std::move(u));
			}
		}
		return out;
	}
	case TY_SLICE:
	case TY_DYN_ARRAY: {
		uint64_t limit = max_len > 0 ? max_len : 3;
		if (limit > 8) limit = 8;
		std::vector<McValue> edom;
		if (t.elem) {
			edom = mc_gen_domain(prog, *t.elem, 2, depth + 1);
		} else {
			edom.push_back(McValue::make_unit());
		}
		if (edom.size() > 4) {
			edom.resize(4);
		}
		McValue empty;
		empty.kind = McValue::MV_SLICE;
		empty.type = t;
		out.push_back(empty);
		std::vector<McValue> cur_level;
		cur_level.push_back(empty);
		for (uint64_t len = 1; len <= limit && out.size() < 64; len++) {
			std::vector<McValue> next_level;
			for (size_t j = 0; j < cur_level.size() && out.size() < 64; j++) {
				for (size_t k = 0; k < edom.size() && out.size() < 64; k++) {
					McValue s = cur_level[j];
					s.elems.push_back(edom[k]);
					s.cap = s.elems.size();
					out.push_back(s);
					next_level.push_back(std::move(s));
				}
			}
			cur_level.swap(next_level);
		}
		return out;
	}
	case TY_FIXED_ARRAY: {
		out.push_back(mc_default_value(prog, t));
		return out;
	}
	case TY_REF:
		out.push_back(McValue::make_unit());
		return out;
	}
	out.push_back(McValue::make_unit());
	return out;
}

struct McEvalError {
	bool has_error;
	bool is_violation;
	ObligationKind violation_kind;
	std::string message;
	McEvalError() : has_error(false), is_violation(false), violation_kind(OB_ASSERT) {}
	void set_err(const std::string &m) {
		if (!has_error) { has_error = true; is_violation = false; message = m; }
	}
	void set_violation(ObligationKind k, const std::string &m) {
		if (!has_error) { has_error = true; is_violation = true; violation_kind = k; message = m; }
	}
};

static McValue mc_eval_cast(const Program &prog, const McValue &v, const Type &dst_in) {
	const Type &dst = mc_unwrap_ref(dst_in);
	if (dst.kind == TY_BOOL) {
		if (v.kind == McValue::MV_BOOL) return v;
		if (v.kind == McValue::MV_INT) return McValue::make_bool(v.iv != 0);
		U128 bv;
		if (v.as_bv(&bv, nullptr, nullptr)) return McValue::make_bool(!bv.is_zero());
		return McValue::make_bool(false);
	}
	if (dst.kind == TY_MATH_INT) {
		return McValue::make_int(v.as_int64());
	}
	if (dst.kind == TY_BV || dst.kind == TY_BIT_SET) {
		if (v.kind == McValue::MV_BOOL) {
			return McValue::make_bv(U128(0, v.b ? 1ULL : 0ULL), dst.bv_width, dst.is_signed);
		}
		U128 bv;
		uint32_t sw = 64;
		bool ss = false;
		if (v.as_bv(&bv, &sw, &ss)) {
			U128 res = ss ? mc_u128_sext(bv, sw, dst.bv_width) : mc_u128_mask(bv, dst.bv_width);
			return McValue::make_bv(res, dst.bv_width, dst.is_signed);
		}
		return McValue::make_bv(U128(0, 0), dst.bv_width, dst.is_signed);
	}
	if (dst.kind == TY_ENUM) {
		const EnumDef *def = prog.find_enum(dst.name);
		uint32_t dw = def ? def->bv_width : (dst.bv_width > 0 ? dst.bv_width : 64);
		bool ds = def ? def->is_signed : dst.is_signed;
		U128 bv;
		uint32_t sw = 64;
		bool ss = false;
		v.as_bv(&bv, &sw, &ss);
		U128 res = ss ? mc_u128_sext(bv, sw, dw) : mc_u128_mask(bv, dw);
		return McValue::make_enum(dst.name, res, dw, ds);
	}
	return v;
}

static std::vector<McValue> mc_eval_expr(
	const Program &prog,
	const ExprPtr &e,
	const std::map<std::string, McValue> &env,
	std::vector<std::string> *inline_stack,
	McEvalError *err
) {
	std::vector<McValue> res;
	if (!e) {
		err->set_err("null expression in explicit model checker");
		return res;
	}
	switch (e->kind) {
	case EX_BOOL_LIT:
		res.push_back(McValue::make_bool(e->bool_val));
		return res;
	case EX_BV_LIT:
		res.push_back(McValue::make_bv(e->bv_val, e->type.bv_width, e->type.is_signed));
		return res;
	case EX_INT_LIT: {
		bool neg = false;
		U128 v;
		if (!mc_parse_dec_u128(e->int_str, &neg, &v)) {
			err->set_err("invalid integer literal: " + e->int_str);
			return res;
		}
		int64_t iv = 0;
		if (neg) {
			iv = (v.lo == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)v.lo;
		} else {
			iv = (int64_t)v.lo;
		}
		res.push_back(McValue::make_int(iv));
		return res;
	}
	case EX_VAR: {
		std::map<std::string, McValue>::const_iterator it = env.find(e->name);
		if (it == env.end()) {
			err->set_err("unbound variable in explicit model checker: " + e->name);
			return res;
		}
		res.push_back(it->second);
		return res;
	}
	case EX_OLD: {
		if (e->args.size() != 1) {
			err->set_err("EX_OLD requires 1 argument");
			return res;
		}
		if (e->args[0]->kind == EX_VAR) {
			std::map<std::string, McValue>::const_iterator it = env.find("old_" + e->args[0]->name);
			if (it != env.end()) {
				res.push_back(it->second);
				return res;
			}
		}
		return mc_eval_expr(prog, e->args[0], env, inline_stack, err);
	}
	case EX_ANY:
		return mc_gen_domain(prog, e->type, e->max_len, 0);
	case EX_LEN_CONST: {
		uint64_t lv = e->max_len != 0 ? e->max_len : e->bv_val.lo;
		res.push_back(mc_eval_cast(prog, McValue::make_bv(U128(0, lv), 64, true), e->type));
		return res;
	}
	case EX_UNARY: {
		if (e->args.size() != 1) {
			err->set_err("EX_UNARY requires 1 argument");
			return res;
		}
		std::vector<McValue> avs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < avs.size(); i++) {
			const McValue &a = avs[i];
			switch (e->uop) {
			case UOP_NOT:
				if (a.kind == McValue::MV_BOOL) res.push_back(McValue::make_bool(!a.b));
				else {
					U128 bv; a.as_bv(&bv, nullptr, nullptr);
					res.push_back(McValue::make_bool(bv.is_zero()));
				}
				break;
			case UOP_BV_NOT: {
				U128 bv; uint32_t w = 64; bool s = false;
				a.as_bv(&bv, &w, &s);
				res.push_back(McValue::make_bv(U128(~bv.hi, ~bv.lo), w, s));
				break;
			}
			case UOP_NEG:
				if (a.kind == McValue::MV_INT) res.push_back(McValue::make_int(-a.iv));
				else {
					U128 bv; uint32_t w = 64; bool s = false;
					a.as_bv(&bv, &w, &s);
					res.push_back(McValue::make_bv(mc_u128_neg(bv), w, s));
				}
				break;
			case UOP_ABS:
				if (a.kind == McValue::MV_INT) res.push_back(McValue::make_int(a.iv < 0 ? -a.iv : a.iv));
				else {
					U128 bv; uint32_t w = 64; bool s = false;
					a.as_bv(&bv, &w, &s);
					U128 r = mc_u128_sign_bit(bv, w) ? mc_u128_neg(bv) : bv;
					res.push_back(McValue::make_bv(r, w, s));
				}
				break;
			case UOP_CLZ: {
				U128 bv; uint32_t w = 64; bool s = false;
				a.as_bv(&bv, &w, &s);
				uint32_t c = mc_u128_clz(bv, w);
				res.push_back(mc_eval_cast(prog, McValue::make_bv(U128(0, c), w, false), e->type));
				break;
			}
			case UOP_CTZ: {
				U128 bv; uint32_t w = 64; bool s = false;
				a.as_bv(&bv, &w, &s);
				uint32_t c = mc_u128_ctz(bv, w);
				res.push_back(mc_eval_cast(prog, McValue::make_bv(U128(0, c), w, false), e->type));
				break;
			}
			case UOP_POPCOUNT: {
				U128 bv; uint32_t w = 64; bool s = false;
				a.as_bv(&bv, &w, &s);
				uint32_t c = mc_u128_popcount(bv, w);
				res.push_back(mc_eval_cast(prog, McValue::make_bv(U128(0, c), w, false), e->type));
				break;
			}
			case UOP_BITREV: {
				U128 bv; uint32_t w = 64; bool s = false;
				a.as_bv(&bv, &w, &s);
				U128 out_v(0, 0);
				for (uint32_t bi = 0; bi < w && bi < 128; bi++) {
					bool bit = (bi < 64) ? (((bv.lo >> bi) & 1ULL) != 0) : (((bv.hi >> (bi - 64)) & 1ULL) != 0);
					if (bit) {
						uint32_t dst_b = (w - 1) - bi;
						if (dst_b < 64) out_v.lo |= (1ULL << dst_b);
						else out_v.hi |= (1ULL << (dst_b - 64));
					}
				}
				res.push_back(mc_eval_cast(prog, McValue::make_bv(out_v, w, false), e->type));
				break;
			}
			case UOP_BSWAP: {
				U128 bv; uint32_t w = 64; bool s = false;
				a.as_bv(&bv, &w, &s);
				uint32_t nbytes = w / 8;
				U128 out_v(0, 0);
				for (uint32_t i = 0; i < nbytes && i < 16; i++) {
					uint8_t byte = (i < 8) ? (uint8_t)((bv.lo >> (i * 8)) & 0xFFULL) : (uint8_t)((bv.hi >> ((i - 8) * 8)) & 0xFFULL);
					uint32_t di = nbytes - 1 - i;
					if (di < 8) out_v.lo |= ((uint64_t)byte << (di * 8));
					else out_v.hi |= ((uint64_t)byte << ((di - 8) * 8));
				}
				res.push_back(mc_eval_cast(prog, McValue::make_bv(out_v, w, false), e->type));
				break;
			}
			}
		}
		return res;
	}
	case EX_BINARY: {
		if (e->args.size() != 2) {
			err->set_err("EX_BINARY requires 2 arguments");
			return res;
		}
		std::vector<McValue> avs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> bvs = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < avs.size(); i++) {
			for (size_t j = 0; j < bvs.size(); j++) {
				const McValue &a = avs[i];
				const McValue &b = bvs[j];
				switch (e->bop) {
				case BOP_AND:     res.push_back(McValue::make_bool(a.b && b.b)); break;
				case BOP_OR:      res.push_back(McValue::make_bool(a.b || b.b)); break;
				case BOP_IMPLIES: res.push_back(McValue::make_bool(!a.b || b.b)); break;
				case BOP_EQ:
				case BOP_NE: {
					bool eq = false;
					if (a.kind == b.kind && a.kind != McValue::MV_BV && a.kind != McValue::MV_ENUM) {
						eq = a.equals(b);
					} else {
						U128 ua, ub; uint32_t wa = 64, wb = 64; bool sa = false, sb = false;
						if (a.as_bv(&ua, &wa, &sa) && b.as_bv(&ub, &wb, &sb)) {
							uint32_t mw = wa > wb ? wa : wb;
							ua = sa ? mc_u128_sext(ua, wa, mw) : mc_u128_mask(ua, mw);
							ub = sb ? mc_u128_sext(ub, wb, mw) : mc_u128_mask(ub, mw);
							eq = (ua == ub);
						} else {
							eq = a.equals(b);
						}
					}
					res.push_back(McValue::make_bool(e->bop == BOP_EQ ? eq : !eq));
					break;
				}
				case BOP_INT_ADD: res.push_back(McValue::make_int(a.as_int64() + b.as_int64())); break;
				case BOP_INT_SUB: res.push_back(McValue::make_int(a.as_int64() - b.as_int64())); break;
				case BOP_INT_MUL: res.push_back(McValue::make_int(a.as_int64() * b.as_int64())); break;
				case BOP_INT_DIV: {
					int64_t av = a.as_int64();
					int64_t bv = b.as_int64();
					if (bv == 0) { err->set_violation(OB_DIV_ZERO, "division by zero"); return res; }
					if (av == INT64_MIN && bv == -1) { err->set_violation(OB_OVERFLOW, "signed integer division overflow"); return res; }
					res.push_back(McValue::make_int(av / bv));
					break;
				}
				case BOP_INT_MOD: {
					int64_t av = a.as_int64();
					int64_t bv = b.as_int64();
					if (bv == 0) { err->set_violation(OB_DIV_ZERO, "modulo by zero"); return res; }
					if (av == INT64_MIN && bv == -1) { res.push_back(McValue::make_int(0)); break; }
					res.push_back(McValue::make_int(av % bv));
					break;
				}
				case BOP_INT_LT: res.push_back(McValue::make_bool(a.as_int64() < b.as_int64())); break;
				case BOP_INT_LE: res.push_back(McValue::make_bool(a.as_int64() <= b.as_int64())); break;
				case BOP_INT_GT: res.push_back(McValue::make_bool(a.as_int64() > b.as_int64())); break;
				case BOP_INT_GE: res.push_back(McValue::make_bool(a.as_int64() >= b.as_int64())); break;
				default: {
					U128 ua, ub; uint32_t wa = 64, wb = 64; bool sa = false, sb = false;
					a.as_bv(&ua, &wa, &sa);
					b.as_bv(&ub, &wb, &sb);
					uint32_t mw = wa > wb ? wa : wb;
					bool is_s = (e->bop == BOP_SDIV || e->bop == BOP_SREM ||
					             e->bop == BOP_SLT || e->bop == BOP_SLE ||
					             e->bop == BOP_SGT || e->bop == BOP_SGE);
					if (e->bop != BOP_SHL && e->bop != BOP_LSHR && e->bop != BOP_ASHR) {
						ua = sa ? mc_u128_sext(ua, wa, mw) : mc_u128_mask(ua, mw);
						ub = sb ? mc_u128_sext(ub, wb, mw) : mc_u128_mask(ub, mw);
					}
					uint32_t rw = e->type.kind == TY_BV ? e->type.bv_width : mw;
					bool rs = e->type.kind == TY_BV ? e->type.is_signed : (is_s || sa);
					switch (e->bop) {
					case BOP_ADD:         res.push_back(McValue::make_bv(mc_u128_add(ua, ub), rw, rs)); break;
					case BOP_SUB:         res.push_back(McValue::make_bv(mc_u128_sub(ua, ub), rw, rs)); break;
					case BOP_MUL:         res.push_back(McValue::make_bv(mc_u128_mul(ua, ub), rw, rs)); break;
					case BOP_BIT_AND:     res.push_back(McValue::make_bv(U128(ua.hi & ub.hi, ua.lo & ub.lo), rw, rs)); break;
					case BOP_BIT_OR:      res.push_back(McValue::make_bv(U128(ua.hi | ub.hi, ua.lo | ub.lo), rw, rs)); break;
					case BOP_BIT_XOR:     res.push_back(McValue::make_bv(U128(ua.hi ^ ub.hi, ua.lo ^ ub.lo), rw, rs)); break;
					case BOP_BIT_AND_NOT: res.push_back(McValue::make_bv(U128(ua.hi & ~ub.hi, ua.lo & ~ub.lo), rw, rs)); break;
					case BOP_SHL: {
						uint32_t sh = (ub.hi != 0 || ub.lo >= wa) ? wa : (uint32_t)ub.lo;
						res.push_back(McValue::make_bv(mc_u128_shl(ua, sh), rw, sa));
						break;
					}
					case BOP_LSHR: {
						uint32_t sh = (ub.hi != 0 || ub.lo >= wa) ? wa : (uint32_t)ub.lo;
						res.push_back(McValue::make_bv(mc_u128_lshr(mc_u128_mask(ua, wa), sh), rw, sa));
						break;
					}
					case BOP_ASHR: {
						uint32_t sh = (ub.hi != 0 || ub.lo >= wa) ? wa : (uint32_t)ub.lo;
						res.push_back(McValue::make_bv(mc_u128_ashr(ua, wa, sh), rw, sa));
						break;
					}
					case BOP_UDIV: {
						U128 q, r;
						if (!mc_u128_udivmod(ua, ub, &q, &r)) { err->set_violation(OB_DIV_ZERO, "division by zero"); return res; }
						res.push_back(McValue::make_bv(q, rw, false));
						break;
					}
					case BOP_UREM: {
						U128 q, r;
						if (!mc_u128_udivmod(ua, ub, &q, &r)) { err->set_violation(OB_DIV_ZERO, "remainder by zero"); return res; }
						res.push_back(McValue::make_bv(r, rw, false));
						break;
					}
					case BOP_SDIV: {
						if (ub.is_zero()) { err->set_violation(OB_DIV_ZERO, "signed division by zero"); return res; }
						bool na = mc_u128_sign_bit(ua, mw);
						bool nb = mc_u128_sign_bit(ub, mw);
						U128 aa = na ? mc_u128_mask(mc_u128_neg(ua), mw) : ua;
						U128 ab = nb ? mc_u128_mask(mc_u128_neg(ub), mw) : ub;
						U128 q, r;
						mc_u128_udivmod(aa, ab, &q, &r);
						if (na != nb) q = mc_u128_neg(q);
						res.push_back(McValue::make_bv(q, rw, true));
						break;
					}
					case BOP_SREM: {
						if (ub.is_zero()) { err->set_violation(OB_DIV_ZERO, "signed remainder by zero"); return res; }
						bool na = mc_u128_sign_bit(ua, mw);
						bool nb = mc_u128_sign_bit(ub, mw);
						U128 aa = na ? mc_u128_mask(mc_u128_neg(ua), mw) : ua;
						U128 ab = nb ? mc_u128_mask(mc_u128_neg(ub), mw) : ub;
						U128 q, r;
						mc_u128_udivmod(aa, ab, &q, &r);
						if (na) r = mc_u128_neg(r);
						res.push_back(McValue::make_bv(r, rw, true));
						break;
					}
					case BOP_ULT: res.push_back(McValue::make_bool(mc_u128_ult(ua, ub))); break;
					case BOP_ULE: res.push_back(McValue::make_bool(!mc_u128_ult(ub, ua))); break;
					case BOP_UGT: res.push_back(McValue::make_bool(mc_u128_ult(ub, ua))); break;
					case BOP_UGE: res.push_back(McValue::make_bool(!mc_u128_ult(ua, ub))); break;
					case BOP_SLT: res.push_back(McValue::make_bool(mc_u128_slt(ua, ub, mw))); break;
					case BOP_SLE: res.push_back(McValue::make_bool(!mc_u128_slt(ub, ua, mw))); break;
					case BOP_SGT: res.push_back(McValue::make_bool(mc_u128_slt(ub, ua, mw))); break;
					case BOP_SGE: res.push_back(McValue::make_bool(!mc_u128_slt(ua, ub, mw))); break;
					default:
						err->set_err("unhandled binary op in explicit model checker");
						return res;
					}
					break;
				}
				}
			}
		}
		return res;
	}
	case EX_ITE: {
		if (e->args.size() != 3) { err->set_err("EX_ITE requires 3 args"); return res; }
		std::vector<McValue> cs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < cs.size(); i++) {
			std::vector<McValue> br = mc_eval_expr(prog, cs[i].b ? e->args[1] : e->args[2], env, inline_stack, err);
			if (err->has_error) return res;
			res.insert(res.end(), br.begin(), br.end());
		}
		return res;
	}
	case EX_CAST:
	case EX_MATH_INT: {
		if (e->args.size() != 1) { err->set_err("EX_CAST requires 1 arg"); return res; }
		std::vector<McValue> avs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		Type dst = e->kind == EX_MATH_INT ? Type::make_math_int() : e->type;
		for (size_t i = 0; i < avs.size(); i++) {
			res.push_back(mc_eval_cast(prog, avs[i], dst));
		}
		return res;
	}
	case EX_NO_OVERFLOW: {
		if (e->args.empty()) { err->set_err("EX_NO_OVERFLOW requires operand"); return res; }
		std::vector<McValue> avs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> bvs;
		if (e->ovf_op != OVF_NEG) {
			if (e->args.size() < 2) { err->set_err("binary EX_NO_OVERFLOW requires 2 args"); return res; }
			bvs = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
			if (err->has_error) return res;
		} else {
			bvs.push_back(McValue::make_unit());
		}
		for (size_t i = 0; i < avs.size(); i++) {
			for (size_t j = 0; j < bvs.size(); j++) {
				if (avs[i].kind == McValue::MV_INT) {
					res.push_back(McValue::make_bool(true));
					continue;
				}
				U128 a, b; uint32_t wa = 64, wb = 64; bool sa = false, sb = false;
				avs[i].as_bv(&a, &wa, &sa);
				bool ok = true;
				if (e->ovf_op == OVF_NEG) {
					if (e->is_signed_op) ok = !(a == mc_u128_min_signed(wa));
					else ok = a.is_zero();
				} else {
					bvs[j].as_bv(&b, &wb, &sb);
					uint32_t mw = wa > wb ? wa : wb;
					a = e->is_signed_op ? mc_u128_sext(a, wa, mw) : mc_u128_mask(a, mw);
					b = e->is_signed_op ? mc_u128_sext(b, wb, mw) : mc_u128_mask(b, mw);
					if (e->ovf_op == OVF_ADD) {
						U128 sum = mc_u128_mask(mc_u128_add(a, b), mw);
						if (e->is_signed_op) {
							bool na = mc_u128_sign_bit(a, mw), nb = mc_u128_sign_bit(b, mw), ns = mc_u128_sign_bit(sum, mw);
							ok = !(na == nb && ns != na);
						} else {
							ok = !mc_u128_ult(sum, a);
						}
					} else if (e->ovf_op == OVF_SUB) {
						U128 diff = mc_u128_mask(mc_u128_sub(a, b), mw);
						if (e->is_signed_op) {
							bool na = mc_u128_sign_bit(a, mw), nb = mc_u128_sign_bit(b, mw), nd = mc_u128_sign_bit(diff, mw);
							ok = !(na != nb && nd != na);
						} else {
							ok = !mc_u128_ult(a, b);
						}
					} else if (e->ovf_op == OVF_MUL) {
						if (a.is_zero() || b.is_zero()) {
							ok = true;
						} else {
							U128 prod = mc_u128_mask(mc_u128_mul(a, b), mw);
							if (e->is_signed_op) {
								bool na = mc_u128_sign_bit(a, mw), nb = mc_u128_sign_bit(b, mw);
								U128 aa = na ? mc_u128_mask(mc_u128_neg(a), mw) : a;
								U128 ab = nb ? mc_u128_mask(mc_u128_neg(b), mw) : b;
								U128 ap = mc_u128_mask(mc_u128_mul(aa, ab), mw);
								U128 q, r;
								mc_u128_udivmod(ap, aa, &q, &r);
								bool fits = (r.is_zero() && q == ab);
								if (na == nb) {
									ok = fits && !mc_u128_sign_bit(prod, mw);
								} else {
									ok = fits && (prod.is_zero() || mc_u128_sign_bit(prod, mw));
								}
							} else {
								U128 q, r;
								mc_u128_udivmod(prod, a, &q, &r);
								ok = (r.is_zero() && q == b);
							}
						}
					} else if (e->ovf_op == OVF_SDIV) {
						U128 min_s = mc_u128_min_signed(mw);
						U128 neg_one = mc_u128_mask(mc_u128_neg(U128(0, 1)), mw);
						ok = !(a == min_s && b == neg_one);
					}
				}
				res.push_back(McValue::make_bool(ok));
			}
		}
		return res;
	}
	case EX_STRUCT_MK: {
		McValue r;
		r.kind = McValue::MV_STRUCT;
		r.type_name = mc_unwrap_ref(e->type).name;
		r.type = e->type;
		const StructDef *def = prog.find_struct(r.type_name);
		size_t n = def ? def->fields.size() : e->args.size();
		for (size_t i = 0; i < n; i++) {
			std::string fname = def ? def->fields[i].name : (i < e->field_names.size() ? e->field_names[i] : "");
			ExprPtr fexpr;
			if (!e->field_names.empty()) {
				for (size_t j = 0; j < e->field_names.size() && j < e->args.size(); j++) {
					if (e->field_names[j] == fname) { fexpr = e->args[j]; break; }
				}
			} else if (i < e->args.size()) {
				fexpr = e->args[i];
			}
			if (fexpr) {
				std::vector<McValue> fvs = mc_eval_expr(prog, fexpr, env, inline_stack, err);
				if (err->has_error || fvs.empty()) return res;
				r.fields.push_back(std::make_pair(fname, fvs[0]));
			} else if (def) {
				r.fields.push_back(std::make_pair(fname, mc_default_value(prog, def->fields[i].type)));
			}
		}
		res.push_back(std::move(r));
		return res;
	}
	case EX_STRUCT_GET: {
		if (e->args.size() != 1) { err->set_err("EX_STRUCT_GET requires 1 arg"); return res; }
		std::vector<McValue> bs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < bs.size(); i++) {
			bool found = false;
			for (size_t j = 0; j < bs[i].fields.size(); j++) {
				if (bs[i].fields[j].first == e->field_or_callee) {
					res.push_back(bs[i].fields[j].second);
					found = true;
					break;
				}
			}
			if (!found) {
				err->set_err("unknown struct field: " + e->field_or_callee);
				return res;
			}
		}
		return res;
	}
	case EX_STRUCT_SET: {
		if (e->args.size() != 2) { err->set_err("EX_STRUCT_SET requires 2 args"); return res; }
		std::vector<McValue> bs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> vs = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < bs.size(); i++) {
			for (size_t j = 0; j < vs.size(); j++) {
				McValue copy = bs[i];
				bool found = false;
				for (size_t k = 0; k < copy.fields.size(); k++) {
					if (copy.fields[k].first == e->field_or_callee) {
						copy.fields[k].second = vs[j];
						found = true;
						break;
					}
				}
				if (!found) {
					err->set_err("unknown struct field: " + e->field_or_callee);
					return res;
				}
				res.push_back(std::move(copy));
			}
		}
		return res;
	}
	case EX_SLICE_LEN: {
		if (e->args.size() != 1) { err->set_err("EX_SLICE_LEN requires 1 arg"); return res; }
		std::vector<McValue> ss = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < ss.size(); i++) {
			res.push_back(mc_eval_cast(prog, McValue::make_bv(U128(0, ss[i].elems.size()), 64, true), e->type));
		}
		return res;
	}
	case EX_SLICE_CAP: {
		if (e->args.size() != 1) { err->set_err("EX_SLICE_CAP requires 1 arg"); return res; }
		std::vector<McValue> ss = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < ss.size(); i++) {
			uint64_t cap = ss[i].cap >= ss[i].elems.size() ? ss[i].cap : ss[i].elems.size();
			res.push_back(mc_eval_cast(prog, McValue::make_bv(U128(0, cap), 64, true), e->type));
		}
		return res;
	}
	case EX_SLICE_GET: {
		if (e->args.size() != 2) { err->set_err("EX_SLICE_GET requires 2 args"); return res; }
		std::vector<McValue> ss = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> idxs = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < ss.size(); i++) {
			for (size_t j = 0; j < idxs.size(); j++) {
				int64_t idx = idxs[j].as_int64();
				if (idx < 0 || (uint64_t)idx >= ss[i].elems.size()) {
					err->set_violation(OB_SLICE_BOUNDS, "slice index out of bounds");
					return res;
				}
				res.push_back(ss[i].elems[(size_t)idx]);
			}
		}
		return res;
	}
	case EX_SLICE_SET: {
		if (e->args.size() != 3) { err->set_err("EX_SLICE_SET requires 3 args"); return res; }
		std::vector<McValue> ss = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> idxs = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> vals = mc_eval_expr(prog, e->args[2], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < ss.size(); i++) {
			for (size_t j = 0; j < idxs.size(); j++) {
				int64_t idx = idxs[j].as_int64();
				if (idx < 0 || (uint64_t)idx >= ss[i].elems.size()) {
					err->set_violation(OB_SLICE_BOUNDS, "slice write index out of bounds");
					return res;
				}
				for (size_t k = 0; k < vals.size(); k++) {
					McValue copy = ss[i];
					copy.elems[(size_t)idx] = vals[k];
					res.push_back(std::move(copy));
				}
			}
		}
		return res;
	}
	case EX_SLICE_SUB: {
		if (e->args.size() != 3) { err->set_err("EX_SLICE_SUB requires 3 args"); return res; }
		std::vector<McValue> ss = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> los = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> his = mc_eval_expr(prog, e->args[2], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < ss.size(); i++) {
			for (size_t j = 0; j < los.size(); j++) {
				for (size_t k = 0; k < his.size(); k++) {
					int64_t lo = los[j].as_int64();
					int64_t hi = his[k].as_int64();
					const Type &dst_t = mc_unwrap_ref(e->type);
					if (dst_t.kind == TY_DYN_ARRAY && lo == 0 && hi >= 0 && hi <= 1024) {
						McValue sub;
						sub.kind = McValue::MV_SLICE;
						sub.type = e->type;
						McValue def_elem = dst_t.elem ? mc_default_value(prog, *dst_t.elem) : McValue::make_unit();
						for (int64_t p = 0; p < hi; p++) {
							if ((uint64_t)p < ss[i].elems.size()) {
								sub.elems.push_back(ss[i].elems[(size_t)p]);
							} else {
								sub.elems.push_back(def_elem);
							}
						}
						sub.cap = sub.elems.size();
						res.push_back(std::move(sub));
						continue;
					}
					if (lo < 0 || hi < lo || (uint64_t)hi > ss[i].elems.size()) {
						err->set_violation(OB_SLICE_BOUNDS, "subslice range out of bounds");
						return res;
					}
					McValue sub;
					sub.kind = McValue::MV_SLICE;
					sub.type = e->type;
					for (int64_t p = lo; p < hi; p++) {
						sub.elems.push_back(ss[i].elems[(size_t)p]);
					}
					sub.cap = sub.elems.size();
					res.push_back(std::move(sub));
				}
			}
		}
		return res;
	}
	case EX_SLICE_MK: {
		McValue r;
		r.kind = McValue::MV_SLICE;
		r.type = e->type;
		if (e->bool_val && e->args.size() == 1) {
			std::vector<McValue> lvs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
			if (err->has_error || lvs.empty()) return res;
			uint64_t n = lvs[0].bv.lo;
			if (n > 100000) { err->set_err("dynamic make slice length exceeds model-check limit"); return res; }
			McValue def_v = e->type.elem ? mc_default_value(prog, *e->type.elem) : McValue();
			r.elems.assign((size_t)n, def_v);
			r.cap = r.elems.size();
			res.push_back(std::move(r));
			return res;
		}
		for (size_t i = 0; i < e->args.size(); i++) {
			std::vector<McValue> evs = mc_eval_expr(prog, e->args[i], env, inline_stack, err);
			if (err->has_error || evs.empty()) return res;
			r.elems.push_back(evs[0]);
		}
		r.cap = r.elems.size();
		res.push_back(std::move(r));
		return res;
	}
	case EX_MAP_MK:
	case EX_MAP_LEN:
	case EX_MAP_HAS:
	case EX_MAP_GET:
	case EX_MAP_SET:
	case EX_MAP_DEL: {
		err->set_err("map expressions are supported in SMT and #bmc verification, not explicit-state model checking");
		return res;
	}
	case EX_BITSET_IN: {
		if (e->args.size() != 2) { err->set_err("EX_BITSET_IN requires 2 args"); return res; }
		std::vector<McValue> es = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		std::vector<McValue> bs = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
		if (err->has_error) return res;
		const Type &st = mc_unwrap_ref(e->args[1]->type);
		for (size_t i = 0; i < es.size(); i++) {
			for (size_t j = 0; j < bs.size(); j++) {
				int64_t ev = es[i].as_int64();
				bool in_r = (ev >= st.bit_set_lo && ev <= st.bit_set_hi);
				if (!in_r) {
					res.push_back(McValue::make_bool(false));
				} else {
					uint32_t bit = (uint32_t)(ev - st.bit_set_lo);
					U128 mask = mc_u128_shl(U128(0, 1), bit);
					bool present = ((bs[j].bv.hi & mask.hi) != 0) || ((bs[j].bv.lo & mask.lo) != 0);
					res.push_back(McValue::make_bool(present));
				}
			}
		}
		return res;
	}
	case EX_UNION_MK: {
		if (e->args.size() != 1) { err->set_err("EX_UNION_MK requires 1 arg"); return res; }
		std::vector<McValue> pvs = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < pvs.size(); i++) {
			McValue u;
			u.kind = McValue::MV_UNION;
			u.type_name = mc_unwrap_ref(e->type).name;
			u.type = e->type;
			u.union_tag = e->union_tag;
			u.elems.push_back(pvs[i]);
			res.push_back(std::move(u));
		}
		return res;
	}
	case EX_UNION_TAG: {
		if (e->args.size() != 1) { err->set_err("EX_UNION_TAG requires 1 arg"); return res; }
		std::vector<McValue> us = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < us.size(); i++) {
			res.push_back(mc_eval_cast(prog, McValue::make_bv(U128(0, (uint64_t)us[i].union_tag), 32, false), e->type));
		}
		return res;
	}
	case EX_UNION_GET: {
		if (e->args.size() != 1) { err->set_err("EX_UNION_GET requires 1 arg"); return res; }
		std::vector<McValue> us = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error) return res;
		for (size_t i = 0; i < us.size(); i++) {
			if (us[i].union_tag != e->union_tag || us[i].elems.empty()) {
				err->set_violation(OB_UNION_TAG, "union tag mismatch");
				return res;
			}
			res.push_back(us[i].elems[0]);
		}
		return res;
	}
	case EX_SPEC_CALL: {
		const Func *fn = prog.find_func(e->field_or_callee);
		if (!fn || !fn->spec_body) {
			err->set_err("cannot evaluate spec call without body in explicit model checker: " + e->field_or_callee);
			return res;
		}
		for (size_t i = 0; i < inline_stack->size(); i++) {
			if ((*inline_stack)[i] == e->field_or_callee) {
				err->set_err("recursive spec call in explicit model checker: " + e->field_or_callee);
				return res;
			}
		}
		if (inline_stack->size() >= 16) {
			err->set_err("spec call depth exceeded in explicit model checker: " + e->field_or_callee);
			return res;
		}
		if (e->args.size() != fn->params.size()) {
			err->set_err("spec call arity mismatch: " + e->field_or_callee);
			return res;
		}
		std::map<std::string, McValue> sub_env = env;
		for (size_t i = 0; i < e->args.size(); i++) {
			std::vector<McValue> avs = mc_eval_expr(prog, e->args[i], env, inline_stack, err);
			if (err->has_error || avs.empty()) return res;
			sub_env[fn->params[i].name] = avs[0];
		}
		inline_stack->push_back(e->field_or_callee);
		std::vector<McValue> rvs = mc_eval_expr(prog, fn->spec_body, sub_env, inline_stack, err);
		inline_stack->pop_back();
		return rvs;
	}
	case EX_FORALL:
	case EX_EXISTS: {
		bool is_forall = (e->kind == EX_FORALL);
		if (!e->is_range_quant || e->args.size() < 3) {
			err->set_err("unbounded quantifier not supported in explicit model checker");
			return res;
		}
		std::vector<McValue> los = mc_eval_expr(prog, e->args[0], env, inline_stack, err);
		if (err->has_error || los.empty()) return res;
		std::vector<McValue> his = mc_eval_expr(prog, e->args[1], env, inline_stack, err);
		if (err->has_error || his.empty()) return res;
		int64_t lo = los[0].as_int64();
		int64_t hi = his[0].as_int64();
		int64_t end_excl = e->range_inclusive ? hi + 1 : hi;
		bool acc = is_forall;
		for (int64_t cur = lo; cur < end_excl; cur++) {
			std::map<std::string, McValue> sub_env = env;
			sub_env[e->binder] = mc_eval_cast(prog, McValue::make_int(cur), e->binder_type);
			std::vector<McValue> bvs = mc_eval_expr(prog, e->args[2], sub_env, inline_stack, err);
			if (err->has_error || bvs.empty()) return res;
			if (is_forall && !bvs[0].b) { acc = false; break; }
			if (!is_forall && bvs[0].b) { acc = true; break; }
		}
		res.push_back(McValue::make_bool(acc));
		return res;
	}
	}
	err->set_err("unhandled expression kind in explicit model checker");
	return res;
}

struct McCallFrame {
	std::map<std::string, McValue> caller_env;
	std::vector<std::string> call_rets;
	std::vector<std::string> callee_ret_names;
	std::vector<std::string> modified_vars;
	std::vector<std::pair<std::string, std::string>> mut_param_map;
	std::vector<StmtPtr> return_cont;
};

struct McState {
	std::vector<StmtPtr> cont;
	std::vector<McCallFrame> call_stack;
	std::map<std::string, McValue> env;
	std::vector<std::string> trace;
	uint32_t depth;
	bool oom_triggered;

	McState() : depth(0), oom_triggered(false) {}
};

static std::string mc_state_key(const McState &st) {
	std::string key;
	char buf[64];
	snprintf(buf, sizeof(buf), "O%dC%zu[", st.oom_triggered ? 1 : 0, st.cont.size());
	key.append(buf);
	for (size_t i = 0; i < st.cont.size(); i++) {
		snprintf(buf, sizeof(buf), "%p,", (const void *)st.cont[i].get());
		key.append(buf);
	}
	key.append("]S" + std::to_string(st.call_stack.size()) + "[");
	for (size_t f = 0; f < st.call_stack.size(); f++) {
		const McCallFrame &fr = st.call_stack[f];
		key.append("(");
		for (size_t i = 0; i < fr.return_cont.size(); i++) {
			snprintf(buf, sizeof(buf), "%p,", (const void *)fr.return_cont[i].get());
			key.append(buf);
		}
		key.append("|");
		for (std::map<std::string, McValue>::const_iterator it = fr.caller_env.begin(); it != fr.caller_env.end(); ++it) {
			key.append(it->first + "=");
			mc_serialize_value(it->second, &key);
		}
		key.append(")");
	}
	key.append("]E{");
	for (std::map<std::string, McValue>::const_iterator it = st.env.begin(); it != st.env.end(); ++it) {
		key.append(it->first + "=");
		mc_serialize_value(it->second, &key);
	}
	key.append("}");
	return key;
}

static void mc_fill_model(const Program &prog, const std::map<std::string, McValue> &env, std::vector<CounterexampleBinding> *out) {
	for (std::map<std::string, McValue>::const_iterator it = env.begin(); it != env.end(); ++it) {
		CounterexampleBinding b;
		b.name = it->first;
		b.type = it->second.type;
		b.formatted_value = mc_format_value(prog, it->second);
		out->push_back(std::move(b));
	}
}

static void mc_push_stmts_rev(std::vector<StmtPtr> *cont, const std::vector<StmtPtr> &stmts) {
	for (size_t i = stmts.size(); i > 0; i--) {
		if (stmts[i - 1]) {
			cont->push_back(stmts[i - 1]);
		}
	}
}

static CheckResult mc_make_violation(
	const Program &prog,
	const Func &fn,
	const Obligation &ob,
	const std::string &msg,
	const McState &st,
	uint64_t states_explored,
	std::chrono::steady_clock::time_point t0
) {
	CheckResult r;
	r.status = CHECK_REFUTED;
	r.obligation = ob;
	if (r.obligation.proc_name.empty()) r.obligation.proc_name = fn.name;
	if (r.obligation.pos.file.empty()) r.obligation.pos = fn.pos;
	r.message = msg;
	mc_fill_model(prog, st.env, &r.model);
	r.trace = st.trace;
	r.states_explored = states_explored;
	r.elapsed_ms = mc_elapsed_ms(t0);
	return r;
}

static CheckResult mc_make_error(
	const Func &fn,
	const SourcePos &pos,
	const std::string &msg,
	uint64_t states_explored,
	std::chrono::steady_clock::time_point t0
) {
	CheckResult r;
	r.status = CHECK_ERROR;
	r.obligation.kind = OB_MODEL_CHECK;
	r.obligation.proc_name = fn.name;
	r.obligation.pos = pos.file.empty() ? fn.pos : pos;
	r.obligation.label = "explicit model check";
	r.message = msg;
	r.states_explored = states_explored;
	r.elapsed_ms = mc_elapsed_ms(t0);
	return r;
}

struct BmcEnv {
	const z3::Api &api;
	const Program &prog;
	const Func &fn;
	const SmtOptions &opts;

	std::vector<std::pair<std::string, Type>> env;
	std::vector<ExprPtr> base_assumptions;
	std::vector<CheckResult> results;
	uint32_t fresh_id;
	uint32_t dump_id;
	uint32_t unwind;

	BmcEnv(const z3::Api &z3api, const Program &p, const Func &f, const SmtOptions &o)
		: api(z3api), prog(p), fn(f), opts(o), fresh_id(0), dump_id(0),
		  unwind(f.model_cfg.unwind > 0 ? f.model_cfg.unwind : 8) {}

	std::string next_name(const std::string &prefix) {
		char buf[32];
		snprintf(buf, sizeof(buf), "_bmc_%u", fresh_id++);
		return prefix + buf;
	}

	ExprPtr mk_fresh_sym(const std::string &prefix, const Type &t) {
		std::string n = next_name(prefix);
		env.push_back(std::make_pair(n, t));
		return make_var(n, t);
	}

	ExprPtr subst_expr(
		const ExprPtr &e,
		const std::unordered_map<std::string, ExprPtr> &sym_map,
		const std::unordered_set<std::string> &bound
	) {
		if (!e) return nullptr;
		switch (e->kind) {
		case EX_BOOL_LIT:
		case EX_BV_LIT:
		case EX_INT_LIT:
		case EX_LEN_CONST:
			return e;
		case EX_VAR: {
			if (bound.count(e->name) > 0) return e;
			std::unordered_map<std::string, ExprPtr>::const_iterator it = sym_map.find(e->name);
			if (it != sym_map.end()) return it->second;
			return e;
		}
		case EX_OLD:
			return e;
		case EX_ANY:
			return mk_fresh_sym("any", e->type);
		case EX_FORALL:
		case EX_EXISTS: {
			ExprPtr copy = std::make_shared<Expr>(*e);
			copy->args.clear();
			size_t body_idx = e->is_range_quant ? 2 : 0;
			for (size_t i = 0; i < e->args.size(); i++) {
				if (i == body_idx) {
					std::unordered_set<std::string> b2 = bound;
					b2.insert(e->binder);
					copy->args.push_back(subst_expr(e->args[i], sym_map, b2));
				} else {
					copy->args.push_back(subst_expr(e->args[i], sym_map, bound));
				}
			}
			return copy;
		}
		default: {
			ExprPtr copy = std::make_shared<Expr>(*e);
			copy->args.clear();
			for (size_t i = 0; i < e->args.size(); i++) {
				copy->args.push_back(subst_expr(e->args[i], sym_map, bound));
			}
			return copy;
		}
		}
	}

	ExprPtr conjoin_all(const std::vector<ExprPtr> &items) {
		if (items.empty()) return make_bool(true);
		ExprPtr acc = items[0];
		for (size_t i = 1; i < items.size(); i++) {
			acc = make_binary(BOP_AND, acc, items[i], Type::make_bool());
		}
		return acc;
	}

	void check_assert_vc(
		const Obligation &ob_in,
		const ExprPtr &goal,
		const std::vector<ExprPtr> &path_conds
	) {
		VC vc;
		vc.obligation = ob_in;
		if (vc.obligation.proc_name.empty()) vc.obligation.proc_name = fn.name;
		if (vc.obligation.pos.file.empty()) vc.obligation.pos = fn.pos;
		vc.env = env;
		vc.assumptions = base_assumptions;
		for (size_t i = 0; i < path_conds.size(); i++) {
			vc.assumptions.push_back(path_conds[i]);
		}
		vc.goal = goal;
		results.push_back(smt_check_vc(api, prog, vc, opts, dump_id++));
	}

	void check_postconditions(
		const std::unordered_map<std::string, ExprPtr> &sym_map,
		const std::vector<ExprPtr> &path_conds,
		const SourcePos &pos
	) {
		std::unordered_set<std::string> empty_b;
		for (size_t i = 0; i < fn.postconditions.size(); i++) {
			Obligation ob;
			ob.kind = OB_POST;
			ob.proc_name = fn.name;
			ob.pos = pos.file.empty() ? fn.pos : pos;
			ob.label = "postcondition " + expr_to_string(fn.postconditions[i]);
			ExprPtr g = subst_expr(fn.postconditions[i], sym_map, empty_b);
			check_assert_vc(ob, g, path_conds);
		}
	}

	struct ExecOut {
		std::unordered_map<std::string, ExprPtr> sym_map;
		std::vector<ExprPtr> local_assumes;
		bool returned;
		ExecOut() : returned(false) {}
	};

	ExecOut exec_seq(
		const std::vector<StmtPtr> &stmts,
		const std::unordered_map<std::string, ExprPtr> &in_map,
		const std::vector<ExprPtr> &in_conds
	) {
		ExecOut out;
		out.sym_map = in_map;
		std::vector<ExprPtr> cur_conds = in_conds;
		std::unordered_set<std::string> empty_b;

		for (size_t i = 0; i < stmts.size(); i++) {
			if (out.returned) break;
			const StmtPtr &s = stmts[i];
			if (!s) continue;

			switch (s->kind) {
			case ST_SEQ: {
				ExecOut sub = exec_seq(s->body, out.sym_map, cur_conds);
				out.sym_map = std::move(sub.sym_map);
				for (size_t k = 0; k < sub.local_assumes.size(); k++) {
					out.local_assumes.push_back(sub.local_assumes[k]);
					cur_conds.push_back(sub.local_assumes[k]);
				}
				out.returned = sub.returned;
				break;
			}
			case ST_ASSIGN: {
				ExprPtr rhs = subst_expr(s->expr, out.sym_map, empty_b);
				if (rhs && !s->target_var.empty()) {
					ExprPtr ssa = mk_fresh_sym(s->target_var, s->target_type.kind == TY_UNIT ? rhs->type : s->target_type);
					ExprPtr eq = make_binary(BOP_EQ, ssa, rhs, Type::make_bool());
					out.local_assumes.push_back(eq);
					cur_conds.push_back(eq);
					out.sym_map[s->target_var] = ssa;
				}
				break;
			}
			case ST_HAVOC: {
				if (!s->target_var.empty()) {
					ExprPtr fv = mk_fresh_sym(s->target_var, s->target_type);
					out.sym_map[s->target_var] = fv;
				}
				break;
			}
			case ST_SORT: {
				if (!s->target_var.empty()) {
					ExprPtr old_v = nullptr;
					std::unordered_map<std::string, ExprPtr>::const_iterator it = out.sym_map.find(s->target_var);
					if (it != out.sym_map.end()) old_v = it->second;
					ExprPtr fv = mk_fresh_sym(s->target_var, s->target_type);
					out.sym_map[s->target_var] = fv;
					if (old_v) {
						ExprPtr len_eq = make_binary(BOP_EQ, make_slice_len(fv, s->pos), make_slice_len(old_v, s->pos), Type::make_bool(), false, s->pos);
						out.local_assumes.push_back(len_eq);
						cur_conds.push_back(len_eq);
					}
				}
				break;
			}
			case ST_ASSUME: {
				ExprPtr a = subst_expr(s->expr, out.sym_map, empty_b);
				if (a) {
					out.local_assumes.push_back(a);
					cur_conds.push_back(a);
				}
				break;
			}
			case ST_ASSERT: {
				ExprPtr g = subst_expr(s->expr, out.sym_map, empty_b);
				if (g) {
					check_assert_vc(s->obligation, g, cur_conds);
				}
				break;
			}
			case ST_RETURN: {
				check_postconditions(out.sym_map, cur_conds, s->pos);
				out.returned = true;
				break;
			}
			case ST_BRANCH:
			case ST_NONDET_BRANCH:
			case ST_OOM_CHECK: {
				ExprPtr cond;
				if (s->kind == ST_BRANCH) {
					cond = subst_expr(s->expr, out.sym_map, empty_b);
				} else if (s->kind == ST_NONDET_BRANCH) {
					cond = mk_fresh_sym("nondet", Type::make_bool());
				} else {
					cond = mk_fresh_sym("oom_ok", Type::make_bool());
				}
				std::vector<ExprPtr> then_conds = cur_conds;
				then_conds.push_back(cond);
				ExecOut t_out = exec_seq(s->body, out.sym_map, then_conds);

				std::vector<ExprPtr> else_conds = cur_conds;
				ExprPtr not_cond = make_unary(UOP_NOT, cond, Type::make_bool());
				else_conds.push_back(not_cond);
				ExecOut e_out = exec_seq(s->else_body, out.sym_map, else_conds);

				ExprPtr t_reach = make_binary(BOP_AND, cond, conjoin_all(t_out.local_assumes), Type::make_bool());
				ExprPtr e_reach = make_binary(BOP_AND, not_cond, conjoin_all(e_out.local_assumes), Type::make_bool());

				if (t_out.returned && e_out.returned) {
					out.returned = true;
				} else if (t_out.returned && !e_out.returned) {
					out.sym_map = std::move(e_out.sym_map);
					out.local_assumes.push_back(e_reach);
					cur_conds.push_back(e_reach);
				} else if (!t_out.returned && e_out.returned) {
					out.sym_map = std::move(t_out.sym_map);
					out.local_assumes.push_back(t_reach);
					cur_conds.push_back(t_reach);
				} else {
					ExprPtr either = make_binary(BOP_OR, t_reach, e_reach, Type::make_bool());
					out.local_assumes.push_back(either);
					cur_conds.push_back(either);
					std::unordered_set<std::string> keys;
					for (std::unordered_map<std::string, ExprPtr>::const_iterator it = t_out.sym_map.begin(); it != t_out.sym_map.end(); ++it) {
						keys.insert(it->first);
					}
					for (std::unordered_map<std::string, ExprPtr>::const_iterator it = e_out.sym_map.begin(); it != e_out.sym_map.end(); ++it) {
						keys.insert(it->first);
					}
					for (std::unordered_set<std::string>::const_iterator it = keys.begin(); it != keys.end(); ++it) {
						const std::string &k = *it;
						std::unordered_map<std::string, ExprPtr>::const_iterator ti = t_out.sym_map.find(k);
						std::unordered_map<std::string, ExprPtr>::const_iterator ei = e_out.sym_map.find(k);
						if (ti != t_out.sym_map.end() && ei != e_out.sym_map.end()) {
							if (ti->second.get() == ei->second.get() || ti->second->type.kind == TY_UNIT) {
								out.sym_map[k] = ti->second;
							} else {
								ExprPtr merged = mk_fresh_sym(k, ti->second->type);
								ExprPtr rhs = make_ite(t_reach, ti->second, ei->second);
								ExprPtr eq = make_binary(BOP_EQ, merged, rhs, Type::make_bool());
								out.local_assumes.push_back(eq);
								cur_conds.push_back(eq);
								out.sym_map[k] = merged;
							}
						} else if (ti != t_out.sym_map.end()) {
							out.sym_map[k] = ti->second;
						} else if (ei != e_out.sym_map.end()) {
							out.sym_map[k] = ei->second;
						}
					}
				}
				break;
			}
			case ST_LOOP: {
				ExecOut lout = unroll_loop(s, out.sym_map, cur_conds, 0);
				out.sym_map = std::move(lout.sym_map);
				for (size_t k = 0; k < lout.local_assumes.size(); k++) {
					out.local_assumes.push_back(lout.local_assumes[k]);
					cur_conds.push_back(lout.local_assumes[k]);
				}
				out.returned = lout.returned;
				break;
			}
			case ST_CALL: {
				const Func *callee = prog.find_func(s->callee);
				std::vector<ExprPtr> args;
				for (size_t k = 0; k < s->call_args.size(); k++) {
					args.push_back(subst_expr(s->call_args[k], out.sym_map, empty_b));
				}
				if (callee && callee->kind == FN_SPEC && callee->spec_body && !s->call_rets.empty()) {
					ExprPtr call_e = make_spec_call(s->callee, args, callee->spec_body->type, s->pos);
					ExprPtr ssa = mk_fresh_sym(s->call_rets[0], callee->spec_body->type);
					ExprPtr eq = make_binary(BOP_EQ, ssa, call_e, Type::make_bool());
					out.local_assumes.push_back(eq);
					cur_conds.push_back(eq);
					out.sym_map[s->call_rets[0]] = ssa;
				} else if (callee) {
					std::unordered_map<std::string, ExprPtr> pre_map;
					for (size_t k = 0; k < callee->params.size() && k < args.size(); k++) {
						if (!callee->params[k].name.empty()) {
							pre_map[callee->params[k].name] = args[k];
							pre_map["old_" + callee->params[k].name] = args[k];
						}
					}
					for (size_t k = 0; k < callee->preconditions.size(); k++) {
						if (!callee->preconditions[k]) continue;
						Obligation ob;
						ob.kind = OB_PRE;
						ob.proc_name = fn.name;
						ob.pos = s->pos.file.empty() ? fn.pos : s->pos;
						ob.label = "precondition of " + s->callee + ": " + expr_to_string(callee->preconditions[k]);
						check_assert_vc(ob, subst_expr(callee->preconditions[k], pre_map, empty_b), cur_conds);
					}

					std::unordered_map<std::string, ExprPtr> post_map = pre_map;
					std::unordered_set<std::string> havoced;
					for (size_t k = 0; k < callee->params.size() && k < s->call_args.size(); k++) {
						const Param &cp = callee->params[k];
						bool is_mut = !callee->is_pure && cp.is_mut_ref;
						for (size_t m = 0; !is_mut && !callee->is_pure && m < callee->modifies.size(); m++) {
							if (callee->modifies[m] == cp.name) is_mut = true;
						}
						for (size_t m = 0; !is_mut && !callee->is_pure && m < callee->grows.size(); m++) {
							if (callee->grows[m] == cp.name) is_mut = true;
						}
						if (!is_mut) continue;
						if (s->call_args[k] && s->call_args[k]->kind == EX_VAR && !s->call_args[k]->name.empty()) {
							const std::string &cv = s->call_args[k]->name;
							ExprPtr fv = mk_fresh_sym(cv, cp.type);
							out.sym_map[cv] = fv;
							havoced.insert(cv);
							if (!cp.name.empty()) post_map[cp.name] = fv;
						} else if (!cp.name.empty()) {
							post_map[cp.name] = mk_fresh_sym(cp.name, cp.type);
						}
					}
					for (size_t k = 0; k < s->modified_vars.size(); k++) {
						const std::string &mv = s->modified_vars[k];
						if (havoced.count(mv) > 0) continue;
						std::unordered_map<std::string, ExprPtr>::const_iterator it = out.sym_map.find(mv);
						Type mt = it != out.sym_map.end() ? it->second->type : Type::make_bv(64, false);
						out.sym_map[mv] = mk_fresh_sym(mv, mt);
					}
					size_t n_rets = s->call_rets.size() > callee->returns.size() ? s->call_rets.size() : callee->returns.size();
					for (size_t k = 0; k < n_rets; k++) {
						Type rt = (k < callee->returns.size()) ? callee->returns[k].type : Type::make_bv(64, false);
						std::string rn = (k < s->call_rets.size() && !s->call_rets[k].empty()) ? s->call_rets[k] : std::string("ret");
						ExprPtr rv = mk_fresh_sym(rn, rt);
						if (k < s->call_rets.size() && !s->call_rets[k].empty()) {
							out.sym_map[s->call_rets[k]] = rv;
						}
						if (k < callee->returns.size() && !callee->returns[k].name.empty()) {
							post_map[callee->returns[k].name] = rv;
						}
					}
					for (size_t k = 0; k < callee->postconditions.size(); k++) {
						if (!callee->postconditions[k]) continue;
						ExprPtr pa = subst_expr(callee->postconditions[k], post_map, empty_b);
						out.local_assumes.push_back(pa);
						cur_conds.push_back(pa);
					}
				} else {
					for (size_t k = 0; k < s->call_rets.size(); k++) {
						out.sym_map[s->call_rets[k]] = mk_fresh_sym(s->call_rets[k], Type::make_bv(64, false));
					}
					for (size_t k = 0; k < s->modified_vars.size(); k++) {
						const std::string &mv = s->modified_vars[k];
						std::unordered_map<std::string, ExprPtr>::const_iterator it = out.sym_map.find(mv);
						Type mt = it != out.sym_map.end() ? it->second->type : Type::make_bv(64, false);
						out.sym_map[mv] = mk_fresh_sym(mv, mt);
					}
				}
				break;
			}
			}
		}
		return out;
	}

	ExecOut unroll_loop(
		const StmtPtr &loop_s,
		const std::unordered_map<std::string, ExprPtr> &in_map,
		const std::vector<ExprPtr> &in_conds,
		uint32_t iter
	) {
		std::unordered_set<std::string> empty_b;
		ExprPtr cond = loop_s->expr ? subst_expr(loop_s->expr, in_map, empty_b) : make_bool(true);
		if (iter >= unwind) {
			Obligation ob;
			ob.kind = OB_MODEL_CHECK;
			ob.proc_name = fn.name;
			ob.pos = loop_s->pos.file.empty() ? fn.pos : loop_s->pos;
			char buf[64];
			snprintf(buf, sizeof(buf), "loop unwinding bound (%u) exceeded", unwind);
			ob.label = buf;
			check_assert_vc(ob, make_unary(UOP_NOT, cond, Type::make_bool()), in_conds);

			ExecOut done;
			done.sym_map = in_map;
			done.local_assumes.push_back(make_unary(UOP_NOT, cond, Type::make_bool()));
			return done;
		}

		std::vector<ExprPtr> body_conds = in_conds;
		body_conds.push_back(cond);
		ExecOut body_out = exec_seq(loop_s->body, in_map, body_conds);

		ExecOut rest_out;
		if (!body_out.returned) {
			std::vector<ExprPtr> next_conds = body_conds;
			for (size_t i = 0; i < body_out.local_assumes.size(); i++) {
				next_conds.push_back(body_out.local_assumes[i]);
			}
			rest_out = unroll_loop(loop_s, body_out.sym_map, next_conds, iter + 1);
		}

		ExecOut exit_out;
		exit_out.sym_map = in_map;
		ExprPtr not_cond = make_unary(UOP_NOT, cond, Type::make_bool());

		bool cont_returned = body_out.returned || rest_out.returned;
		if (cont_returned) {
			exit_out.local_assumes.push_back(not_cond);
			return exit_out;
		}

		std::vector<ExprPtr> all_cont = body_out.local_assumes;
		for (size_t i = 0; i < rest_out.local_assumes.size(); i++) {
			all_cont.push_back(rest_out.local_assumes[i]);
		}
		ExprPtr take_reach = make_binary(BOP_AND, cond, conjoin_all(all_cont), Type::make_bool());
		ExprPtr either = make_binary(BOP_OR, take_reach, not_cond, Type::make_bool());
		exit_out.local_assumes.push_back(either);

		std::unordered_set<std::string> keys;
		for (std::unordered_map<std::string, ExprPtr>::const_iterator it = in_map.begin(); it != in_map.end(); ++it) {
			keys.insert(it->first);
		}
		for (std::unordered_map<std::string, ExprPtr>::const_iterator it = rest_out.sym_map.begin(); it != rest_out.sym_map.end(); ++it) {
			keys.insert(it->first);
		}
		for (std::unordered_set<std::string>::const_iterator it = keys.begin(); it != keys.end(); ++it) {
			const std::string &k = *it;
			std::unordered_map<std::string, ExprPtr>::const_iterator ti = rest_out.sym_map.find(k);
			std::unordered_map<std::string, ExprPtr>::const_iterator ei = in_map.find(k);
			if (ti != rest_out.sym_map.end() && ei != in_map.end()) {
				if (ti->second.get() == ei->second.get() || ti->second->type.kind == TY_UNIT) {
					exit_out.sym_map[k] = ti->second;
				} else {
					ExprPtr merged = mk_fresh_sym(k, ti->second->type);
					ExprPtr eq = make_binary(BOP_EQ, merged, make_ite(take_reach, ti->second, ei->second), Type::make_bool());
					exit_out.local_assumes.push_back(eq);
					exit_out.sym_map[k] = merged;
				}
			} else if (ti != rest_out.sym_map.end()) {
				exit_out.sym_map[k] = ti->second;
			} else if (ei != in_map.end()) {
				exit_out.sym_map[k] = ei->second;
			}
		}
		return exit_out;
	}
};

} // namespace mc_impl

std::vector<CheckResult> mc_run_explicit(const Program &prog, const Func &fn) {
	std::chrono::steady_clock::time_point t0 = std::chrono::steady_clock::now();
	std::vector<CheckResult> out;

	if (!fn.has_body || !fn.body) {
		out.push_back(mc_impl::mc_make_error(fn, fn.pos, "model function has no body", 0, t0));
		return out;
	}

	uint32_t max_depth = fn.model_cfg.max_depth > 0 ? fn.model_cfg.max_depth : 32;
	uint32_t max_states = fn.model_cfg.max_states > 0 ? fn.model_cfg.max_states : 100000;

	std::deque<mc_impl::McState> queue;
	mc_impl::McState init_st;
	init_st.cont.push_back(fn.body);
	queue.push_back(init_st);

	for (size_t i = 0; i < fn.params.size(); i++) {
		std::vector<mc_impl::McValue> pdom = mc_impl::mc_gen_domain(prog, fn.params[i].type, 3, 0);
		std::deque<mc_impl::McState> next_q;
		while (!queue.empty()) {
			mc_impl::McState st = queue.front();
			queue.pop_front();
			for (size_t j = 0; j < pdom.size(); j++) {
				mc_impl::McState c = st;
				c.env[fn.params[i].name] = pdom[j];
				c.env["old_" + fn.params[i].name] = pdom[j];
				c.trace.push_back("param " + fn.params[i].name + " = " + mc_impl::mc_format_value(prog, pdom[j]));
				next_q.push_back(std::move(c));
			}
		}
		queue.swap(next_q);
	}

	if (!fn.preconditions.empty()) {
		std::deque<mc_impl::McState> filtered;
		while (!queue.empty()) {
			mc_impl::McState st = std::move(queue.front());
			queue.pop_front();
			bool ok = true;
			for (size_t i = 0; i < fn.preconditions.size(); i++) {
				if (!fn.preconditions[i]) continue;
				mc_impl::McEvalError err;
				std::vector<std::string> istack;
				std::vector<mc_impl::McValue> vals = mc_impl::mc_eval_expr(prog, fn.preconditions[i], st.env, &istack, &err);
				if (err.has_error || vals.empty() || !vals[0].b) {
					ok = false;
					break;
				}
			}
			if (ok) {
				filtered.push_back(std::move(st));
			}
		}
		queue.swap(filtered);
	}

	std::unordered_map<std::string, uint32_t> visited;
	uint64_t states_explored = 0;
	bool truncated = false;

	while (!queue.empty()) {
		if (states_explored >= max_states) {
			truncated = true;
			break;
		}
		mc_impl::McState st = std::move(queue.front());
		queue.pop_front();

		std::string skey = mc_impl::mc_state_key(st);
		std::unordered_map<std::string, uint32_t>::iterator vit = visited.find(skey);
		if (vit != visited.end() && vit->second <= st.depth) {
			continue;
		}
		visited[skey] = st.depth;
		states_explored++;

		if (st.depth > max_depth && !st.cont.empty()) {
			truncated = true;
			continue;
		}

		if (st.cont.empty()) {
			if (!st.call_stack.empty()) {
				mc_impl::McCallFrame frame = std::move(st.call_stack.back());
				st.call_stack.pop_back();
				std::map<std::string, mc_impl::McValue> next_env = std::move(frame.caller_env);
				for (size_t i = 0; i < frame.mut_param_map.size(); i++) {
					std::map<std::string, mc_impl::McValue>::iterator it = st.env.find(frame.mut_param_map[i].first);
					if (it != st.env.end()) next_env[frame.mut_param_map[i].second] = it->second;
				}
				for (size_t i = 0; i < frame.call_rets.size() && i < frame.callee_ret_names.size(); i++) {
					if (frame.call_rets[i].empty() || frame.callee_ret_names[i].empty()) continue;
					std::map<std::string, mc_impl::McValue>::iterator it = st.env.find(frame.callee_ret_names[i]);
					if (it != st.env.end()) next_env[frame.call_rets[i]] = it->second;
				}
				st.env = std::move(next_env);
				st.cont = std::move(frame.return_cont);
				queue.push_back(std::move(st));
				continue;
			}
			for (size_t i = 0; i < fn.postconditions.size(); i++) {
				mc_impl::McEvalError err;
				std::vector<std::string> istack;
				std::vector<mc_impl::McValue> vals = mc_impl::mc_eval_expr(prog, fn.postconditions[i], st.env, &istack, &err);
				if (err.has_error) {
					if (err.is_violation) {
						Obligation ob;
						ob.kind = err.violation_kind;
						ob.proc_name = fn.name;
						ob.pos = fn.pos;
						ob.label = "postcondition evaluation";
						out.push_back(mc_impl::mc_make_violation(prog, fn, ob, err.message, st, states_explored, t0));
						return out;
					}
					out.push_back(mc_impl::mc_make_error(fn, fn.pos, err.message, states_explored, t0));
					return out;
				}
				if (!vals.empty() && !vals[0].b) {
					Obligation ob;
					ob.kind = OB_POST;
					ob.proc_name = fn.name;
					ob.pos = fn.pos;
					ob.label = "postcondition " + expr_to_string(fn.postconditions[i]);
					out.push_back(mc_impl::mc_make_violation(prog, fn, ob, "postcondition violated", st, states_explored, t0));
					return out;
				}
			}
			continue;
		}

		StmtPtr s = st.cont.back();
		st.cont.pop_back();
		if (!s) {
			queue.push_back(std::move(st));
			continue;
		}

		switch (s->kind) {
		case ST_SEQ:
			mc_impl::mc_push_stmts_rev(&st.cont, s->body);
			queue.push_back(std::move(st));
			break;
		case ST_ASSIGN: {
			if (!s->expr) {
				out.push_back(mc_impl::mc_make_error(fn, s->pos, "assignment missing expression", states_explored, t0));
				return out;
			}
			mc_impl::McEvalError err;
			std::vector<std::string> istack;
			std::vector<mc_impl::McValue> vals = mc_impl::mc_eval_expr(prog, s->expr, st.env, &istack, &err);
			if (err.has_error) {
				if (err.is_violation) {
					Obligation ob;
					ob.kind = err.violation_kind;
					ob.proc_name = fn.name;
					ob.pos = s->pos;
					ob.label = s->target_var;
					out.push_back(mc_impl::mc_make_violation(prog, fn, ob, err.message, st, states_explored, t0));
					return out;
				}
				out.push_back(mc_impl::mc_make_error(fn, s->pos, err.message, states_explored, t0));
				return out;
			}
			for (size_t i = 0; i < vals.size(); i++) {
				mc_impl::McState next = st;
				if (!s->target_var.empty()) {
					next.env[s->target_var] = vals[i];
					next.trace.push_back(s->target_var + " = " + mc_impl::mc_format_value(prog, vals[i]));
				}
				queue.push_back(std::move(next));
			}
			break;
		}
		case ST_HAVOC: {
			std::vector<mc_impl::McValue> dom = mc_impl::mc_gen_domain(prog, s->target_type, 3, 0);
			for (size_t i = 0; i < dom.size(); i++) {
				mc_impl::McState next = st;
				if (!s->target_var.empty()) {
					next.env[s->target_var] = dom[i];
					next.trace.push_back("havoc " + s->target_var + " = " + mc_impl::mc_format_value(prog, dom[i]));
				}
				queue.push_back(std::move(next));
			}
			break;
		}
		case ST_SORT: {
			if (!s->target_var.empty()) {
				std::map<std::string, mc_impl::McValue>::iterator it = st.env.find(s->target_var);
				if (it != st.env.end() && it->second.kind == mc_impl::McValue::MV_SLICE) {
					const std::string &key_field = s->sort_field;
					bool desc = s->sort_descending;
					auto extract_key = [&key_field](const mc_impl::McValue &v) -> const mc_impl::McValue * {
						if (!key_field.empty() && v.kind == mc_impl::McValue::MV_STRUCT) {
							for (size_t i = 0; i < v.fields.size(); i++) {
								if (v.fields[i].first == key_field) return &v.fields[i].second;
							}
						}
						return &v;
					};
					auto cmp_val = [&extract_key, desc](const mc_impl::McValue &a, const mc_impl::McValue &b) -> bool {
						const mc_impl::McValue *ka = extract_key(a);
						const mc_impl::McValue *kb = extract_key(b);
						bool lt = false;
						if (ka->kind == mc_impl::McValue::MV_INT && kb->kind == mc_impl::McValue::MV_INT) {
							lt = ka->iv < kb->iv;
						} else if ((ka->kind == mc_impl::McValue::MV_BV || ka->kind == mc_impl::McValue::MV_ENUM) &&
						           (kb->kind == mc_impl::McValue::MV_BV || kb->kind == mc_impl::McValue::MV_ENUM)) {
							lt = ka->is_signed
								? mc_impl::mc_u128_slt(ka->bv, kb->bv, ka->bv_width)
								: mc_impl::mc_u128_ult(ka->bv, kb->bv);
						} else if (ka->kind == mc_impl::McValue::MV_BOOL && kb->kind == mc_impl::McValue::MV_BOOL) {
							lt = (!ka->b && kb->b);
						}
						if (!desc) return lt;
						bool gt = false;
						if (ka->kind == mc_impl::McValue::MV_INT && kb->kind == mc_impl::McValue::MV_INT) {
							gt = kb->iv < ka->iv;
						} else if ((ka->kind == mc_impl::McValue::MV_BV || ka->kind == mc_impl::McValue::MV_ENUM) &&
						           (kb->kind == mc_impl::McValue::MV_BV || kb->kind == mc_impl::McValue::MV_ENUM)) {
							gt = ka->is_signed
								? mc_impl::mc_u128_slt(kb->bv, ka->bv, ka->bv_width)
								: mc_impl::mc_u128_ult(kb->bv, ka->bv);
						} else if (ka->kind == mc_impl::McValue::MV_BOOL && kb->kind == mc_impl::McValue::MV_BOOL) {
							gt = (!kb->b && ka->b);
						}
						return gt;
					};
					int64_t lo_idx = 0;
					int64_t hi_idx = (int64_t)it->second.elems.size();
					if (s->sort_lo) {
						mc_impl::McEvalError err;
						std::vector<std::string> istack;
						std::vector<mc_impl::McValue> lvs = mc_impl::mc_eval_expr(prog, s->sort_lo, st.env, &istack, &err);
						if (err.has_error || lvs.empty()) {
							out.push_back(mc_impl::mc_make_error(fn, s->pos, err.has_error ? err.message : "sort low bound eval failed", states_explored, t0));
							return out;
						}
						lo_idx = lvs[0].as_int64();
					}
					if (s->sort_hi) {
						mc_impl::McEvalError err;
						std::vector<std::string> istack;
						std::vector<mc_impl::McValue> hvs = mc_impl::mc_eval_expr(prog, s->sort_hi, st.env, &istack, &err);
						if (err.has_error || hvs.empty()) {
							out.push_back(mc_impl::mc_make_error(fn, s->pos, err.has_error ? err.message : "sort high bound eval failed", states_explored, t0));
							return out;
						}
						hi_idx = hvs[0].as_int64();
					}
					if (lo_idx < 0 || hi_idx < lo_idx || (uint64_t)hi_idx > it->second.elems.size()) {
						Obligation ob;
						ob.kind = OB_SLICE_BOUNDS;
						ob.proc_name = fn.name;
						ob.pos = s->pos;
						ob.label = "sort slice range in bounds";
						out.push_back(mc_impl::mc_make_violation(prog, fn, ob, "sort slice range out of bounds", st, states_explored, t0));
						return out;
					}
					std::stable_sort(it->second.elems.begin() + (ptrdiff_t)lo_idx, it->second.elems.begin() + (ptrdiff_t)hi_idx, cmp_val);
					st.trace.push_back("sort " + s->target_var + " = " + mc_impl::mc_format_value(prog, it->second));
				}
			}
			queue.push_back(std::move(st));
			break;
		}
		case ST_ASSUME: {
			mc_impl::McEvalError err;
			std::vector<std::string> istack;
			std::vector<mc_impl::McValue> vals = mc_impl::mc_eval_expr(prog, s->expr, st.env, &istack, &err);
			if (err.has_error) {
				if (!err.is_violation) {
					out.push_back(mc_impl::mc_make_error(fn, s->pos, err.message, states_explored, t0));
					return out;
				}
				break;
			}
			for (size_t i = 0; i < vals.size(); i++) {
				if (vals[i].b) {
					queue.push_back(st);
				}
			}
			break;
		}
		case ST_ASSERT: {
			mc_impl::McEvalError err;
			std::vector<std::string> istack;
			std::vector<mc_impl::McValue> vals = mc_impl::mc_eval_expr(prog, s->expr, st.env, &istack, &err);
			if (err.has_error) {
				if (err.is_violation) {
					Obligation ob = s->obligation;
					ob.kind = err.violation_kind;
					out.push_back(mc_impl::mc_make_violation(prog, fn, ob, err.message, st, states_explored, t0));
					return out;
				}
				out.push_back(mc_impl::mc_make_error(fn, s->pos, err.message, states_explored, t0));
				return out;
			}
			for (size_t i = 0; i < vals.size(); i++) {
				if (!vals[i].b) {
					out.push_back(mc_impl::mc_make_violation(prog, fn, s->obligation, "assertion failed", st, states_explored, t0));
					return out;
				}
			}
			queue.push_back(std::move(st));
			break;
		}
		case ST_BRANCH: {
			mc_impl::McEvalError err;
			std::vector<std::string> istack;
			std::vector<mc_impl::McValue> vals = mc_impl::mc_eval_expr(prog, s->expr, st.env, &istack, &err);
			if (err.has_error) {
				if (err.is_violation) {
					Obligation ob;
					ob.kind = err.violation_kind;
					ob.proc_name = fn.name;
					ob.pos = s->pos;
					ob.label = "branch condition";
					out.push_back(mc_impl::mc_make_violation(prog, fn, ob, err.message, st, states_explored, t0));
					return out;
				}
				out.push_back(mc_impl::mc_make_error(fn, s->pos, err.message, states_explored, t0));
				return out;
			}
			for (size_t i = 0; i < vals.size(); i++) {
				mc_impl::McState next = st;
				if (vals[i].b) {
					mc_impl::mc_push_stmts_rev(&next.cont, s->body);
					next.trace.push_back("branch: then");
				} else {
					mc_impl::mc_push_stmts_rev(&next.cont, s->else_body);
					next.trace.push_back("branch: else");
				}
				queue.push_back(std::move(next));
			}
			break;
		}
		case ST_NONDET_BRANCH: {
			mc_impl::McState t_st = st;
			mc_impl::mc_push_stmts_rev(&t_st.cont, s->body);
			t_st.trace.push_back("nondet: then");
			queue.push_back(std::move(t_st));

			mc_impl::McState e_st = st;
			mc_impl::mc_push_stmts_rev(&e_st.cont, s->else_body);
			e_st.trace.push_back("nondet: else");
			queue.push_back(std::move(e_st));
			break;
		}
		case ST_OOM_CHECK: {
			mc_impl::McState ok_st = st;
			mc_impl::mc_push_stmts_rev(&ok_st.cont, s->body);
			ok_st.trace.push_back("oom: ok");
			queue.push_back(std::move(ok_st));

			mc_impl::McState oom_st = st;
			oom_st.oom_triggered = true;
			mc_impl::mc_push_stmts_rev(&oom_st.cont, s->else_body);
			oom_st.trace.push_back("oom: triggered");
			queue.push_back(std::move(oom_st));
			break;
		}
		case ST_LOOP: {
			mc_impl::McEvalError err;
			std::vector<std::string> istack;
			std::vector<mc_impl::McValue> vals;
			if (s->expr) {
				vals = mc_impl::mc_eval_expr(prog, s->expr, st.env, &istack, &err);
			} else {
				vals.push_back(mc_impl::McValue::make_bool(true));
			}
			if (err.has_error) {
				if (err.is_violation) {
					Obligation ob;
					ob.kind = err.violation_kind;
					ob.proc_name = fn.name;
					ob.pos = s->pos;
					ob.label = "loop condition";
					out.push_back(mc_impl::mc_make_violation(prog, fn, ob, err.message, st, states_explored, t0));
					return out;
				}
				out.push_back(mc_impl::mc_make_error(fn, s->pos, err.message, states_explored, t0));
				return out;
			}
			for (size_t i = 0; i < vals.size(); i++) {
				mc_impl::McState next = st;
				if (vals[i].b) {
					next.depth++;
					next.cont.push_back(s);
					mc_impl::mc_push_stmts_rev(&next.cont, s->body);
					next.trace.push_back("loop: enter");
				} else {
					mc_impl::mc_push_stmts_rev(&next.cont, s->else_body);
					next.trace.push_back("loop: exit");
				}
				queue.push_back(std::move(next));
			}
			break;
		}
		case ST_CALL: {
			const Func *callee = prog.find_func(s->callee);
			if (callee && callee->spec_body && !s->call_rets.empty()) {
				mc_impl::McEvalError err;
				std::vector<std::string> istack;
				ExprPtr ce = make_spec_call(s->callee, s->call_args, callee->spec_body->type, s->pos);
				std::vector<mc_impl::McValue> rvs = mc_impl::mc_eval_expr(prog, ce, st.env, &istack, &err);
				if (err.has_error) {
					out.push_back(mc_impl::mc_make_error(fn, s->pos, err.message, states_explored, t0));
					return out;
				}
				if (!rvs.empty()) {
					st.env[s->call_rets[0]] = rvs[0];
					st.trace.push_back(s->call_rets[0] + " = " + s->callee + "(...) = " + mc_impl::mc_format_value(prog, rvs[0]));
				}
				queue.push_back(std::move(st));
			} else if (callee && callee->has_body && callee->body && !s->is_trusted_call &&
			           s->call_args.size() == callee->params.size() && st.call_stack.size() < 8) {
				std::map<std::string, mc_impl::McValue> sub_env;
				mc_impl::McEvalError err;
				std::vector<std::string> istack;
				for (size_t i = 0; i < callee->params.size(); i++) {
					std::vector<mc_impl::McValue> avs = mc_impl::mc_eval_expr(prog, s->call_args[i], st.env, &istack, &err);
					if (err.has_error || avs.empty()) {
						out.push_back(mc_impl::mc_make_error(fn, s->pos, err.has_error ? err.message : "call arg eval failed", states_explored, t0));
						return out;
					}
					sub_env[callee->params[i].name] = avs[0];
					sub_env["old_" + callee->params[i].name] = avs[0];
				}
				mc_impl::McCallFrame frame;
				frame.caller_env = std::move(st.env);
				frame.call_rets = s->call_rets;
				for (size_t i = 0; i < callee->returns.size(); i++) {
					frame.callee_ret_names.push_back(callee->returns[i].name);
				}
				frame.modified_vars = s->modified_vars;
				for (size_t i = 0; i < callee->params.size() && i < s->call_args.size(); i++) {
					const Param &cp = callee->params[i];
					bool is_mut = cp.is_mut_ref;
					for (size_t m = 0; !is_mut && m < callee->modifies.size(); m++) {
						if (callee->modifies[m] == cp.name) is_mut = true;
					}
					for (size_t m = 0; !is_mut && m < callee->grows.size(); m++) {
						if (callee->grows[m] == cp.name) is_mut = true;
					}
					if (is_mut && s->call_args[i] && s->call_args[i]->kind == EX_VAR && !s->call_args[i]->name.empty()) {
						frame.mut_param_map.push_back(std::make_pair(cp.name, s->call_args[i]->name));
					}
				}
				frame.return_cont = std::move(st.cont);
				st.call_stack.push_back(std::move(frame));
				st.env = std::move(sub_env);
				st.cont.clear();
				st.cont.push_back(callee->body);
				st.trace.push_back("call " + s->callee);
				queue.push_back(std::move(st));
			} else {
				std::deque<mc_impl::McState> expanded;
				st.trace.push_back("call " + s->callee + " (havoc)");
				expanded.push_back(std::move(st));
				for (size_t i = 0; i < s->call_rets.size(); i++) {
					Type rt = Type::make_bv(64, false);
					if (callee && i < callee->returns.size()) rt = callee->returns[i].type;
					std::vector<mc_impl::McValue> dom = mc_impl::mc_gen_domain(prog, rt, 2, 0);
					std::deque<mc_impl::McState> next_exp;
					while (!expanded.empty()) {
						mc_impl::McState cur = std::move(expanded.front());
						expanded.pop_front();
						for (size_t j = 0; j < dom.size(); j++) {
							mc_impl::McState c = cur;
							c.env[s->call_rets[i]] = dom[j];
							next_exp.push_back(std::move(c));
						}
					}
					expanded.swap(next_exp);
				}
				for (size_t i = 0; i < expanded.size(); i++) {
					queue.push_back(std::move(expanded[i]));
				}
			}
			break;
		}
		case ST_RETURN: {
			if (!st.call_stack.empty()) {
				mc_impl::McCallFrame frame = std::move(st.call_stack.back());
				st.call_stack.pop_back();
				std::map<std::string, mc_impl::McValue> next_env = std::move(frame.caller_env);
				for (size_t i = 0; i < frame.mut_param_map.size(); i++) {
					std::map<std::string, mc_impl::McValue>::iterator it = st.env.find(frame.mut_param_map[i].first);
					if (it != st.env.end()) next_env[frame.mut_param_map[i].second] = it->second;
				}
				for (size_t i = 0; i < frame.call_rets.size() && i < frame.callee_ret_names.size(); i++) {
					if (frame.call_rets[i].empty() || frame.callee_ret_names[i].empty()) continue;
					std::map<std::string, mc_impl::McValue>::iterator it = st.env.find(frame.callee_ret_names[i]);
					if (it != st.env.end()) next_env[frame.call_rets[i]] = it->second;
				}
				if (s->expr && !frame.call_rets.empty() && !frame.call_rets[0].empty()) {
					mc_impl::McEvalError err;
					std::vector<std::string> istack;
					std::vector<mc_impl::McValue> rvs = mc_impl::mc_eval_expr(prog, s->expr, st.env, &istack, &err);
					if (err.has_error) {
						out.push_back(mc_impl::mc_make_error(fn, s->pos, err.message, states_explored, t0));
						return out;
					}
					if (!rvs.empty()) {
						next_env[frame.call_rets[0]] = rvs[0];
					}
				}
				st.env = std::move(next_env);
				st.cont = std::move(frame.return_cont);
				queue.push_back(std::move(st));
			} else {
				st.cont.clear();
				queue.push_back(std::move(st));
			}
			break;
		}
		}
	}

	CheckResult summary;
	summary.obligation.kind = OB_MODEL_CHECK;
	summary.obligation.proc_name = fn.name;
	summary.obligation.pos = fn.pos;
	summary.obligation.label = "explicit model check";
	summary.states_explored = states_explored;
	summary.elapsed_ms = mc_impl::mc_elapsed_ms(t0);
	if (truncated) {
		summary.status = CHECK_UNKNOWN;
		summary.message = "explicit model check hit exploration bound (depth/state limit reached)";
	} else {
		summary.status = CHECK_PROVED;
		summary.message = "explicit model check exhausted bounded reachable state space";
	}
	out.push_back(std::move(summary));
	return out;
}

std::vector<CheckResult> mc_run_bmc(
	const z3::Api &z3api,
	const Program &prog,
	const Func &fn,
	const SmtOptions &opts
) {
	std::chrono::steady_clock::time_point t0 = std::chrono::steady_clock::now();
	std::vector<CheckResult> out;

	if (!z3api.loaded) {
		out.push_back(mc_impl::mc_make_error(
			fn,
			fn.pos,
			z3api.load_error.empty() ? "Z3 library not loaded" : z3api.load_error,
			0,
			t0
		));
		return out;
	}

	if (!fn.has_body || !fn.body) {
		out.push_back(mc_impl::mc_make_error(fn, fn.pos, "BMC model function has no body", 0, t0));
		return out;
	}

	mc_impl::BmcEnv bmc(z3api, prog, fn, opts);
	std::unordered_map<std::string, ExprPtr> sym_map;
	for (size_t i = 0; i < fn.params.size(); i++) {
		ExprPtr pv = make_var(fn.params[i].name, fn.params[i].type);
		bmc.env.push_back(std::make_pair(fn.params[i].name, fn.params[i].type));
		sym_map[fn.params[i].name] = pv;
		std::string old_n = "old_" + fn.params[i].name;
		bmc.env.push_back(std::make_pair(old_n, fn.params[i].type));
		sym_map[old_n] = make_var(old_n, fn.params[i].type);
		bmc.base_assumptions.push_back(make_binary(BOP_EQ, sym_map[old_n], pv, Type::make_bool()));
	}

	std::unordered_set<std::string> empty_b;
	for (size_t i = 0; i < fn.preconditions.size(); i++) {
		bmc.base_assumptions.push_back(bmc.subst_expr(fn.preconditions[i], sym_map, empty_b));
	}

	std::vector<StmtPtr> top;
	top.push_back(fn.body);
	std::vector<ExprPtr> init_conds;
	mc_impl::BmcEnv::ExecOut end = bmc.exec_seq(top, sym_map, init_conds);
	if (!end.returned && !fn.postconditions.empty()) {
		std::vector<ExprPtr> post_conds = init_conds;
		for (size_t i = 0; i < end.local_assumes.size(); i++) {
			post_conds.push_back(end.local_assumes[i]);
		}
		bmc.check_postconditions(end.sym_map, post_conds, fn.pos);
	}

	if (bmc.results.empty()) {
		CheckResult ok;
		ok.status = CHECK_PROVED;
		ok.obligation.kind = OB_MODEL_CHECK;
		ok.obligation.proc_name = fn.name;
		ok.obligation.pos = fn.pos;
		ok.obligation.label = "bounded symbolic model check";
		ok.message = "no assertions violated within unwind bound";
		ok.elapsed_ms = mc_impl::mc_elapsed_ms(t0);
		bmc.results.push_back(std::move(ok));
	}

	return bmc.results;
}

} // namespace vir
} // namespace odin_verify
