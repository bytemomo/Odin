#include "smt_z3.hpp"

#include <chrono>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace odin_verify {
namespace vir {
namespace smt_z3_impl {

struct ErrorSlot {
	const z3::Api *api;
	bool has_error;
	int code;
	char msg[512];
};

static thread_local ErrorSlot g_smt_err_slot = {nullptr, false, 0, {0}};

static void smt_error_handler(z3::Context ctx, int code) {
	g_smt_err_slot.has_error = true;
	g_smt_err_slot.code = code;
	const char *m = nullptr;
	if (g_smt_err_slot.api && g_smt_err_slot.api->get_error_msg) {
		m = g_smt_err_slot.api->get_error_msg(ctx, code);
	}
	if (m) {
		strncpy(g_smt_err_slot.msg, m, sizeof(g_smt_err_slot.msg) - 1);
		g_smt_err_slot.msg[sizeof(g_smt_err_slot.msg) - 1] = '\0';
	} else {
		snprintf(g_smt_err_slot.msg, sizeof(g_smt_err_slot.msg), "Z3 error code %d", code);
	}
}

struct ErrorSlotScope {
	ErrorSlot prev;
	explicit ErrorSlotScope(const z3::Api *api) : prev(g_smt_err_slot) {
		g_smt_err_slot.api = api;
		g_smt_err_slot.has_error = false;
		g_smt_err_slot.code = 0;
		g_smt_err_slot.msg[0] = '\0';
	}
	~ErrorSlotScope() {
		g_smt_err_slot = prev;
	}
};

struct TupleInfo {
	std::string key;
	z3::Sort sort;
	z3::FuncDecl ctor;
	std::vector<z3::FuncDecl> projs;
	std::vector<std::string> field_names;
	std::vector<Type> field_types;
	bool is_empty_unit;
	bool is_recursive;

	TupleInfo() : sort(nullptr), ctor(nullptr), is_empty_unit(false), is_recursive(false) {}
};

static uint64_t bv_mask64(uint32_t w) {
	if (w == 0) return 0;
	if (w >= 64) return ~uint64_t(0);
	return (uint64_t(1) << w) - 1;
}

static uint32_t popcount_bits_needed(uint32_t max_val) {
	uint32_t b = 1;
	uint32_t v = max_val;
	while (v > 1) {
		v >>= 1;
		b++;
	}
	return b;
}

static bool parse_dec_to_u128(const char *s, U128 *out) {
	if (!s || s[0] == '\0') {
		return false;
	}
	U128 val(0, 0);
	for (size_t i = 0; s[i] != '\0'; i++) {
		char c = s[i];
		if (c < '0' || c > '9') {
			return false;
		}
		uint64_t digit = (uint64_t)(c - '0');
		uint64_t carry = digit;
		uint64_t lo_lo = val.lo & 0xffffffffULL;
		uint64_t lo_hi = val.lo >> 32;
		uint64_t hi_lo = val.hi & 0xffffffffULL;
		uint64_t hi_hi = val.hi >> 32;

		uint64_t p0 = lo_lo * 10ULL + carry;
		uint64_t c0 = p0 >> 32;
		uint64_t p1 = lo_hi * 10ULL + c0;
		uint64_t c1 = p1 >> 32;
		uint64_t p2 = hi_lo * 10ULL + c1;
		uint64_t c2 = p2 >> 32;
		uint64_t p3 = hi_hi * 10ULL + c2;
		if ((p3 >> 32) != 0) {
			return false;
		}
		val.lo = (p1 << 32) | (p0 & 0xffffffffULL);
		val.hi = (p3 << 32) | (p2 & 0xffffffffULL);
	}
	*out = val;
	return true;
}

static std::string u128_to_dec(U128 v) {
	if (v.is_zero()) {
		return "0";
	}
	std::string rev;
	while (!v.is_zero()) {
		uint64_t rem = 0;
		uint64_t parts[4];
		parts[0] = v.hi >> 32;
		parts[1] = v.hi & 0xffffffffULL;
		parts[2] = v.lo >> 32;
		parts[3] = v.lo & 0xffffffffULL;
		for (int i = 0; i < 4; i++) {
			uint64_t cur = (rem << 32) | parts[i];
			parts[i] = cur / 10ULL;
			rem = cur % 10ULL;
		}
		v.hi = (parts[0] << 32) | parts[1];
		v.lo = (parts[2] << 32) | parts[3];
		rev.push_back((char)('0' + rem));
	}
	std::string out(rev.rbegin(), rev.rend());
	return out;
}

static std::string u128_to_hex(U128 v) {
	char buf[64];
	if (v.hi == 0) {
		snprintf(buf, sizeof(buf), "0x%llx", (unsigned long long)v.lo);
	} else {
		snprintf(buf, sizeof(buf), "0x%llx%016llx", (unsigned long long)v.hi, (unsigned long long)v.lo);
	}
	return std::string(buf);
}

static U128 u128_mask_width(U128 v, uint32_t w) {
	if (w == 0) return U128(0, 0);
	if (w < 64) {
		return U128(0, v.lo & bv_mask64(w));
	}
	if (w == 64) {
		return U128(0, v.lo);
	}
	if (w < 128) {
		return U128(v.hi & bv_mask64(w - 64), v.lo);
	}
	return v;
}

static bool u128_sign_bit(U128 v, uint32_t w) {
	if (w == 0) return false;
	if (w <= 64) {
		return ((v.lo >> (w - 1)) & 1ULL) != 0;
	}
	if (w <= 128) {
		return ((v.hi >> (w - 65)) & 1ULL) != 0;
	}
	return false;
}

static U128 u128_twos_neg(U128 v, uint32_t w) {
	U128 inv(~v.hi, ~v.lo);
	uint64_t nlo = inv.lo + 1ULL;
	uint64_t nhi = inv.hi + (nlo == 0 ? 1ULL : 0ULL);
	return u128_mask_width(U128(nhi, nlo), w);
}

static std::string format_bv_value(const char *num_str, uint32_t width, bool is_signed) {
	U128 v;
	if (width > 128 || !parse_dec_to_u128(num_str, &v)) {
		return num_str ? std::string(num_str) : std::string("?");
	}
	v = u128_mask_width(v, width);
	if (!is_signed) {
		std::string dec = u128_to_dec(v);
		if (v.hi == 0 && v.lo < 16) {
			return dec;
		}
		return dec + " (" + u128_to_hex(v) + ")";
	}
	if (u128_sign_bit(v, width)) {
		U128 mag = u128_twos_neg(v, width);
		std::string dec = "-" + u128_to_dec(mag);
		if (mag.hi == 0 && mag.lo < 16) {
			return dec;
		}
		return dec + " (" + u128_to_hex(v) + ")";
	}
	std::string dec = u128_to_dec(v);
	if (v.hi == 0 && v.lo < 16) {
		return dec;
	}
	return dec + " (" + u128_to_hex(v) + ")";
}

static std::string sanitize_filename(const std::string &s) {
	std::string out;
	out.reserve(s.size());
	for (size_t i = 0; i < s.size(); i++) {
		char c = s[i];
		bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
		          (c >= '0' && c <= '9') || c == '_' || c == '-';
		out.push_back(ok ? c : '_');
	}
	if (out.empty()) {
		out = "vc";
	}
	return out;
}

static bool write_text_file(const std::string &path, const std::string &content, std::string *err_out) {
	FILE *fp = fopen(path.c_str(), "wb");
	if (!fp) {
		if (err_out) {
			*err_out = "failed to open SMT dump file: " + path;
		}
		return false;
	}
	size_t written = fwrite(content.data(), 1, content.size(), fp);
	int close_rc = fclose(fp);
	if (written != content.size() || close_rc != 0) {
		if (err_out) {
			*err_out = "failed to write SMT dump file: " + path;
		}
		return false;
	}
	return true;
}

static const Type &unwrap_ref(const Type &t) {
	const Type *cur = &t;
	while (cur->kind == TY_REF && cur->elem) {
		cur = cur->elem.get();
	}
	return *cur;
}

static std::string make_type_key(const Type &t_in) {
	const Type &t = unwrap_ref(t_in);
	char buf[128];
	switch (t.kind) {
	case TY_BOOL:
		return "bool";
	case TY_MATH_INT:
		return "int";
	case TY_UNIT:
		return "unit";
	case TY_BV:
		snprintf(buf, sizeof(buf), "bv%u_%d", t.bv_width, t.is_signed ? 1 : 0);
		return buf;
	case TY_ENUM:
		snprintf(buf, sizeof(buf), "enum_%s_%u", t.name.c_str(), t.bv_width);
		return buf;
	case TY_STRUCT:
		return "struct_" + t.name;
	case TY_UNION:
		return "union_" + t.name;
	case TY_SLICE:
		return "slice_(" + (t.elem ? make_type_key(*t.elem) : "unit") + ")";
	case TY_DYN_ARRAY:
		return "dyn_(" + (t.elem ? make_type_key(*t.elem) : "unit") + ")";
	case TY_FIXED_ARRAY:
		snprintf(buf, sizeof(buf), "arr_%llu_(", (unsigned long long)t.array_len);
		return std::string(buf) + (t.elem ? make_type_key(*t.elem) : "unit") + ")";
	case TY_MAP:
		return "map_(" + (t.key ? make_type_key(*t.key) : "unit") + "," + (t.elem ? make_type_key(*t.elem) : "unit") + ")";
	case TY_BIT_SET:
		snprintf(buf, sizeof(buf), "bset_%u", t.bv_width);
		return buf;
	case TY_FLOAT:
		snprintf(buf, sizeof(buf), "float_%u", t.bv_width);
		return buf;
	case TY_REF:
		return "ref";
	}
	return "unknown";
}

static bool is_bv_like_kind(TypeKind k) {
	return k == TY_BV || k == TY_ENUM || k == TY_BIT_SET;
}

static uint32_t bv_like_width(const Program &prog, const Type &t_in) {
	const Type &t = unwrap_ref(t_in);
	if (t.kind == TY_BV || t.kind == TY_BIT_SET) {
		return t.bv_width;
	}
	if (t.kind == TY_ENUM) {
		if (t.bv_width > 0) return t.bv_width;
		const EnumDef *def = prog.find_enum(t.name);
		return def ? def->bv_width : 64;
	}
	return 0;
}

static bool bv_like_signed(const Program &prog, const Type &t_in) {
	const Type &t = unwrap_ref(t_in);
	if (t.kind == TY_BV) return t.is_signed;
	if (t.kind == TY_ENUM) {
		const EnumDef *def = prog.find_enum(t.name);
		return def ? def->is_signed : t.is_signed;
	}
	return false;
}

static bool extract_const_int64(const ExprPtr &e, int64_t *out) {
	if (!e) return false;
	if (e->kind == EX_BV_LIT) {
		if (e->bv_val.hi != 0) return false;
		if (e->type.is_signed && e->type.bv_width > 0 && e->type.bv_width < 64) {
			uint64_t v = e->bv_val.lo & bv_mask64(e->type.bv_width);
			uint64_t sign = uint64_t(1) << (e->type.bv_width - 1);
			if (v & sign) {
				v |= ~bv_mask64(e->type.bv_width);
			}
			*out = (int64_t)v;
			return true;
		}
		if (e->bv_val.lo > (uint64_t)INT64_MAX) return false;
		*out = (int64_t)e->bv_val.lo;
		return true;
	}
	if (e->kind == EX_INT_LIT) {
		if (e->int_str.empty()) return false;
		bool neg = false;
		const char *p = e->int_str.c_str();
		if (*p == '-') {
			neg = true;
			p++;
		}
		U128 v;
		if (!parse_dec_to_u128(p, &v) || v.hi != 0) return false;
		if (neg) {
			if (v.lo > (uint64_t)INT64_MAX + 1ULL) return false;
			if (v.lo == (uint64_t)INT64_MAX + 1ULL) {
				*out = INT64_MIN;
			} else {
				*out = -(int64_t)v.lo;
			}
			return true;
		}
		if (v.lo > (uint64_t)INT64_MAX) return false;
		*out = (int64_t)v.lo;
		return true;
	}
	if (e->kind == EX_UNARY && e->uop == UOP_NEG && e->args.size() == 1) {
		int64_t inner = 0;
		if (!extract_const_int64(e->args[0], &inner) || inner == INT64_MIN) return false;
		*out = -inner;
		return true;
	}
	return false;
}

static bool extract_const_u64(const ExprPtr &e, uint64_t *out) {
	if (!e) return false;
	if (e->kind == EX_BV_LIT) {
		if (e->bv_val.hi != 0) return false;
		*out = e->bv_val.lo;
		return true;
	}
	if (e->kind == EX_INT_LIT) {
		U128 v;
		if (!parse_dec_to_u128(e->int_str.c_str(), &v) || v.hi != 0) return false;
		*out = v.lo;
		return true;
	}
	return false;
}

static bool is_zero_const_expr(const ExprPtr &e) {
	uint64_t v = 1;
	return extract_const_u64(e, &v) && v == 0;
}

struct SmtEncoder {
	const z3::Api &api;
	const Program &prog;
	z3::Context ctx;
	z3::Solver solver;
	z3::Params params;

	std::string error_msg;
	bool has_error;

	std::unordered_map<std::string, TupleInfo> tuple_cache;
	std::unordered_map<std::string, bool> recursive_type_cache;
	std::unordered_map<std::string, z3::Ast> rec_defaults;
	std::unordered_set<z3::Ast> rec_ctor_axioms_emitted;
	std::unordered_set<std::string> encoding_sorts;
	std::unordered_map<std::string, z3::Ast> var_asts;
	std::unordered_map<std::string, Type> var_types;
	std::unordered_map<std::string, z3::FuncDecl> uf_cache;
	std::unordered_set<std::string> uf_axioms_emitted;
	std::unordered_map<z3::Ast, std::vector<z3::Ast>> tuple_fields;
	std::vector<z3::Ast> pending_asserts;
	std::vector<std::unordered_map<std::string, z3::Ast>> scopes;
	std::vector<std::string> inline_stack;
	uint32_t quant_depth;
	int bv_sort_kind;
	bool in_old;
	bool has_shifted_quant;
	bool use_field_pruning;
	std::unordered_set<std::string> referenced_vars;
	std::unordered_set<std::string> whole_structs;
	std::unordered_set<std::string> slice_elems_read;
	std::unordered_map<std::string, std::unordered_set<std::string>> used_struct_fields;
	std::unordered_set<std::string> analyzed_specs;

	SmtEncoder(const z3::Api &z3api, const Program &p)
		: api(z3api), prog(p), ctx(nullptr), solver(nullptr), params(nullptr),
		  has_error(false), quant_depth(0), bv_sort_kind(-1), in_old(false), has_shifted_quant(false),
		  use_field_pruning(false) {}

	void mark_whole_type_rec(const Type &t_in, std::unordered_set<std::string> *vis_unions) {
		const Type &t = unwrap_ref(t_in);
		switch (t.kind) {
		case TY_STRUCT: {
			if (!whole_structs.insert(t.name).second) return;
			const StructDef *def = prog.find_struct(t.name);
			if (def) {
				for (size_t i = 0; i < def->fields.size(); i++) {
					mark_whole_type_rec(def->fields[i].type, vis_unions);
				}
			}
			break;
		}
		case TY_UNION: {
			if (!vis_unions->insert(t.name).second) return;
			const UnionDef *def = prog.find_union(t.name);
			if (def) {
				for (size_t i = 0; i < def->variants.size(); i++) {
					mark_whole_type_rec(def->variants[i], vis_unions);
				}
			}
			break;
		}
		case TY_SLICE:
		case TY_DYN_ARRAY:
		case TY_FIXED_ARRAY:
			if (t.elem) {
				slice_elems_read.insert(make_type_key(*t.elem));
				mark_whole_type_rec(*t.elem, vis_unions);
			}
			break;
		case TY_MAP:
			if (t.key) mark_whole_type_rec(*t.key, vis_unions);
			if (t.elem) mark_whole_type_rec(*t.elem, vis_unions);
			break;
		default:
			break;
		}
	}

	void mark_whole_type(const Type &t_in) {
		std::unordered_set<std::string> vis_unions;
		mark_whole_type_rec(t_in, &vis_unions);
	}

	void analyze_expr_rec(const ExprPtr &e, int pol, std::unordered_map<const Expr *, int> *vis) {
		if (!e) return;
		int bit = (pol > 0) ? 1 : ((pol < 0) ? 2 : 3);
		int &seen = (*vis)[e.get()];
		if ((seen & bit) == bit) return;
		seen |= bit;

		switch (e->kind) {
		case EX_VAR:
			referenced_vars.insert(e->name);
			referenced_vars.insert("old_" + e->name);
			break;
		case EX_STRUCT_GET:
			if (e->args.size() >= 1 && e->args[0]) {
				const Type &bt = unwrap_ref(e->args[0]->type);
				if (bt.kind == TY_STRUCT) {
					used_struct_fields[bt.name].insert(e->field_or_callee);
				}
			}
			break;
		case EX_SLICE_GET:
			if (e->args.size() >= 1 && e->args[0]) {
				const Type &st = unwrap_ref(e->args[0]->type);
				if (st.elem) {
					slice_elems_read.insert(make_type_key(*st.elem));
				}
			}
			break;
		case EX_BINARY:
			if (e->bop == BOP_EQ && e->args.size() == 2) {
				if (pol <= 0) {
					mark_whole_type(e->args[0]->type);
					mark_whole_type(e->args[1]->type);
				}
				analyze_expr_rec(e->args[0], 0, vis);
				analyze_expr_rec(e->args[1], 0, vis);
				return;
			}
			if (e->bop == BOP_NE && e->args.size() == 2) {
				if (pol >= 0) {
					mark_whole_type(e->args[0]->type);
					mark_whole_type(e->args[1]->type);
				}
				analyze_expr_rec(e->args[0], 0, vis);
				analyze_expr_rec(e->args[1], 0, vis);
				return;
			}
			if (e->bop == BOP_AND || e->bop == BOP_OR) {
				for (size_t i = 0; i < e->args.size(); i++) analyze_expr_rec(e->args[i], pol, vis);
				return;
			}
			if (e->bop == BOP_IMPLIES && e->args.size() == 2) {
				analyze_expr_rec(e->args[0], -pol, vis);
				analyze_expr_rec(e->args[1], pol, vis);
				return;
			}
			break;
		case EX_UNARY:
			if (e->uop == UOP_NOT && e->args.size() == 1) {
				analyze_expr_rec(e->args[0], -pol, vis);
				return;
			}
			break;
		case EX_ITE:
			if (e->args.size() == 3) {
				analyze_expr_rec(e->args[0], 0, vis);
				analyze_expr_rec(e->args[1], pol, vis);
				analyze_expr_rec(e->args[2], pol, vis);
				return;
			}
			break;
		case EX_FORALL:
		case EX_EXISTS:
			if (!e->args.empty()) {
				for (size_t i = 0; i + 1 < e->args.size(); i++) analyze_expr_rec(e->args[i], 0, vis);
				analyze_expr_rec(e->args.back(), pol, vis);
				return;
			}
			break;
		case EX_SPEC_CALL: {
			mark_whole_type(e->type);
			for (size_t i = 0; i < e->args.size(); i++) {
				mark_whole_type(e->args[i]->type);
			}
			const Func *fn = prog.find_func(e->field_or_callee);
			if (fn && fn->spec_body && analyzed_specs.insert(fn->name).second) {
				analyze_expr_rec(fn->spec_body, 0, vis);
			}
			break;
		}
		case EX_MAP_MK: {
			const Type &mt = unwrap_ref(e->type);
			if (mt.kind == TY_MAP && mt.key) mark_whole_type(*mt.key);
			break;
		}
		case EX_MAP_GET:
		case EX_MAP_HAS:
		case EX_MAP_SET:
		case EX_MAP_DEL: {
			if (!e->args.empty() && e->args[0]) {
				const Type &mt = unwrap_ref(e->args[0]->type);
				if (mt.kind == TY_MAP && mt.key) mark_whole_type(*mt.key);
			}
			break;
		}
		case EX_CAST:
			mark_whole_type(e->type);
			if (!e->args.empty()) mark_whole_type(e->args[0]->type);
			break;
		default:
			break;
		}

		for (size_t i = 0; i < e->args.size(); i++) {
			analyze_expr_rec(e->args[i], 0, vis);
		}
	}

	void analyze_vc(const VC &vc) {
		use_field_pruning = true;
		std::unordered_map<const Expr *, int> vis;
		for (size_t i = 0; i < vc.assumptions.size(); i++) {
			analyze_expr_rec(vc.assumptions[i], 1, &vis);
		}
		analyze_expr_rec(vc.goal, -1, &vis);
	}

	~SmtEncoder() {
		if (ctx) {
			if (params) api.params_dec_ref(ctx, params);
			if (solver) api.solver_dec_ref(ctx, solver);
			api.del_context(ctx);
		}
	}

	void add_assert(z3::Ast a) {
		if (a) {
			pending_asserts.push_back(a);
		}
	}

	void fail(const std::string &msg) {
		if (!has_error) {
			has_error = true;
			error_msg = msg;
		}
	}

	bool check_z3_err() {
		if (g_smt_err_slot.has_error) {
			fail(g_smt_err_slot.msg);
			return true;
		}
		return has_error;
	}

	bool init() {
		z3::Config cfg = api.mk_config();
		if (!cfg) {
			fail("Z3_mk_config returned null");
			return false;
		}
		api.set_param_value(cfg, "model", "true");
		ctx = api.mk_context(cfg);
		api.del_config(cfg);
		if (!ctx) {
			fail("Z3_mk_context returned null");
			return false;
		}
		api.set_error_handler(ctx, smt_error_handler);
		z3::Sort bv1_s = api.mk_bv_sort(ctx, 1);
		bv_sort_kind = bv1_s ? api.get_sort_kind(ctx, bv1_s) : -1;
		return !check_z3_err();
	}

	uint32_t bv_sort_width(z3::Ast a) {
		if (!a) {
			fail("null AST where bitvector expected");
			return 0;
		}
		z3::Sort s = api.get_sort(ctx, a);
		if (!s || (bv_sort_kind >= 0 && api.get_sort_kind(ctx, s) != bv_sort_kind)) {
			fail("non-bitvector Z3 sort where bitvector expected");
			return 0;
		}
		uint32_t w = api.get_bv_sort_size(ctx, s);
		if (w == 0 || check_z3_err()) {
			fail("invalid bitvector width in Z3 sort");
			return 0;
		}
		return w;
	}

	bool type_reaches_key(const Type &cur_in, const std::string &target_key, std::unordered_set<std::string> *vis) {
		const Type &cur = unwrap_ref(cur_in);
		if (cur.kind == TY_STRUCT || cur.kind == TY_UNION) {
			std::string ck = make_type_key(cur);
			if (ck == target_key) return true;
			if (!vis->insert(ck).second) return false;
			if (cur.kind == TY_STRUCT) {
				const StructDef *def = prog.find_struct(cur.name);
				if (!def) return false;
				for (size_t i = 0; i < def->fields.size(); i++) {
					if (type_reaches_key(def->fields[i].type, target_key, vis)) return true;
				}
				return false;
			}
			const UnionDef *def = prog.find_union(cur.name);
			if (!def) return false;
			for (size_t i = 0; i < def->variants.size(); i++) {
				if (type_reaches_key(def->variants[i], target_key, vis)) return true;
			}
			return false;
		}
		if (cur.kind == TY_SLICE || cur.kind == TY_DYN_ARRAY || cur.kind == TY_FIXED_ARRAY) {
			return cur.elem ? type_reaches_key(*cur.elem, target_key, vis) : false;
		}
		if (cur.kind == TY_MAP) {
			if (cur.key && type_reaches_key(*cur.key, target_key, vis)) return true;
			if (cur.elem && type_reaches_key(*cur.elem, target_key, vis)) return true;
			return false;
		}
		return false;
	}

	bool is_recursive_type(const Type &t_in) {
		const Type &t = unwrap_ref(t_in);
		if (t.kind != TY_STRUCT && t.kind != TY_UNION) return false;
		std::string key = make_type_key(t);
		std::unordered_map<std::string, bool>::const_iterator it = recursive_type_cache.find(key);
		if (it != recursive_type_cache.end()) return it->second;
		bool rec = false;
		std::unordered_set<std::string> vis;
		if (t.kind == TY_STRUCT) {
			const StructDef *def = prog.find_struct(t.name);
			if (def) {
				for (size_t i = 0; i < def->fields.size(); i++) {
					if (type_reaches_key(def->fields[i].type, key, &vis)) { rec = true; break; }
				}
			}
		} else {
			const UnionDef *def = prog.find_union(t.name);
			if (def) {
				for (size_t i = 0; i < def->variants.size(); i++) {
					if (type_reaches_key(def->variants[i], key, &vis)) { rec = true; break; }
				}
			}
		}
		recursive_type_cache[key] = rec;
		return rec;
	}

	z3::FuncDecl get_or_build_rec_proj(const std::string &key, size_t idx) {
		std::unordered_map<std::string, TupleInfo>::iterator it = tuple_cache.find(key);
		if (it == tuple_cache.end() || idx >= it->second.field_types.size()) return nullptr;
		if (it->second.projs[idx] != nullptr) return it->second.projs[idx];
		Type ft = it->second.field_types[idx];
		std::string fn = it->second.field_names[idx];
		z3::Sort dom = it->second.sort;
		z3::Sort fs = encode_sort(ft);
		if (!fs) return nullptr;
		z3::FuncDecl decl = api.mk_func_decl(ctx, mk_sym(key + "::rec_get_" + fn), 1, &dom, fs);
		tuple_cache[key].projs[idx] = decl;
		return decl;
	}

	z3::FuncDecl get_or_build_rec_ctor(const std::string &key) {
		std::unordered_map<std::string, TupleInfo>::iterator it = tuple_cache.find(key);
		if (it == tuple_cache.end()) return nullptr;
		if (it->second.ctor != nullptr) return it->second.ctor;
		std::vector<Type> ftypes = it->second.field_types;
		z3::Sort range = it->second.sort;
		std::vector<z3::Sort> dom;
		dom.reserve(ftypes.size());
		for (size_t i = 0; i < ftypes.size(); i++) {
			z3::Sort fs = encode_sort(ftypes[i]);
			if (!fs) return nullptr;
			dom.push_back(fs);
		}
		z3::FuncDecl decl = api.mk_func_decl(ctx, mk_sym("rec_mk_" + key), (unsigned)dom.size(), dom.empty() ? nullptr : dom.data(), range);
		tuple_cache[key].ctor = decl;
		return decl;
	}

	z3::Ast mk_tuple_val(const TupleInfo &info, const std::vector<z3::Ast> &fields) {
		for (size_t i = 0; i < fields.size(); i++) {
			if (!fields[i]) return nullptr;
		}
		z3::FuncDecl ctor = info.is_recursive ? get_or_build_rec_ctor(info.key) : info.ctor;
		if (!ctor) return nullptr;
		z3::Ast ast = api.mk_app(ctx, ctor, (unsigned)fields.size(), fields.data());
		if (ast) {
			tuple_fields[ast] = fields;
			if (info.is_recursive && quant_depth == 0 && rec_ctor_axioms_emitted.insert(ast).second) {
				for (size_t i = 0; i < fields.size() && i < info.field_types.size(); i++) {
					z3::FuncDecl proj = get_or_build_rec_proj(info.key, i);
					if (proj) {
						z3::Ast papp = api.mk_app(ctx, proj, 1, &ast);
						add_assert(api.mk_eq(ctx, papp, fields[i]));
					}
				}
			}
		}
		return ast;
	}

	z3::Ast get_tuple_field(z3::Ast base, const TupleInfo &info, size_t idx) {
		std::unordered_map<z3::Ast, std::vector<z3::Ast>>::const_iterator it = tuple_fields.find(base);
		if (it != tuple_fields.end() && idx < it->second.size()) {
			return it->second[idx];
		}
		z3::FuncDecl proj = info.is_recursive ? get_or_build_rec_proj(info.key, idx) : info.projs[idx];
		if (!proj) return nullptr;
		return api.mk_app(ctx, proj, 1, &base);
	}

	z3::Ast mk_tuple_eq(z3::Ast a, z3::Ast b) {
		std::unordered_map<z3::Ast, std::vector<z3::Ast>>::const_iterator ita = tuple_fields.find(a);
		std::unordered_map<z3::Ast, std::vector<z3::Ast>>::const_iterator itb = tuple_fields.find(b);
		if (ita != tuple_fields.end() && itb != tuple_fields.end() && ita->second.size() == itb->second.size()) {
			std::vector<z3::Ast> parts;
			parts.reserve(ita->second.size());
			for (size_t i = 0; i < ita->second.size(); i++) {
				parts.push_back(mk_tuple_eq(ita->second[i], itb->second[i]));
			}
			return mk_and_vec(parts);
		}
		return api.mk_eq(ctx, a, b);
	}

	z3::Ast mk_tuple_ite(z3::Ast c, z3::Ast tv, z3::Ast fv, const Type &t_in) {
		const Type &t = unwrap_ref(t_in);
		if (t.kind == TY_STRUCT || t.kind == TY_UNION || t.kind == TY_SLICE || t.kind == TY_DYN_ARRAY || t.kind == TY_MAP) {
			TupleInfo info;
			if (get_or_build_tuple(t, &info) && !info.is_empty_unit) {
				std::unordered_map<z3::Ast, std::vector<z3::Ast>>::const_iterator itt = tuple_fields.find(tv);
				std::unordered_map<z3::Ast, std::vector<z3::Ast>>::const_iterator itf = tuple_fields.find(fv);
				if (itt != tuple_fields.end() && itf != tuple_fields.end() &&
				    itt->second.size() == info.field_types.size() &&
				    itf->second.size() == info.field_types.size()) {
					std::vector<z3::Ast> merged;
					merged.reserve(info.field_types.size());
					for (size_t i = 0; i < info.field_types.size(); i++) {
						merged.push_back(mk_tuple_ite(c, itt->second[i], itf->second[i], info.field_types[i]));
					}
					return mk_tuple_val(info, merged);
				}
			}
		}
		return api.mk_ite(ctx, c, tv, fv);
	}

	z3::Ast mk_scalarized_var(const std::string &name, const Type &t_in, int depth, bool use_fresh) {
		const Type &t = unwrap_ref(t_in);
		if (depth < 4 && t.kind == TY_MAP && t.key && t.elem) {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return nullptr;
			z3::Sort ks = encode_sort(*t.key);
			z3::Sort vs = encode_sort(*t.elem);
			if (!ks || !vs) return nullptr;
			z3::Sort bv64 = api.mk_bv_sort(ctx, 64);
			z3::Sort pres_s = api.mk_array_sort(ctx, ks, api.mk_bool_sort(ctx));
			z3::Sort vals_s = api.mk_array_sort(ctx, ks, vs);
			std::string n0 = name + "$len";
			std::string n1 = name + "$present";
			std::string n2 = name + "$vals";
			z3::Ast f0 = use_fresh ? api.mk_fresh_const(ctx, n0.c_str(), bv64) : api.mk_const(ctx, mk_sym(n0), bv64);
			z3::Ast f1 = use_fresh ? api.mk_fresh_const(ctx, n1.c_str(), pres_s) : api.mk_const(ctx, mk_sym(n1), pres_s);
			z3::Ast f2 = use_fresh ? api.mk_fresh_const(ctx, n2.c_str(), vals_s) : api.mk_const(ctx, mk_sym(n2), vals_s);
			std::vector<z3::Ast> fields = {f0, f1, f2};
			return mk_tuple_val(info, fields);
		}
		if (depth < 4 && (t.kind == TY_STRUCT || t.kind == TY_UNION || t.kind == TY_SLICE || t.kind == TY_DYN_ARRAY)) {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return nullptr;
			if (!info.is_empty_unit && !info.is_recursive && info.field_types.size() <= 16) {
				std::vector<z3::Ast> fields;
				fields.reserve(info.field_types.size());
				for (size_t i = 0; i < info.field_types.size(); i++) {
					std::string fname = name + "$" + info.field_names[i];
					z3::Ast fv = mk_scalarized_var(fname, info.field_types[i], depth + 1, use_fresh);
					if (!fv) return nullptr;
					fields.push_back(fv);
				}
				return mk_tuple_val(info, fields);
			}
		}
		z3::Sort s = encode_sort(t);
		if (!s) return nullptr;
		if (use_fresh) {
			return api.mk_fresh_const(ctx, name.c_str(), s);
		}
		return api.mk_const(ctx, mk_sym(name), s);
	}

	z3::Symbol mk_sym(const std::string &s) {
		return api.mk_string_symbol(ctx, s.c_str());
	}

	z3::Ast mk_bv_u64(uint64_t val, uint32_t width) {
		if (width == 0 || width > 512) {
			fail("invalid bitvector width");
			return nullptr;
		}
		if (width <= 64) {
			return api.mk_unsigned_int64(ctx, val & bv_mask64(width), api.mk_bv_sort(ctx, width));
		}
		z3::Ast lo = api.mk_unsigned_int64(ctx, val, api.mk_bv_sort(ctx, 64));
		return api.mk_zero_ext(ctx, width - 64, lo);
	}

	z3::Ast mk_bv_u128(U128 val, uint32_t width) {
		if (width == 0 || width > 512) {
			fail("invalid bitvector width");
			return nullptr;
		}
		if (width <= 64) {
			return api.mk_unsigned_int64(ctx, val.lo & bv_mask64(width), api.mk_bv_sort(ctx, width));
		}
		z3::Sort bv64 = api.mk_bv_sort(ctx, 64);
		z3::Ast hi = api.mk_unsigned_int64(ctx, val.hi, bv64);
		z3::Ast lo = api.mk_unsigned_int64(ctx, val.lo, bv64);
		z3::Ast full = api.mk_concat(ctx, hi, lo);
		if (width == 128) {
			return full;
		}
		if (width < 128) {
			return api.mk_extract(ctx, width - 1, 0, full);
		}
		return api.mk_zero_ext(ctx, width - 128, full);
	}

	z3::Ast mk_and_vec(const std::vector<z3::Ast> &items) {
		if (items.empty()) return api.mk_true(ctx);
		if (items.size() == 1) return items[0];
		return api.mk_and(ctx, (unsigned)items.size(), items.data());
	}

	z3::Ast mk_or_vec(const std::vector<z3::Ast> &items) {
		if (items.empty()) return api.mk_false(ctx);
		if (items.size() == 1) return items[0];
		return api.mk_or(ctx, (unsigned)items.size(), items.data());
	}

	bool get_or_build_tuple(const Type &t_in, TupleInfo *out) {
		const Type &t = unwrap_ref(t_in);
		std::string key = make_type_key(t);
		std::unordered_map<std::string, TupleInfo>::iterator it = tuple_cache.find(key);
		if (it != tuple_cache.end()) {
			*out = it->second;
			return true;
		}
		if (encoding_sorts.count(key) > 0) {
			fail("recursive sort not supported in SMT encoding: " + key);
			return false;
		}
		encoding_sorts.insert(key);

		TupleInfo info;
		info.key = key;
		if ((t.kind == TY_STRUCT || t.kind == TY_UNION) && is_recursive_type(t)) {
			info.is_recursive = true;
			info.sort = api.mk_uninterpreted_sort(ctx, mk_sym("rec_" + key));
			if (t.kind == TY_STRUCT) {
				const StructDef *def = prog.find_struct(t.name);
				if (!def) {
					encoding_sorts.erase(key);
					fail("unknown struct type in SMT encoding: " + t.name);
					return false;
				}
				for (size_t i = 0; i < def->fields.size(); i++) {
					info.field_names.push_back(def->fields[i].name);
					info.field_types.push_back(def->fields[i].type);
				}
				if (info.field_names.empty()) {
					info.is_empty_unit = true;
					info.is_recursive = false;
					info.sort = api.mk_bv_sort(ctx, 1);
				}
			} else {
				const UnionDef *def = prog.find_union(t.name);
				if (!def) {
					encoding_sorts.erase(key);
					fail("unknown union type in SMT encoding: " + t.name);
					return false;
				}
				if (def->variants.empty()) {
					info.is_empty_unit = true;
					info.is_recursive = false;
					info.sort = api.mk_bv_sort(ctx, 1);
				} else {
					info.field_names.push_back("tag");
					info.field_types.push_back(Type::make_bv(32, false));
					for (size_t i = 0; i < def->variants.size(); i++) {
						char vname[32];
						snprintf(vname, sizeof(vname), "v%zu", i);
						info.field_names.push_back(vname);
						info.field_types.push_back(def->variants[i]);
					}
				}
			}
			info.projs.assign(info.field_names.size(), nullptr);
			encoding_sorts.erase(key);
			if (!info.sort || check_z3_err()) {
				return false;
			}
			tuple_cache[key] = info;
			*out = info;
			return true;
		}
		std::vector<z3::Symbol> field_syms;
		std::vector<z3::Sort> field_sorts;

		if (t.kind == TY_STRUCT) {
			const StructDef *def = prog.find_struct(t.name);
			if (!def) {
				encoding_sorts.erase(key);
				fail("unknown struct type in SMT encoding: " + t.name);
				return false;
			}
			bool prune = use_field_pruning && (whole_structs.count(t.name) == 0);
			const std::unordered_set<std::string> *used_set = nullptr;
			if (prune) {
				std::unordered_map<std::string, std::unordered_set<std::string>>::const_iterator uit = used_struct_fields.find(t.name);
				if (uit != used_struct_fields.end()) used_set = &uit->second;
			}
			for (size_t i = 0; i < def->fields.size(); i++) {
				if (prune && (used_set == nullptr || used_set->count(def->fields[i].name) == 0)) {
					continue;
				}
				z3::Sort fs = encode_sort(def->fields[i].type);
				if (!fs) {
					encoding_sorts.erase(key);
					return false;
				}
				std::string acc_name = t.name + "::" + def->fields[i].name;
				field_syms.push_back(mk_sym(acc_name));
				field_sorts.push_back(fs);
				info.field_names.push_back(def->fields[i].name);
				info.field_types.push_back(def->fields[i].type);
			}
			if (info.field_names.empty()) {
				info.is_empty_unit = true;
				info.sort = api.mk_bv_sort(ctx, 1);
				encoding_sorts.erase(key);
				tuple_cache[key] = info;
				*out = info;
				return !check_z3_err();
			}
		} else if (t.kind == TY_UNION) {
			const UnionDef *def = prog.find_union(t.name);
			if (!def) {
				encoding_sorts.erase(key);
				fail("unknown union type in SMT encoding: " + t.name);
				return false;
			}
			if (def->variants.empty()) {
				info.is_empty_unit = true;
				info.sort = api.mk_bv_sort(ctx, 1);
				encoding_sorts.erase(key);
				tuple_cache[key] = info;
				*out = info;
				return !check_z3_err();
			}
			field_syms.push_back(mk_sym(t.name + "::tag"));
			field_sorts.push_back(api.mk_bv_sort(ctx, 32));
			info.field_names.push_back("tag");
			info.field_types.push_back(Type::make_bv(32, false));
			for (size_t i = 0; i < def->variants.size(); i++) {
				z3::Sort vs = encode_sort(def->variants[i]);
				if (!vs) {
					encoding_sorts.erase(key);
					return false;
				}
				char vname[32];
				snprintf(vname, sizeof(vname), "v%zu", i);
				field_syms.push_back(mk_sym(t.name + "::" + vname));
				field_sorts.push_back(vs);
				info.field_names.push_back(vname);
				info.field_types.push_back(def->variants[i]);
			}
		} else if (t.kind == TY_SLICE || t.kind == TY_DYN_ARRAY) {
			if (!t.elem) {
				encoding_sorts.erase(key);
				fail("slice/dynamic array missing element type");
				return false;
			}
			z3::Sort es = encode_sort(*t.elem);
			if (!es) {
				encoding_sorts.erase(key);
				return false;
			}
			z3::Sort bv64 = api.mk_bv_sort(ctx, 64);
			z3::Sort arr_s = api.mk_array_sort(ctx, bv64, es);
			field_syms.push_back(mk_sym(key + "::len"));
			field_sorts.push_back(bv64);
			info.field_names.push_back("len");
			info.field_types.push_back(Type::make_bv(64, true));
			if (t.kind == TY_DYN_ARRAY) {
				field_syms.push_back(mk_sym(key + "::cap"));
				field_sorts.push_back(bv64);
				info.field_names.push_back("cap");
				info.field_types.push_back(Type::make_bv(64, true));
			}
			field_syms.push_back(mk_sym(key + "::data"));
			field_sorts.push_back(arr_s);
			info.field_names.push_back("data");
			info.field_types.push_back(Type::make_fixed_array(*t.elem, 0));
		} else if (t.kind == TY_MAP) {
			if (!t.key || !t.elem) {
				encoding_sorts.erase(key);
				fail("map missing key or value type");
				return false;
			}
			z3::Sort ks = encode_sort(*t.key);
			z3::Sort vs = encode_sort(*t.elem);
			if (!ks || !vs) {
				encoding_sorts.erase(key);
				return false;
			}
			z3::Sort bv64 = api.mk_bv_sort(ctx, 64);
			z3::Sort pres_s = api.mk_array_sort(ctx, ks, api.mk_bool_sort(ctx));
			z3::Sort vals_s = api.mk_array_sort(ctx, ks, vs);
			field_syms.push_back(mk_sym(key + "::len"));
			field_sorts.push_back(bv64);
			info.field_names.push_back("len");
			info.field_types.push_back(Type::make_bv(64, true));
			field_syms.push_back(mk_sym(key + "::present"));
			field_sorts.push_back(pres_s);
			info.field_names.push_back("present");
			info.field_types.push_back(Type::make_unit());
			field_syms.push_back(mk_sym(key + "::vals"));
			field_sorts.push_back(vals_s);
			info.field_names.push_back("vals");
			info.field_types.push_back(Type::make_unit());
		} else {
			encoding_sorts.erase(key);
			fail("internal error: non-tuple type passed to get_or_build_tuple");
			return false;
		}

		info.projs.resize(field_sorts.size(), nullptr);
		info.sort = api.mk_tuple_sort(
			ctx,
			mk_sym("mk_" + key),
			(unsigned)field_sorts.size(),
			field_syms.data(),
			field_sorts.data(),
			&info.ctor,
			info.projs.data()
		);
		encoding_sorts.erase(key);
		if (!info.sort || check_z3_err()) {
			return false;
		}
		tuple_cache[key] = info;
		*out = info;
		return true;
	}

	z3::Sort encode_sort(const Type &t_in) {
		const Type &t = unwrap_ref(t_in);
		switch (t.kind) {
		case TY_BOOL:
			return api.mk_bool_sort(ctx);
		case TY_UNIT:
			return api.mk_bv_sort(ctx, 1);
		case TY_MATH_INT:
			return api.mk_int_sort(ctx);
		case TY_BV:
			if (t.bv_width == 0 || t.bv_width > 512) {
				fail("unsupported bitvector width in SMT encoding");
				return nullptr;
			}
			return api.mk_bv_sort(ctx, t.bv_width);
		case TY_ENUM: {
			uint32_t w = bv_like_width(prog, t);
			if (w == 0 || w > 512) {
				fail("unsupported enum width in SMT encoding: " + t.name);
				return nullptr;
			}
			return api.mk_bv_sort(ctx, w);
		}
		case TY_BIT_SET:
			if (t.bv_width == 0 || t.bv_width > 512) {
				fail("unsupported bit_set width in SMT encoding");
				return nullptr;
			}
			return api.mk_bv_sort(ctx, t.bv_width);
		case TY_FLOAT: {
			uint32_t fw = t.bv_width > 0 ? t.bv_width : 64;
			return api.mk_bv_sort(ctx, fw);
		}
		case TY_STRUCT:
		case TY_UNION:
		case TY_SLICE:
		case TY_DYN_ARRAY:
		case TY_MAP: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) {
				return nullptr;
			}
			return info.sort;
		}
		case TY_FIXED_ARRAY: {
			if (!t.elem) {
				fail("fixed array missing element type");
				return nullptr;
			}
			z3::Sort es = encode_sort(*t.elem);
			if (!es) return nullptr;
			return api.mk_array_sort(ctx, api.mk_bv_sort(ctx, 64), es);
		}
		case TY_REF:
			return nullptr;
		}
		fail("unhandled type kind in SMT encoding");
		return nullptr;
	}

	z3::Ast mk_default_val(const Type &t_in) {
		const Type &t = unwrap_ref(t_in);
		switch (t.kind) {
		case TY_BOOL:
			return api.mk_false(ctx);
		case TY_UNIT:
			return mk_bv_u64(0, 1);
		case TY_MATH_INT:
			return api.mk_int64(ctx, 0, api.mk_int_sort(ctx));
		case TY_BV:
		case TY_BIT_SET:
			return mk_bv_u64(0, t.bv_width);
		case TY_FLOAT:
			return mk_bv_u64(0, t.bv_width > 0 ? t.bv_width : 64);
		case TY_ENUM: {
			uint32_t w = bv_like_width(prog, t);
			const EnumDef *def = prog.find_enum(t.name);
			if (def && !def->variants.empty()) {
				return mk_bv_u64((uint64_t)def->variants[0].value, w);
			}
			return mk_bv_u64(0, w);
		}
		case TY_STRUCT: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return nullptr;
			if (info.is_empty_unit) return mk_bv_u64(0, 1);
			if (info.is_recursive) {
				std::unordered_map<std::string, z3::Ast>::const_iterator dit = rec_defaults.find(info.key);
				if (dit != rec_defaults.end()) return dit->second;
				z3::Ast def = api.mk_const(ctx, mk_sym("rec_default_" + info.key), info.sort);
				rec_defaults[info.key] = def;
				return def;
			}
			std::vector<z3::Ast> args;
			for (size_t i = 0; i < info.field_types.size(); i++) {
				z3::Ast dv = mk_default_val(info.field_types[i]);
				if (!dv) return nullptr;
				args.push_back(dv);
			}
			return mk_tuple_val(info, args);
		}
		case TY_UNION: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return nullptr;
			if (info.is_empty_unit) return mk_bv_u64(0, 1);
			if (info.is_recursive) {
				std::unordered_map<std::string, z3::Ast>::const_iterator dit = rec_defaults.find(info.key);
				if (dit != rec_defaults.end()) return dit->second;
				z3::Ast def = api.mk_const(ctx, mk_sym("rec_default_" + info.key), info.sort);
				rec_defaults[info.key] = def;
				if (quant_depth == 0 && !info.field_names.empty()) {
					z3::Ast tag_e = get_tuple_field(def, info, 0);
					if (tag_e) add_assert(api.mk_eq(ctx, tag_e, mk_bv_u64(0, 32)));
				}
				return def;
			}
			std::vector<z3::Ast> args;
			args.push_back(mk_bv_u64(0, 32));
			for (size_t i = 1; i < info.field_types.size(); i++) {
				z3::Ast dv = mk_default_val(info.field_types[i]);
				if (!dv) return nullptr;
				args.push_back(dv);
			}
			return mk_tuple_val(info, args);
		}
		case TY_SLICE:
		case TY_DYN_ARRAY: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return nullptr;
			z3::Ast elem_def = mk_default_val(*t.elem);
			if (!elem_def) return nullptr;
			z3::Sort bv64 = api.mk_bv_sort(ctx, 64);
			z3::Ast arr = api.mk_const_array(ctx, bv64, elem_def);
			z3::Ast zero = mk_bv_u64(0, 64);
			std::vector<z3::Ast> args;
			args.push_back(zero);
			if (t.kind == TY_DYN_ARRAY) args.push_back(zero);
			args.push_back(arr);
			return mk_tuple_val(info, args);
		}
		case TY_FIXED_ARRAY: {
			z3::Ast elem_def = mk_default_val(*t.elem);
			if (!elem_def) return nullptr;
			return api.mk_const_array(ctx, api.mk_bv_sort(ctx, 64), elem_def);
		}
		case TY_MAP: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info) || !t.key || !t.elem) return nullptr;
			z3::Sort ks = encode_sort(*t.key);
			z3::Ast vdef = mk_default_val(*t.elem);
			if (!ks || !vdef) return nullptr;
			z3::Ast zero = mk_bv_u64(0, 64);
			z3::Ast empty_pres = api.mk_const_array(ctx, ks, api.mk_false(ctx));
			z3::Ast empty_vals = api.mk_const_array(ctx, ks, vdef);
			std::vector<z3::Ast> args = {zero, empty_pres, empty_vals};
			return mk_tuple_val(info, args);
		}
		case TY_REF:
			return nullptr;
		}
		fail("unhandled type in mk_default_val");
		return nullptr;
	}

	z3::Ast coerce_bv_width(z3::Ast a, uint32_t src_w, uint32_t dst_w, bool src_signed) {
		if (!a || src_w == 0 || dst_w == 0) {
			fail("invalid bitvector operand/width in coerce_bv_width");
			return nullptr;
		}
		if (src_w == dst_w) return a;
		if (dst_w < src_w) {
			return api.mk_extract(ctx, dst_w - 1, 0, a);
		}
		if (src_signed) {
			return api.mk_sign_ext(ctx, dst_w - src_w, a);
		}
		return api.mk_zero_ext(ctx, dst_w - src_w, a);
	}

	z3::Ast ast_to_bv64(z3::Ast a, const Type &src_t_in) {
		if (!a) return nullptr;
		const Type &src_t = unwrap_ref(src_t_in);
		if (src_t.kind == TY_MATH_INT) {
			return api.mk_int2bv(ctx, 64, a);
		}
		if (is_bv_like_kind(src_t.kind)) {
			uint32_t w = bv_sort_width(a);
			if (w == 0) return nullptr;
			return coerce_bv_width(a, w, 64, bv_like_signed(prog, src_t));
		}
		if (src_t.kind == TY_BOOL) {
			return api.mk_ite(ctx, a, mk_bv_u64(1, 64), mk_bv_u64(0, 64));
		}
		fail("cannot convert index/value to bv64");
		return nullptr;
	}

	void assert_type_wellformedness(z3::Ast ast, const Type &t_in, int depth) {
		if (!ast || depth > 4) return;
		const Type &t = unwrap_ref(t_in);
		if (t.kind == TY_ENUM) {
			const EnumDef *def = prog.find_enum(t.name);
			if (def && !def->variants.empty()) {
				std::vector<z3::Ast> choices;
				for (size_t i = 0; i < def->variants.size(); i++) {
					choices.push_back(api.mk_eq(ctx, ast, mk_bv_u64((uint64_t)def->variants[i].value, def->bv_width)));
				}
				add_assert(mk_or_vec(choices));
			}
		} else if (t.kind == TY_SLICE || t.kind == TY_DYN_ARRAY) {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return;
			z3::Ast len_ast = get_tuple_field(ast, info, 0);
			z3::Ast zero = mk_bv_u64(0, 64);
			add_assert(api.mk_bvsge(ctx, len_ast, zero));
			if (t.kind == TY_DYN_ARRAY) {
				z3::Ast cap_ast = get_tuple_field(ast, info, 1);
				add_assert(api.mk_bvsge(ctx, cap_ast, len_ast));
			}
		} else if (t.kind == TY_MAP) {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return;
			z3::Ast len_ast = get_tuple_field(ast, info, 0);
			z3::Ast zero = mk_bv_u64(0, 64);
			add_assert(api.mk_bvsge(ctx, len_ast, zero));
			if (t.key) {
				z3::Sort ks = encode_sort(*t.key);
				if (ks) {
					z3::Ast pres_ast = get_tuple_field(ast, info, 1);
					z3::Ast kv = api.mk_fresh_const(ctx, "mk", ks);
					z3::App kapp = api.to_app(ctx, kv);
					z3::Ast sel = api.mk_select(ctx, pres_ast, kv);
					z3::Ast body = api.mk_implies(ctx, sel, api.mk_bvsgt(ctx, len_ast, zero));
					add_assert(api.mk_forall_const(ctx, 0, 1, &kapp, 0, nullptr, body));
				}
			}
		} else if (t.kind == TY_STRUCT) {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return;
			if (info.is_empty_unit) {
				add_assert(api.mk_eq(ctx, ast, mk_bv_u64(0, 1)));
				return;
			}
			if (info.is_recursive && depth > 0) return;
			for (size_t i = 0; i < info.field_types.size(); i++) {
				const Type &ft = unwrap_ref(info.field_types[i]);
				if (info.is_recursive && is_recursive_type(ft)) continue;
				if (ft.kind == TY_ENUM || ft.kind == TY_SLICE || ft.kind == TY_DYN_ARRAY || ft.kind == TY_MAP || ft.kind == TY_STRUCT || ft.kind == TY_UNION) {
					z3::Ast fv = get_tuple_field(ast, info, i);
					if (fv) assert_type_wellformedness(fv, ft, depth + 1);
				}
			}
		} else if (t.kind == TY_UNION) {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return;
			if (info.is_empty_unit) {
				add_assert(api.mk_eq(ctx, ast, mk_bv_u64(0, 1)));
				return;
			}
			const UnionDef *def = prog.find_union(t.name);
			if (def && !def->variants.empty()) {
				z3::Ast tag_ast = get_tuple_field(ast, info, 0);
				if (tag_ast) add_assert(api.mk_bvult(ctx, tag_ast, mk_bv_u64((uint64_t)def->variants.size(), 32)));
			}
		} else if (t.kind == TY_UNIT) {
			add_assert(api.mk_eq(ctx, ast, mk_bv_u64(0, 1)));
		}
	}

	bool declare_env_var(const std::string &name, const Type &t) {
		if (var_asts.count(name) > 0) {
			return true;
		}
		z3::Ast v = mk_scalarized_var(name, t, 0, false);
		if (!v || check_z3_err()) return false;
		var_asts[name] = v;
		var_types[name] = t;
		assert_type_wellformedness(v, t, 0);
		return !check_z3_err();
	}

	z3::Ast lookup_var(const std::string &name, const Type &t) {
		if (in_old) {
			std::string old_name = "old_" + name;
			for (size_t i = scopes.size(); i > 0; i--) {
				std::unordered_map<std::string, z3::Ast>::const_iterator it = scopes[i - 1].find(old_name);
				if (it != scopes[i - 1].end()) return it->second;
			}
			std::unordered_map<std::string, z3::Ast>::const_iterator oit = var_asts.find(old_name);
			if (oit != var_asts.end()) return oit->second;
		}
		for (size_t i = scopes.size(); i > 0; i--) {
			std::unordered_map<std::string, z3::Ast>::const_iterator it = scopes[i - 1].find(name);
			if (it != scopes[i - 1].end()) return it->second;
		}
		std::unordered_map<std::string, z3::Ast>::const_iterator it = var_asts.find(name);
		if (it != var_asts.end()) return it->second;
		if (!declare_env_var(name, t)) return nullptr;
		return var_asts[name];
	}

	z3::Ast encode_clz_rec(z3::Ast x, uint32_t w) {
		if (w == 1) {
			return api.mk_ite(ctx, api.mk_eq(ctx, x, mk_bv_u64(0, 1)), mk_bv_u64(1, 1), mk_bv_u64(0, 1));
		}
		uint32_t lo_w = w / 2;
		uint32_t hi_w = w - lo_w;
		z3::Ast hi = api.mk_extract(ctx, w - 1, lo_w, x);
		z3::Ast lo = api.mk_extract(ctx, lo_w - 1, 0, x);
		z3::Ast hi_zero = api.mk_eq(ctx, hi, mk_bv_u64(0, hi_w));
		z3::Ast clz_hi = api.mk_zero_ext(ctx, w - hi_w, encode_clz_rec(hi, hi_w));
		z3::Ast clz_lo = api.mk_bvadd(ctx, mk_bv_u64(hi_w, w), api.mk_zero_ext(ctx, w - lo_w, encode_clz_rec(lo, lo_w)));
		return api.mk_ite(ctx, hi_zero, clz_lo, clz_hi);
	}

	z3::Ast encode_ctz_rec(z3::Ast x, uint32_t w) {
		if (w == 1) {
			return api.mk_ite(ctx, api.mk_eq(ctx, x, mk_bv_u64(0, 1)), mk_bv_u64(1, 1), mk_bv_u64(0, 1));
		}
		uint32_t lo_w = w / 2;
		uint32_t hi_w = w - lo_w;
		z3::Ast hi = api.mk_extract(ctx, w - 1, lo_w, x);
		z3::Ast lo = api.mk_extract(ctx, lo_w - 1, 0, x);
		z3::Ast lo_zero = api.mk_eq(ctx, lo, mk_bv_u64(0, lo_w));
		z3::Ast ctz_lo = api.mk_zero_ext(ctx, w - lo_w, encode_ctz_rec(lo, lo_w));
		z3::Ast ctz_hi = api.mk_bvadd(ctx, mk_bv_u64(lo_w, w), api.mk_zero_ext(ctx, w - hi_w, encode_ctz_rec(hi, hi_w)));
		return api.mk_ite(ctx, lo_zero, ctz_hi, ctz_lo);
	}

	z3::Ast encode_popcount_rec(z3::Ast x, uint32_t w, uint32_t *out_w) {
		if (w == 1) {
			*out_w = 1;
			return x;
		}
		uint32_t lo_w = w / 2;
		uint32_t hi_w = w - lo_w;
		z3::Ast hi = api.mk_extract(ctx, w - 1, lo_w, x);
		z3::Ast lo = api.mk_extract(ctx, lo_w - 1, 0, x);
		uint32_t pc_hi_w = 0;
		uint32_t pc_lo_w = 0;
		z3::Ast pc_hi = encode_popcount_rec(hi, hi_w, &pc_hi_w);
		z3::Ast pc_lo = encode_popcount_rec(lo, lo_w, &pc_lo_w);
		uint32_t tw = popcount_bits_needed(w);
		pc_hi = coerce_bv_width(pc_hi, pc_hi_w, tw, false);
		pc_lo = coerce_bv_width(pc_lo, pc_lo_w, tw, false);
		*out_w = tw;
		return api.mk_bvadd(ctx, pc_hi, pc_lo);
	}

	z3::Ast mk_float_uf_app(const std::string &name, const std::vector<z3::Sort> &dom, z3::Sort range, const std::vector<z3::Ast> &args) {
		z3::FuncDecl decl = nullptr;
		std::unordered_map<std::string, z3::FuncDecl>::iterator it = uf_cache.find(name);
		if (it != uf_cache.end()) {
			decl = it->second;
		} else {
			decl = api.mk_func_decl(ctx, mk_sym(name), (unsigned)dom.size(), dom.empty() ? nullptr : dom.data(), range);
			uf_cache[name] = decl;
		}
		return api.mk_app(ctx, decl, (unsigned)args.size(), args.empty() ? nullptr : args.data());
	}

	z3::Ast encode_cast(z3::Ast a, const Type &src_in, const Type &dst_in, bool is_bitcast = false) {
		if (!a) return nullptr;
		const Type &src = unwrap_ref(src_in);
		const Type &dst = unwrap_ref(dst_in);
		if (src.equals(dst)) return a;

		if (src.kind == TY_FLOAT || dst.kind == TY_FLOAT) {
			if (is_bitcast) {
				z3::Sort ss = api.get_sort(ctx, a);
				z3::Sort ds = encode_sort(dst);
				if (ss == ds) return a;
				if (is_bv_like_kind(src.kind) || src.kind == TY_FLOAT) {
					uint32_t sw = api.get_bv_sort_size(ctx, ss);
					if (is_bv_like_kind(dst.kind) || dst.kind == TY_FLOAT) {
						uint32_t dw = dst.kind == TY_FLOAT ? (dst.bv_width > 0 ? dst.bv_width : 64) : bv_like_width(prog, dst);
						return coerce_bv_width(a, sw, dw, false);
					}
				}
			}
			z3::Sort ss = api.get_sort(ctx, a);
			z3::Sort ds = encode_sort(dst);
			if (!ds) return nullptr;
			std::string cname = "__vir_fcast_" + make_type_key(src) + "_to_" + make_type_key(dst);
			return mk_float_uf_app(cname, {ss}, ds, {a});
		}

		if (src.kind == TY_BOOL) {
			if (dst.kind == TY_BOOL) return a;
			if (is_bv_like_kind(dst.kind)) {
				uint32_t dw = bv_like_width(prog, dst);
				return api.mk_ite(ctx, a, mk_bv_u64(1, dw), mk_bv_u64(0, dw));
			}
			if (dst.kind == TY_MATH_INT) {
				z3::Sort int_s = api.mk_int_sort(ctx);
				return api.mk_ite(ctx, a, api.mk_int64(ctx, 1, int_s), api.mk_int64(ctx, 0, int_s));
			}
		} else if (is_bv_like_kind(src.kind)) {
			uint32_t sw = bv_sort_width(a);
			if (sw == 0) return nullptr;
			bool ssigned = bv_like_signed(prog, src);
			if (is_bv_like_kind(dst.kind)) {
				uint32_t dw = bv_like_width(prog, dst);
				return coerce_bv_width(a, sw, dw, ssigned);
			}
			if (dst.kind == TY_BOOL) {
				return api.mk_not(ctx, api.mk_eq(ctx, a, mk_bv_u64(0, sw)));
			}
			if (dst.kind == TY_MATH_INT) {
				return api.mk_bv2int(ctx, a, ssigned);
			}
		} else if (src.kind == TY_MATH_INT) {
			if (dst.kind == TY_MATH_INT) return a;
			if (is_bv_like_kind(dst.kind)) {
				uint32_t dw = bv_like_width(prog, dst);
				return api.mk_int2bv(ctx, dw, a);
			}
			if (dst.kind == TY_BOOL) {
				z3::Sort int_s = api.mk_int_sort(ctx);
				return api.mk_not(ctx, api.mk_eq(ctx, a, api.mk_int64(ctx, 0, int_s)));
			}
		}

		z3::Sort ss = api.get_sort(ctx, a);
		z3::Sort ds = encode_sort(dst);
		if (ss == ds) return a;
		fail("unsupported cast in SMT encoding from " + type_to_string(src) + " to " + type_to_string(dst));
		return nullptr;
	}

	z3::Ast encode_unary(const ExprPtr &e) {
		if (e->args.size() != 1) {
			fail("unary expression requires 1 argument");
			return nullptr;
		}
		z3::Ast a = encode_expr(e->args[0]);
		if (!a) return nullptr;
		const Type &at = unwrap_ref(e->args[0]->type);
		const Type &rt = unwrap_ref(e->type);

		switch (e->uop) {
		case UOP_NOT:
			if (at.kind == TY_BOOL) return api.mk_not(ctx, a);
			if (is_bv_like_kind(at.kind)) {
				uint32_t aw = api.get_bv_sort_size(ctx, api.get_sort(ctx, a));
				return api.mk_eq(ctx, a, mk_bv_u64(0, aw));
			}
			fail("invalid operand type for logical not");
			return nullptr;
		case UOP_BV_NOT:
			if (!is_bv_like_kind(at.kind)) {
				fail("bitwise not requires bitvector operand");
				return nullptr;
			}
			return api.mk_bvnot(ctx, a);
		case UOP_NEG:
			if (at.kind == TY_MATH_INT) return api.mk_unary_minus(ctx, a);
			if (at.kind == TY_FLOAT) {
				z3::Sort fs = api.get_sort(ctx, a);
				return mk_float_uf_app("__vir_fneg_" + make_type_key(at), {fs}, fs, {a});
			}
			if (is_bv_like_kind(at.kind)) return api.mk_bvneg(ctx, a);
			fail("negation requires numeric operand");
			return nullptr;
		case UOP_ABS:
			if (at.kind == TY_MATH_INT) {
				z3::Ast zero = api.mk_int64(ctx, 0, api.mk_int_sort(ctx));
				return api.mk_ite(ctx, api.mk_lt(ctx, a, zero), api.mk_unary_minus(ctx, a), a);
			}
			if (at.kind == TY_FLOAT) {
				z3::Sort fs = api.get_sort(ctx, a);
				return mk_float_uf_app("__vir_fabs_" + make_type_key(at), {fs}, fs, {a});
			}
			if (is_bv_like_kind(at.kind)) {
				uint32_t aw = api.get_bv_sort_size(ctx, api.get_sort(ctx, a));
				return api.mk_ite(ctx, api.mk_bvslt(ctx, a, mk_bv_u64(0, aw)), api.mk_bvneg(ctx, a), a);
			}
			fail("abs requires numeric operand");
			return nullptr;
		case UOP_CLZ: {
			if (!is_bv_like_kind(at.kind)) {
				fail("clz requires bitvector operand");
				return nullptr;
			}
			uint32_t aw = api.get_bv_sort_size(ctx, api.get_sort(ctx, a));
			z3::Ast res = encode_clz_rec(a, aw);
			if (rt.kind == TY_MATH_INT) return api.mk_bv2int(ctx, res, false);
			if (is_bv_like_kind(rt.kind)) return coerce_bv_width(res, aw, bv_like_width(prog, rt), false);
			return res;
		}
		case UOP_CTZ: {
			if (!is_bv_like_kind(at.kind)) {
				fail("ctz requires bitvector operand");
				return nullptr;
			}
			uint32_t aw = api.get_bv_sort_size(ctx, api.get_sort(ctx, a));
			z3::Ast res = encode_ctz_rec(a, aw);
			if (rt.kind == TY_MATH_INT) return api.mk_bv2int(ctx, res, false);
			if (is_bv_like_kind(rt.kind)) return coerce_bv_width(res, aw, bv_like_width(prog, rt), false);
			return res;
		}
		case UOP_POPCOUNT: {
			if (!is_bv_like_kind(at.kind)) {
				fail("popcount requires bitvector operand");
				return nullptr;
			}
			uint32_t aw = api.get_bv_sort_size(ctx, api.get_sort(ctx, a));
			uint32_t rw = 0;
			z3::Ast res = encode_popcount_rec(a, aw, &rw);
			if (rt.kind == TY_MATH_INT) return api.mk_bv2int(ctx, res, false);
			if (is_bv_like_kind(rt.kind)) return coerce_bv_width(res, rw, bv_like_width(prog, rt), false);
			return coerce_bv_width(res, rw, aw, false);
		}
		case UOP_BITREV: {
			if (!is_bv_like_kind(at.kind)) {
				fail("bitrev requires bitvector operand");
				return nullptr;
			}
			uint32_t aw = api.get_bv_sort_size(ctx, api.get_sort(ctx, a));
			z3::Ast acc = api.mk_extract(ctx, 0, 0, a);
			for (uint32_t bi = 1; bi < aw; bi++) {
				acc = api.mk_concat(ctx, acc, api.mk_extract(ctx, bi, bi, a));
			}
			if (is_bv_like_kind(rt.kind)) return coerce_bv_width(acc, aw, bv_like_width(prog, rt), false);
			return acc;
		}
		case UOP_BSWAP: {
			if (!is_bv_like_kind(at.kind)) {
				fail("bswap requires bitvector operand");
				return nullptr;
			}
			uint32_t aw = api.get_bv_sort_size(ctx, api.get_sort(ctx, a));
			if (aw < 8 || (aw % 8) != 0) return a;
			uint32_t nbytes = aw / 8;
			z3::Ast acc = api.mk_extract(ctx, 7, 0, a);
			for (uint32_t bi = 1; bi < nbytes; bi++) {
				acc = api.mk_concat(ctx, acc, api.mk_extract(ctx, bi * 8 + 7, bi * 8, a));
			}
			if (is_bv_like_kind(rt.kind)) return coerce_bv_width(acc, aw, bv_like_width(prog, rt), false);
			return acc;
		}
		}
		fail("unhandled unary operator in SMT encoding");
		return nullptr;
	}

	z3::Ast encode_shift(BinaryOp op, z3::Ast a, const Type &at, z3::Ast b, const Type &bt) {
		uint32_t aw = bv_sort_width(a);
		if (aw == 0) return nullptr;
		z3::Ast sh = b;
		if (bt.kind == TY_MATH_INT) {
			uint32_t bw = aw > 64 ? aw : 64;
			z3::Ast b_bv = api.mk_int2bv(ctx, bw, b);
			z3::Ast range_p[2] = {
				api.mk_lt(ctx, b, api.mk_int64(ctx, 0, api.mk_int_sort(ctx))),
				api.mk_ge(ctx, b, api.mk_int64(ctx, (int64_t)aw, api.mk_int_sort(ctx)))
			};
			z3::Ast too_big = api.mk_or(ctx, 2, range_p);
			z3::Ast safe = coerce_bv_width(b_bv, bw, aw, false);
			if (!safe) return nullptr;
			sh = api.mk_ite(ctx, too_big, mk_bv_u64(aw, aw), safe);
		} else {
			uint32_t bw = bv_sort_width(b);
			if (bw == 0) return nullptr;
			if (bw < aw) {
				sh = api.mk_zero_ext(ctx, aw - bw, b);
			} else if (bw > aw) {
				z3::Ast limit = mk_bv_u64(aw, bw);
				z3::Ast s_range[2] = {api.mk_bvslt(ctx, b, mk_bv_u64(0, bw)), api.mk_bvsge(ctx, b, limit)};
				z3::Ast too_big = bv_like_signed(prog, bt)
					? api.mk_or(ctx, 2, s_range)
					: api.mk_bvuge(ctx, b, limit);
				z3::Ast trunc = api.mk_extract(ctx, aw - 1, 0, b);
				sh = api.mk_ite(ctx, too_big, mk_bv_u64(aw, aw), trunc);
			}
		}
		if (!sh) return nullptr;
		if (op == BOP_SHL) return api.mk_bvshl(ctx, a, sh);
		if (op == BOP_LSHR) return api.mk_bvlshr(ctx, a, sh);
		return api.mk_bvashr(ctx, a, sh);
	}

	bool try_compute_math_int_bv_bits(const ExprPtr &e, uint32_t *out_bits) const {
		if (!e || !out_bits) return false;
		const Type &t = unwrap_ref(e->type);
		if (is_bv_like_kind(t.kind)) {
			uint32_t w = bv_like_width(prog, t);
			if (w == 0 || w > 128) return false;
			*out_bits = bv_like_signed(prog, t) ? w : (w + 1);
			return true;
		}
		if (e->kind == EX_INT_LIT) {
			const std::string &s = e->int_str;
			size_t start = (!s.empty() && (s[0] == '-' || s[0] == '+')) ? 1 : 0;
			size_t digits = s.size() > start ? (s.size() - start) : 1;
			if (digits > 38) return false;
			uint32_t b = (uint32_t)(digits * 4 + 2);
			if (b > 130) b = 130;
			*out_bits = b;
			return true;
		}
		if (e->kind == EX_MATH_INT && e->args.size() == 1) {
			return try_compute_math_int_bv_bits(e->args[0], out_bits);
		}
		if (e->kind == EX_UNARY && e->uop == UOP_NEG && e->args.size() == 1) {
			uint32_t b = 0;
			if (!try_compute_math_int_bv_bits(e->args[0], &b) || b + 1 > 256) return false;
			*out_bits = b + 1;
			return true;
		}
		if (e->kind == EX_ITE && e->args.size() == 3) {
			uint32_t bt_bits = 0, bf_bits = 0;
			if (!try_compute_math_int_bv_bits(e->args[1], &bt_bits)) return false;
			if (!try_compute_math_int_bv_bits(e->args[2], &bf_bits)) return false;
			*out_bits = bt_bits > bf_bits ? bt_bits : bf_bits;
			return true;
		}
		if (e->kind == EX_BINARY && e->args.size() == 2) {
			uint32_t bl = 0, br = 0;
			if (!try_compute_math_int_bv_bits(e->args[0], &bl)) return false;
			if (!try_compute_math_int_bv_bits(e->args[1], &br)) return false;
			if (e->bop == BOP_INT_ADD || e->bop == BOP_INT_SUB || e->bop == BOP_ADD || e->bop == BOP_SUB) {
				uint32_t m = (bl > br ? bl : br) + 1;
				if (m > 256) return false;
				*out_bits = m;
				return true;
			}
			if (e->bop == BOP_INT_MUL || e->bop == BOP_MUL) {
				uint32_t m = bl + br;
				if (m > 256) return false;
				*out_bits = m;
				return true;
			}
		}
		return false;
	}

	z3::Ast encode_math_int_as_sbv(const ExprPtr &e, uint32_t width) {
		const Type &t = unwrap_ref(e->type);
		if (is_bv_like_kind(t.kind)) {
			z3::Ast v = encode_expr(e);
			if (!v) return nullptr;
			uint32_t vw = api.get_bv_sort_size(ctx, api.get_sort(ctx, v));
			return coerce_bv_width(v, vw, width, bv_like_signed(prog, t));
		}
		if (e->kind == EX_INT_LIT) {
			z3::Sort s = api.mk_bv_sort(ctx, width);
			const std::string &str = e->int_str;
			if (!str.empty() && str[0] == '-') {
				z3::Ast mag = api.mk_numeral(ctx, str.c_str() + 1, s);
				return api.mk_bvneg(ctx, mag);
			}
			const char *p = (!str.empty() && str[0] == '+') ? (str.c_str() + 1) : str.c_str();
			return api.mk_numeral(ctx, p, s);
		}
		if (e->kind == EX_MATH_INT && e->args.size() == 1) {
			return encode_math_int_as_sbv(e->args[0], width);
		}
		if (e->kind == EX_UNARY && e->uop == UOP_NEG && e->args.size() == 1) {
			z3::Ast v = encode_math_int_as_sbv(e->args[0], width);
			return v ? api.mk_bvneg(ctx, v) : nullptr;
		}
		if (e->kind == EX_ITE && e->args.size() == 3) {
			z3::Ast c = encode_expr(e->args[0]);
			z3::Ast tv = encode_math_int_as_sbv(e->args[1], width);
			z3::Ast fv = encode_math_int_as_sbv(e->args[2], width);
			if (!c || !tv || !fv) return nullptr;
			return api.mk_ite(ctx, c, tv, fv);
		}
		if (e->kind == EX_BINARY && e->args.size() == 2) {
			z3::Ast l = encode_math_int_as_sbv(e->args[0], width);
			z3::Ast r = encode_math_int_as_sbv(e->args[1], width);
			if (!l || !r) return nullptr;
			if (e->bop == BOP_INT_ADD || e->bop == BOP_ADD) return api.mk_bvadd(ctx, l, r);
			if (e->bop == BOP_INT_SUB || e->bop == BOP_SUB) return api.mk_bvsub(ctx, l, r);
			if (e->bop == BOP_INT_MUL || e->bop == BOP_MUL) return api.mk_bvmul(ctx, l, r);
		}
		return nullptr;
	}

	static void collect_math_add_terms(const ExprPtr &e, bool neg, std::vector<std::pair<bool, ExprPtr>> *terms) {
		if (!e) return;
		if (e->kind == EX_MATH_INT && e->args.size() == 1) {
			collect_math_add_terms(e->args[0], neg, terms);
			return;
		}
		if (e->kind == EX_UNARY && e->uop == UOP_NEG && e->args.size() == 1 && unwrap_ref(e->type).kind == TY_MATH_INT) {
			collect_math_add_terms(e->args[0], !neg, terms);
			return;
		}
		if (e->kind == EX_BINARY && e->args.size() == 2 && unwrap_ref(e->type).kind == TY_MATH_INT) {
			if (e->bop == BOP_INT_ADD) {
				collect_math_add_terms(e->args[0], neg, terms);
				collect_math_add_terms(e->args[1], neg, terms);
				return;
			}
			if (e->bop == BOP_INT_SUB) {
				collect_math_add_terms(e->args[0], neg, terms);
				collect_math_add_terms(e->args[1], !neg, terms);
				return;
			}
		}
		terms->push_back(std::make_pair(neg, e));
	}

	static bool math_term_same(const ExprPtr &a, const ExprPtr &b) {
		if (a.get() == b.get()) return true;
		if (!a || !b || a->kind != b->kind) return false;
		if (a->kind == EX_VAR) return a->name == b->name && a->type.equals(b->type);
		if (a->kind == EX_STRUCT_GET && a->args.size() == 1 && b->args.size() == 1) {
			return a->field_or_callee == b->field_or_callee && math_term_same(a->args[0], b->args[0]);
		}
		return false;
	}

	static ExprPtr rebuild_math_terms(const std::vector<std::pair<bool, ExprPtr>> &terms, const SourcePos &pos) {
		if (terms.empty()) {
			ExprPtr z = std::make_shared<Expr>();
			z->kind = EX_INT_LIT;
			z->int_str = "0";
			z->type = Type::make_math_int();
			z->pos = pos;
			return z;
		}
		ExprPtr acc;
		for (size_t i = 0; i < terms.size(); i++) {
			ExprPtr t = terms[i].second;
			if (unwrap_ref(t->type).kind != TY_MATH_INT) {
				ExprPtr m = std::make_shared<Expr>();
				m->kind = EX_MATH_INT;
				m->type = Type::make_math_int();
				m->args.push_back(t);
				m->pos = pos;
				t = m;
			}
			if (!acc) {
				if (terms[i].first) {
					ExprPtr n = std::make_shared<Expr>();
					n->kind = EX_UNARY;
					n->uop = UOP_NEG;
					n->type = Type::make_math_int();
					n->args.push_back(t);
					n->pos = pos;
					acc = n;
				} else {
					acc = t;
				}
			} else {
				ExprPtr b = std::make_shared<Expr>();
				b->kind = EX_BINARY;
				b->bop = terms[i].first ? BOP_INT_SUB : BOP_INT_ADD;
				b->type = Type::make_math_int();
				b->args.push_back(acc);
				b->args.push_back(t);
				b->pos = pos;
				acc = b;
			}
		}
		return acc;
	}

	z3::Ast encode_binary(const ExprPtr &e) {
		if (e->args.size() != 2) {
			fail("binary expression requires 2 arguments");
			return nullptr;
		}
		const Type &at = unwrap_ref(e->args[0]->type);
		const Type &bt = unwrap_ref(e->args[1]->type);
		const Type &rt = unwrap_ref(e->type);

		bool is_math_cmp =
			(e->bop == BOP_INT_LT || e->bop == BOP_INT_LE || e->bop == BOP_INT_GT || e->bop == BOP_INT_GE) ||
			((e->bop == BOP_EQ || e->bop == BOP_NE) && (at.kind == TY_MATH_INT || bt.kind == TY_MATH_INT));
		if (is_math_cmp) {
			ExprPtr lhs_e = e->args[0];
			ExprPtr rhs_e = e->args[1];
			std::vector<std::pair<bool, ExprPtr>> lt, rt_terms;
			collect_math_add_terms(lhs_e, false, &lt);
			collect_math_add_terms(rhs_e, false, &rt_terms);
			if (lt.size() > 1 || rt_terms.size() > 1) {
				bool cancelled = false;
				std::vector<bool> lused(lt.size(), false);
				std::vector<bool> rused(rt_terms.size(), false);
				for (size_t i = 0; i < lt.size(); i++) {
					for (size_t j = 0; j < rt_terms.size(); j++) {
						if (!rused[j] && lt[i].first == rt_terms[j].first && math_term_same(lt[i].second, rt_terms[j].second)) {
							lused[i] = true;
							rused[j] = true;
							cancelled = true;
							break;
						}
					}
				}
				if (cancelled) {
					std::vector<std::pair<bool, ExprPtr>> nl, nr;
					for (size_t i = 0; i < lt.size(); i++) if (!lused[i]) nl.push_back(lt[i]);
					for (size_t j = 0; j < rt_terms.size(); j++) if (!rused[j]) nr.push_back(rt_terms[j]);
					lhs_e = rebuild_math_terms(nl, e->pos);
					rhs_e = rebuild_math_terms(nr, e->pos);
				}
			}
			uint32_t bl = 0, br = 0;
			if (try_compute_math_int_bv_bits(lhs_e, &bl) &&
			    try_compute_math_int_bv_bits(rhs_e, &br)) {
				uint32_t w = bl > br ? bl : br;
				if (w <= 256) {
					z3::Ast la = encode_math_int_as_sbv(lhs_e, w);
					z3::Ast rb = encode_math_int_as_sbv(rhs_e, w);
					if (la && rb) {
						switch (e->bop) {
						case BOP_INT_LT: return api.mk_bvslt(ctx, la, rb);
						case BOP_INT_LE: return api.mk_bvsle(ctx, la, rb);
						case BOP_INT_GT: return api.mk_bvsgt(ctx, la, rb);
						case BOP_INT_GE: return api.mk_bvsge(ctx, la, rb);
						case BOP_EQ:     return api.mk_eq(ctx, la, rb);
						case BOP_NE:     return api.mk_not(ctx, api.mk_eq(ctx, la, rb));
						default: break;
						}
					}
				}
			}
		}

		z3::Ast a = encode_expr(e->args[0]);
		z3::Ast b = encode_expr(e->args[1]);
		if (!a || !b) return nullptr;

		switch (e->bop) {
		case BOP_AND: {
			z3::Ast args[2] = {a, b};
			return api.mk_and(ctx, 2, args);
		}
		case BOP_OR: {
			z3::Ast args[2] = {a, b};
			return api.mk_or(ctx, 2, args);
		}
		case BOP_IMPLIES:
			return api.mk_implies(ctx, a, b);
		case BOP_EQ:
		case BOP_NE: {
			if ((at.kind == TY_FLOAT || bt.kind == TY_FLOAT) && e->wrapping) {
				uint32_t fw = (at.kind == TY_FLOAT && at.bv_width > 0) ? at.bv_width : ((bt.kind == TY_FLOAT && bt.bv_width > 0) ? bt.bv_width : 64);
				z3::Sort fs = api.mk_bv_sort(ctx, fw);
				z3::Sort as = api.get_sort(ctx, a);
				z3::Sort bs = api.get_sort(ctx, b);
				if (as != fs) a = mk_float_uf_app("__vir_fcast_arg_" + std::to_string(fw), {as}, fs, {a});
				if (bs != fs) b = mk_float_uf_app("__vir_fcast_arg_" + std::to_string(fw), {bs}, fs, {b});
				std::string fname = (e->bop == BOP_EQ ? "__vir_feq_" : "__vir_fne_") + std::to_string(fw);
				return mk_float_uf_app(fname, {fs, fs}, api.mk_bool_sort(ctx), {a, b});
			}
			if (is_bv_like_kind(at.kind) && is_bv_like_kind(bt.kind)) {
				uint32_t aw = bv_sort_width(a);
				uint32_t bw = bv_sort_width(b);
				if (aw == 0 || bw == 0) return nullptr;
				if (aw != bw) {
					uint32_t mw = aw > bw ? aw : bw;
					a = coerce_bv_width(a, aw, mw, bv_like_signed(prog, at));
					b = coerce_bv_width(b, bw, mw, bv_like_signed(prog, bt));
					if (!a || !b) return nullptr;
				}
			} else if (at.kind == TY_MATH_INT && is_bv_like_kind(bt.kind)) {
				b = api.mk_bv2int(ctx, b, bv_like_signed(prog, bt));
			} else if (is_bv_like_kind(at.kind) && bt.kind == TY_MATH_INT) {
				a = api.mk_bv2int(ctx, a, bv_like_signed(prog, at));
			}
			z3::Ast eq = mk_tuple_eq(a, b);
			return e->bop == BOP_EQ ? eq : api.mk_not(ctx, eq);
		}
		case BOP_SHL:
		case BOP_LSHR:
		case BOP_ASHR: {
			z3::Ast res = encode_shift(e->bop, a, at, b, bt);
			if (!res) return nullptr;
			if (is_bv_like_kind(rt.kind)) {
				uint32_t rw = bv_sort_width(res);
				if (rw == 0) return nullptr;
				return coerce_bv_width(res, rw, bv_like_width(prog, rt), false);
			}
			return res;
		}
		case BOP_INT_ADD:
		case BOP_INT_SUB:
		case BOP_INT_MUL:
		case BOP_INT_DIV:
		case BOP_INT_MOD:
		case BOP_INT_LT:
		case BOP_INT_LE:
		case BOP_INT_GT:
		case BOP_INT_GE: {
			if (is_bv_like_kind(at.kind)) a = api.mk_bv2int(ctx, a, bv_like_signed(prog, at));
			if (is_bv_like_kind(bt.kind)) b = api.mk_bv2int(ctx, b, bv_like_signed(prog, bt));
			z3::Ast args[2] = {a, b};
			switch (e->bop) {
			case BOP_INT_ADD: return api.mk_add(ctx, 2, args);
			case BOP_INT_SUB: return api.mk_sub(ctx, 2, args);
			case BOP_INT_MUL: return api.mk_mul(ctx, 2, args);
			case BOP_INT_DIV: return api.mk_div(ctx, a, b);
			case BOP_INT_MOD: return api.mk_mod(ctx, a, b);
			case BOP_INT_LT:  return api.mk_lt(ctx, a, b);
			case BOP_INT_LE:  return api.mk_le(ctx, a, b);
			case BOP_INT_GT:  return api.mk_gt(ctx, a, b);
			case BOP_INT_GE:  return api.mk_ge(ctx, a, b);
			default: break;
			}
			break;
		}
		case BOP_ADD:
		case BOP_SUB:
		case BOP_MUL:
		case BOP_UDIV:
		case BOP_SDIV:
		case BOP_UREM:
		case BOP_SREM:
		case BOP_BIT_AND:
		case BOP_BIT_OR:
		case BOP_BIT_XOR:
		case BOP_BIT_AND_NOT:
		case BOP_ULT:
		case BOP_ULE:
		case BOP_UGT:
		case BOP_UGE:
		case BOP_SLT:
		case BOP_SLE:
		case BOP_SGT:
		case BOP_SGE: {
			if (at.kind == TY_FIXED_ARRAY && bt.kind == TY_FIXED_ARRAY && at.array_len == bt.array_len &&
			    at.array_len <= 16 && at.elem && is_bv_like_kind(at.elem->kind) &&
			    (e->bop == BOP_BIT_AND || e->bop == BOP_BIT_OR || e->bop == BOP_BIT_XOR || e->bop == BOP_BIT_AND_NOT)) {
				z3::Ast def_e = mk_default_val(*at.elem);
				z3::Ast arr = api.mk_const_array(ctx, api.mk_bv_sort(ctx, 64), def_e);
				for (uint64_t idx = 0; idx < at.array_len; idx++) {
					z3::Ast k = mk_bv_u64(idx, 64);
					z3::Ast ea = api.mk_select(ctx, a, k);
					z3::Ast eb = api.mk_select(ctx, b, k);
					z3::Ast er = nullptr;
					switch (e->bop) {
					case BOP_BIT_AND:     er = api.mk_bvand(ctx, ea, eb); break;
					case BOP_BIT_OR:      er = api.mk_bvor(ctx, ea, eb); break;
					case BOP_BIT_XOR:     er = api.mk_bvxor(ctx, ea, eb); break;
					case BOP_BIT_AND_NOT: er = api.mk_bvand(ctx, ea, api.mk_bvnot(ctx, eb)); break;
					default: break;
					}
					arr = api.mk_store(ctx, arr, k, er);
				}
				return arr;
			}
			if (at.kind == TY_FLOAT || bt.kind == TY_FLOAT) {
				uint32_t fw = (at.kind == TY_FLOAT && at.bv_width > 0) ? at.bv_width : ((bt.kind == TY_FLOAT && bt.bv_width > 0) ? bt.bv_width : 64);
				z3::Sort fs = api.mk_bv_sort(ctx, fw);
				z3::Sort as = api.get_sort(ctx, a);
				z3::Sort bs = api.get_sort(ctx, b);
				if (as != fs) a = mk_float_uf_app("__vir_fcast_arg_" + std::to_string(fw), {as}, fs, {a});
				if (bs != fs) b = mk_float_uf_app("__vir_fcast_arg_" + std::to_string(fw), {bs}, fs, {b});
				bool is_cmp = (e->bop == BOP_ULT || e->bop == BOP_ULE || e->bop == BOP_UGT || e->bop == BOP_UGE ||
				               e->bop == BOP_SLT || e->bop == BOP_SLE || e->bop == BOP_SGT || e->bop == BOP_SGE);
				z3::Sort rs = is_cmp ? api.mk_bool_sort(ctx) : fs;
				std::string fname = "__vir_fbop_" + std::to_string((int)e->bop) + "_" + std::to_string(fw);
				return mk_float_uf_app(fname, {fs, fs}, rs, {a, b});
			}
			if (at.kind == TY_MATH_INT && bt.kind == TY_MATH_INT) {
				z3::Ast args[2] = {a, b};
				switch (e->bop) {
				case BOP_ADD: return api.mk_add(ctx, 2, args);
				case BOP_SUB: return api.mk_sub(ctx, 2, args);
				case BOP_MUL: return api.mk_mul(ctx, 2, args);
				case BOP_UDIV:
				case BOP_SDIV: return api.mk_div(ctx, a, b);
				case BOP_UREM:
				case BOP_SREM: return api.mk_mod(ctx, a, b);
				case BOP_ULT:
				case BOP_SLT: return api.mk_lt(ctx, a, b);
				case BOP_ULE:
				case BOP_SLE: return api.mk_le(ctx, a, b);
				case BOP_UGT:
				case BOP_SGT: return api.mk_gt(ctx, a, b);
				case BOP_UGE:
				case BOP_SGE: return api.mk_ge(ctx, a, b);
				default:
					fail("bitwise op on math int not supported");
					return nullptr;
				}
			}
			uint32_t aw = bv_sort_width(a);
			uint32_t bw = bv_sort_width(b);
			if (aw == 0 || bw == 0) return nullptr;
			uint32_t mw = aw > bw ? aw : bw;
			bool signed_ext = (e->bop == BOP_SDIV || e->bop == BOP_SREM ||
			                   e->bop == BOP_SLT || e->bop == BOP_SLE ||
			                   e->bop == BOP_SGT || e->bop == BOP_SGE);
			a = coerce_bv_width(a, aw, mw, bv_like_signed(prog, at));
			b = coerce_bv_width(b, bw, mw, bv_like_signed(prog, bt));
			if (!a || !b) return nullptr;
			z3::Ast res = nullptr;
			uint32_t pow2_k = 0;
			bool rhs_is_pow2 = false;
			if (e->args[1]->kind == EX_BV_LIT && e->args[1]->bv_val.hi == 0 && bw <= 64) {
				uint64_t rv = e->args[1]->bv_val.lo & bv_mask64(bw);
				bool rhs_neg = bv_like_signed(prog, bt) && bw > 0 && ((rv >> (bw - 1)) & 1ULL) != 0;
				if (!rhs_neg && rv != 0 && (rv & (rv - 1)) == 0) {
					rhs_is_pow2 = true;
					uint64_t tmp = rv;
					while ((tmp & 1ULL) == 0) {
						tmp >>= 1;
						pow2_k++;
					}
				}
			}
			switch (e->bop) {
			case BOP_ADD:         res = api.mk_bvadd(ctx, a, b); break;
			case BOP_SUB:         res = api.mk_bvsub(ctx, a, b); break;
			case BOP_MUL:         res = api.mk_bvmul(ctx, a, b); break;
			case BOP_UDIV:
				if (rhs_is_pow2 && pow2_k < mw) {
					res = pow2_k == 0 ? a : api.mk_bvlshr(ctx, a, mk_bv_u64(pow2_k, mw));
				} else {
					res = api.mk_bvudiv(ctx, a, b);
				}
				break;
			case BOP_SDIV:
				if (rhs_is_pow2 && pow2_k + 1 < mw) {
					if (pow2_k == 0) {
						res = a;
					} else {
						z3::Ast sh = mk_bv_u64(pow2_k, mw);
						z3::Ast zero = mk_bv_u64(0, mw);
						z3::Ast pos_q = api.mk_bvlshr(ctx, a, sh);
						z3::Ast neg_q = api.mk_bvneg(ctx, api.mk_bvlshr(ctx, api.mk_bvneg(ctx, a), sh));
						res = api.mk_ite(ctx, api.mk_bvslt(ctx, a, zero), neg_q, pos_q);
					}
				} else {
					res = api.mk_bvsdiv(ctx, a, b);
				}
				break;
			case BOP_UREM:
				if (rhs_is_pow2 && pow2_k < 64 && pow2_k < mw) {
					res = pow2_k == 0 ? mk_bv_u64(0, mw) : api.mk_bvand(ctx, a, mk_bv_u64((uint64_t(1) << pow2_k) - 1, mw));
				} else {
					res = api.mk_bvurem(ctx, a, b);
				}
				break;
			case BOP_SREM:        res = api.mk_bvsrem(ctx, a, b); break;
			case BOP_BIT_AND:     res = api.mk_bvand(ctx, a, b); break;
			case BOP_BIT_OR:      res = api.mk_bvor(ctx, a, b); break;
			case BOP_BIT_XOR:     res = api.mk_bvxor(ctx, a, b); break;
			case BOP_BIT_AND_NOT: res = api.mk_bvand(ctx, a, api.mk_bvnot(ctx, b)); break;
			case BOP_ULT:         return api.mk_bvult(ctx, a, b);
			case BOP_ULE:         return api.mk_bvule(ctx, a, b);
			case BOP_UGT:         return api.mk_bvugt(ctx, a, b);
			case BOP_UGE:         return api.mk_bvuge(ctx, a, b);
			case BOP_SLT:         return api.mk_bvslt(ctx, a, b);
			case BOP_SLE:         return api.mk_bvsle(ctx, a, b);
			case BOP_SGT:         return api.mk_bvsgt(ctx, a, b);
			case BOP_SGE:         return api.mk_bvsge(ctx, a, b);
			default: break;
			}
			if (res && is_bv_like_kind(rt.kind)) {
				uint32_t target_w = bv_like_width(prog, rt);
				if (target_w > 0 && target_w != mw) {
					return coerce_bv_width(res, mw, target_w, signed_ext);
				}
			}
			return res;
		}
		}
		fail("unhandled binary operator in SMT encoding");
		return nullptr;
	}

	z3::Ast encode_no_overflow(const ExprPtr &e) {
		if (e->args.empty()) {
			fail("EX_NO_OVERFLOW requires at least 1 argument");
			return nullptr;
		}
		z3::Ast a = encode_expr(e->args[0]);
		if (!a) return nullptr;
		const Type &at = unwrap_ref(e->args[0]->type);
		if (at.kind == TY_MATH_INT) {
			return api.mk_true(ctx);
		}
		if (!is_bv_like_kind(at.kind)) {
			fail("EX_NO_OVERFLOW requires bitvector operand: " + expr_to_string(e));
			return nullptr;
		}
		uint32_t aw = bv_sort_width(a);
		if (aw == 0) {
			error_msg += " in EX_NO_OVERFLOW lhs: " + expr_to_string(e);
			return nullptr;
		}

		if (e->ovf_op == OVF_NEG) {
			if (e->is_signed_op) {
				return api.mk_bvneg_no_overflow(ctx, a);
			}
			return api.mk_eq(ctx, a, mk_bv_u64(0, aw));
		}

		if (e->args.size() < 2) {
			fail("binary EX_NO_OVERFLOW requires 2 arguments");
			return nullptr;
		}
		z3::Ast b = encode_expr(e->args[1]);
		if (!b) return nullptr;
		uint32_t bw = bv_sort_width(b);
		if (bw == 0) {
			error_msg += " in EX_NO_OVERFLOW rhs: " + expr_to_string(e);
			return nullptr;
		}
		uint32_t mw = aw > bw ? aw : bw;
		a = coerce_bv_width(a, aw, mw, e->is_signed_op);
		b = coerce_bv_width(b, bw, mw, e->is_signed_op);
		if (!a || !b) return nullptr;

		switch (e->ovf_op) {
		case OVF_ADD:
			if (e->is_signed_op) {
				z3::Ast p[2] = {api.mk_bvadd_no_overflow(ctx, a, b, true), api.mk_bvadd_no_underflow(ctx, a, b)};
				return api.mk_and(ctx, 2, p);
			}
			return api.mk_bvadd_no_overflow(ctx, a, b, false);
		case OVF_SUB:
			if (e->is_signed_op) {
				z3::Ast p[2] = {api.mk_bvsub_no_overflow(ctx, a, b), api.mk_bvsub_no_underflow(ctx, a, b, true)};
				return api.mk_and(ctx, 2, p);
			}
			return api.mk_bvsub_no_underflow(ctx, a, b, false);
		case OVF_MUL:
			if (e->is_signed_op) {
				z3::Ast p[2] = {api.mk_bvmul_no_overflow(ctx, a, b, true), api.mk_bvmul_no_underflow(ctx, a, b)};
				return api.mk_and(ctx, 2, p);
			}
			return api.mk_bvmul_no_overflow(ctx, a, b, false);
		case OVF_SDIV:
			return api.mk_bvsdiv_no_overflow(ctx, a, b);
		case OVF_NEG:
			break;
		}
		fail("unhandled overflow op in SMT encoding");
		return nullptr;
	}

	z3::Ast encode_spec_call(const ExprPtr &e) {
		const std::string &callee = e->field_or_callee;
		const Func *fn = prog.find_func(callee);

		bool active = false;
		for (size_t i = 0; i < inline_stack.size(); i++) {
			if (inline_stack[i] == callee) {
				active = true;
				break;
			}
		}

		std::vector<z3::Ast> arg_asts;
		std::vector<z3::Sort> arg_sorts;
		for (size_t i = 0; i < e->args.size(); i++) {
			z3::Ast av = encode_expr(e->args[i]);
			if (!av) return nullptr;
			arg_asts.push_back(av);
			arg_sorts.push_back(api.get_sort(ctx, av));
		}

		if (fn && fn->spec_body && !active && inline_stack.size() < 16 && arg_asts.size() == fn->params.size()) {
			std::unordered_map<std::string, z3::Ast> frame;
			for (size_t i = 0; i < fn->params.size(); i++) {
				z3::Ast av = arg_asts[i];
				z3::Sort ps = encode_sort(fn->params[i].type);
				if (!ps) return nullptr;
				if (api.get_sort(ctx, av) != ps) {
					av = encode_cast(av, e->args[i]->type, fn->params[i].type);
					if (!av) return nullptr;
				}
				frame[fn->params[i].name] = av;
			}
			inline_stack.push_back(callee);
			scopes.push_back(std::move(frame));
			z3::Ast body_ast = encode_expr(fn->spec_body);
			scopes.pop_back();
			inline_stack.pop_back();
			if (!body_ast) return nullptr;
			z3::Sort ret_s = encode_sort(e->type);
			if (!ret_s) return nullptr;
			if (api.get_sort(ctx, body_ast) != ret_s && fn->spec_body->type.kind != TY_UNIT) {
				body_ast = encode_cast(body_ast, fn->spec_body->type, e->type);
			}
			return body_ast;
		}

		std::string uf_key = callee + "(";
		for (size_t i = 0; i < e->args.size(); i++) {
			if (i > 0) uf_key += ",";
			uf_key += make_type_key(e->args[i]->type);
		}
		uf_key += ")";
		z3::FuncDecl decl = nullptr;
		std::unordered_map<std::string, z3::FuncDecl>::iterator it = uf_cache.find(uf_key);
		if (it != uf_cache.end()) {
			decl = it->second;
		} else {
			z3::Sort ret_s = encode_sort(e->type);
			if (!ret_s) return nullptr;
			decl = api.mk_func_decl(
				ctx,
				mk_sym(callee),
				(unsigned)arg_sorts.size(),
				arg_sorts.empty() ? nullptr : arg_sorts.data(),
				ret_s
			);
			if (!decl || check_z3_err()) return nullptr;
			uf_cache[uf_key] = decl;
		}

		if (fn && fn->spec_body && quant_depth == 0 && uf_axioms_emitted.count(uf_key) == 0 &&
		    !fn->params.empty() && fn->params.size() == arg_sorts.size()) {
			uf_axioms_emitted.insert(uf_key);
			std::vector<z3::App> bound_apps;
			std::vector<z3::Ast> bound_asts;
			std::unordered_map<std::string, z3::Ast> frame;
			bool ok = true;
			for (size_t i = 0; i < fn->params.size(); i++) {
				z3::Sort ps = encode_sort(fn->params[i].type);
				if (!ps || ps != arg_sorts[i]) {
					ok = false;
					break;
				}
				z3::Ast bv = api.mk_fresh_const(ctx, fn->params[i].name.c_str(), ps);
				bound_asts.push_back(bv);
				bound_apps.push_back(api.to_app(ctx, bv));
				frame[fn->params[i].name] = bv;
			}
			if (ok) {
				inline_stack.push_back(callee);
				scopes.push_back(std::move(frame));
				quant_depth++;
				z3::Ast body_ast = encode_expr(fn->spec_body);
				quant_depth--;
				scopes.pop_back();
				inline_stack.pop_back();
				if (body_ast && !has_error && !g_smt_err_slot.has_error) {
					z3::Ast lhs = api.mk_app(ctx, decl, (unsigned)bound_asts.size(), bound_asts.data());
					z3::Ast eq = api.mk_eq(ctx, lhs, body_ast);
					z3::Ast q = api.mk_forall_const(ctx, 0, (unsigned)bound_apps.size(), bound_apps.data(), 0, nullptr, eq);
					add_assert(q);
				} else if (!g_smt_err_slot.has_error) {
					has_error = false;
					error_msg.clear();
				}
			}
		}

		return api.mk_app(ctx, decl, (unsigned)arg_asts.size(), arg_asts.empty() ? nullptr : arg_asts.data());
	}

	z3::Ast encode_quantifier(const ExprPtr &e, bool is_forall) {
		if (e->is_range_quant) {
			if (e->args.size() < 3) {
				fail("range quantifier requires lo, hi, and body");
				return nullptr;
			}
			const ExprPtr &lo_e = e->args[0];
			const ExprPtr &hi_e = e->args[1];
			const ExprPtr &body_e = e->args[2];

			int64_t lo_val = 0;
			int64_t hi_val = 0;
			if (extract_const_int64(lo_e, &lo_val) && extract_const_int64(hi_e, &hi_val)) {
				bool hi_ok = e->range_inclusive ? (hi_val < INT64_MAX) : true;
				if (hi_ok) {
					int64_t end_excl = e->range_inclusive ? (hi_val + 1) : hi_val;
					if (end_excl <= lo_val) {
						return is_forall ? api.mk_true(ctx) : api.mk_false(ctx);
					}
					uint64_t span = (uint64_t)end_excl - (uint64_t)lo_val;
					if (span <= 64) {
						std::vector<z3::Ast> parts;
						for (uint64_t step = 0; step < span; step++) {
							int64_t cur = lo_val + (int64_t)step;
							z3::Ast cur_ast = nullptr;
							if (e->binder_type.kind == TY_MATH_INT) {
								cur_ast = api.mk_int64(ctx, cur, api.mk_int_sort(ctx));
							} else if (is_bv_like_kind(e->binder_type.kind)) {
								cur_ast = mk_bv_u64((uint64_t)cur, bv_like_width(prog, e->binder_type));
							} else {
								cur_ast = api.mk_int64(ctx, cur, api.mk_int_sort(ctx));
							}
							std::unordered_map<std::string, z3::Ast> frame;
							frame[e->binder] = cur_ast;
							scopes.push_back(std::move(frame));
							z3::Ast b = encode_expr(body_e);
							scopes.pop_back();
							if (!b) return nullptr;
							parts.push_back(b);
						}
						return is_forall ? mk_and_vec(parts) : mk_or_vec(parts);
					}
				}
			}

			z3::Ast lo_ast = encode_expr(lo_e);
			z3::Ast hi_ast = encode_expr(hi_e);
			if (!lo_ast || !hi_ast) return nullptr;

			Type bt = e->binder_type.kind == TY_UNIT ? lo_e->type : e->binder_type;
			z3::Sort bs = encode_sort(bt);
			if (!bs) return nullptr;
			z3::Ast bvar = api.mk_fresh_const(ctx, e->binder.c_str(), bs);
			z3::App bapp = api.to_app(ctx, bvar);

			z3::Ast ge_lo = nullptr;
			z3::Ast cmp_hi = nullptr;
			if (bt.kind == TY_MATH_INT) {
				if (is_bv_like_kind(lo_e->type.kind)) lo_ast = api.mk_bv2int(ctx, lo_ast, bv_like_signed(prog, lo_e->type));
				if (is_bv_like_kind(hi_e->type.kind)) hi_ast = api.mk_bv2int(ctx, hi_ast, bv_like_signed(prog, hi_e->type));
				ge_lo = api.mk_ge(ctx, bvar, lo_ast);
				cmp_hi = e->range_inclusive ? api.mk_le(ctx, bvar, hi_ast) : api.mk_lt(ctx, bvar, hi_ast);
			} else {
				uint32_t bw = api.get_bv_sort_size(ctx, bs);
				lo_ast = coerce_bv_width(lo_ast, api.get_bv_sort_size(ctx, api.get_sort(ctx, lo_ast)), bw, bv_like_signed(prog, lo_e->type));
				hi_ast = coerce_bv_width(hi_ast, api.get_bv_sort_size(ctx, api.get_sort(ctx, hi_ast)), bw, bv_like_signed(prog, hi_e->type));
				bool is_s = bv_like_signed(prog, bt);
				ge_lo = is_s ? api.mk_bvsge(ctx, bvar, lo_ast) : api.mk_bvuge(ctx, bvar, lo_ast);
				cmp_hi = e->range_inclusive
					? (is_s ? api.mk_bvsle(ctx, bvar, hi_ast) : api.mk_bvule(ctx, bvar, hi_ast))
					: (is_s ? api.mk_bvslt(ctx, bvar, hi_ast) : api.mk_bvult(ctx, bvar, hi_ast));
			}
			z3::Ast range_p[2] = {ge_lo, cmp_hi};
			z3::Ast in_range = api.mk_and(ctx, 2, range_p);

			std::unordered_map<std::string, z3::Ast> frame;
			frame[e->binder] = bvar;
			scopes.push_back(std::move(frame));
			quant_depth++;
			z3::Ast body_ast = encode_expr(body_e);
			quant_depth--;
			scopes.pop_back();
			if (!body_ast) return nullptr;

			if (is_forall) {
				z3::Ast full = api.mk_implies(ctx, in_range, body_ast);
				return api.mk_forall_const(ctx, 0, 1, &bapp, 0, nullptr, full);
			}
			z3::Ast both[2] = {in_range, body_ast};
			return api.mk_exists_const(ctx, 0, 1, &bapp, 0, nullptr, api.mk_and(ctx, 2, both));
		}

		if (e->args.empty()) {
			fail("quantifier requires body expression");
			return nullptr;
		}
		z3::Sort bs = encode_sort(e->binder_type);
		if (!bs) return nullptr;
		z3::Ast bvar = api.mk_fresh_const(ctx, e->binder.c_str(), bs);
		z3::App bapp = api.to_app(ctx, bvar);

		std::unordered_map<std::string, z3::Ast> frame;
		frame[e->binder] = bvar;
		scopes.push_back(std::move(frame));
		quant_depth++;
		z3::Ast body_ast = encode_expr(e->args[0]);
		quant_depth--;
		scopes.pop_back();
		if (!body_ast) return nullptr;

		if (is_forall) {
			return api.mk_forall_const(ctx, 0, 1, &bapp, 0, nullptr, body_ast);
		}
		return api.mk_exists_const(ctx, 0, 1, &bapp, 0, nullptr, body_ast);
	}

	z3::Ast encode_expr(const ExprPtr &e) {
		if (has_error) return nullptr;
		if (!e) {
			fail("null expression in SMT encoding");
			return nullptr;
		}

		switch (e->kind) {
		case EX_BOOL_LIT:
			return api.mk_bool_val(ctx, e->bool_val);
		case EX_BV_LIT:
			if (unwrap_ref(e->type).kind == TY_UNIT) {
				return mk_bv_u64(0, 1);
			}
			return mk_bv_u128(e->bv_val, e->type.bv_width);
		case EX_INT_LIT:
			return api.mk_numeral(ctx, e->int_str.empty() ? "0" : e->int_str.c_str(), api.mk_int_sort(ctx));
		case EX_VAR:
			return lookup_var(e->name, e->type);
		case EX_OLD: {
			if (e->args.size() != 1) {
				fail("EX_OLD requires 1 argument");
				return nullptr;
			}
			bool prev_old = in_old;
			in_old = true;
			z3::Ast inner = encode_expr(e->args[0]);
			in_old = prev_old;
			return inner;
		}
		case EX_UNARY:
			return encode_unary(e);
		case EX_BINARY:
			return encode_binary(e);
		case EX_ITE: {
			if (e->args.size() != 3) {
				fail("EX_ITE requires 3 arguments");
				return nullptr;
			}
			z3::Ast c = encode_expr(e->args[0]);
			if (!c) return nullptr;
			if (api.simplify) {
				c = api.simplify(ctx, c);
				if (check_z3_err()) return nullptr;
			}
			int cb = api.get_bool_value(ctx, c);
			if (cb == z3::L_TRUE) {
				return encode_expr(e->args[1]);
			}
			if (cb == z3::L_FALSE) {
				return encode_expr(e->args[2]);
			}
			z3::Ast tv = encode_expr(e->args[1]);
			z3::Ast fv = encode_expr(e->args[2]);
			if (!tv || !fv) return nullptr;
			if (api.get_sort(ctx, tv) != api.get_sort(ctx, fv)) {
				const Type &tt = unwrap_ref(e->args[1]->type);
				const Type &ft = unwrap_ref(e->args[2]->type);
				if (is_bv_like_kind(tt.kind) && is_bv_like_kind(ft.kind)) {
					uint32_t tw = api.get_bv_sort_size(ctx, api.get_sort(ctx, tv));
					uint32_t fw = api.get_bv_sort_size(ctx, api.get_sort(ctx, fv));
					uint32_t mw = tw > fw ? tw : fw;
					tv = coerce_bv_width(tv, tw, mw, bv_like_signed(prog, tt));
					fv = coerce_bv_width(fv, fw, mw, bv_like_signed(prog, ft));
				}
			}
			return mk_tuple_ite(c, tv, fv, e->type);
		}
		case EX_CAST: {
			if (e->args.size() != 1) {
				fail("EX_CAST requires 1 argument");
				return nullptr;
			}
			z3::Ast a = encode_expr(e->args[0]);
			return encode_cast(a, e->args[0]->type, e->type, e->wrapping);
		}
		case EX_MATH_INT: {
			if (e->args.size() != 1) {
				fail("EX_MATH_INT requires 1 argument");
				return nullptr;
			}
			z3::Ast a = encode_expr(e->args[0]);
			return encode_cast(a, e->args[0]->type, Type::make_math_int());
		}
		case EX_NO_OVERFLOW:
			return encode_no_overflow(e);
		case EX_STRUCT_MK: {
			TupleInfo info;
			if (!get_or_build_tuple(e->type, &info)) return nullptr;
			if (info.is_empty_unit) return mk_bv_u64(0, 1);
			const Type &ut = unwrap_ref(e->type);
			const StructDef *sdef = prog.find_struct(ut.name);
			std::vector<z3::Ast> vals;
			vals.reserve(info.field_names.size());
			for (size_t i = 0; i < info.field_names.size(); i++) {
				z3::Ast fv = nullptr;
				if (!e->field_names.empty()) {
					for (size_t j = 0; j < e->field_names.size() && j < e->args.size(); j++) {
						if (e->field_names[j] == info.field_names[i]) {
							fv = encode_expr(e->args[j]);
							break;
						}
					}
				} else if (sdef) {
					for (size_t j = 0; j < sdef->fields.size() && j < e->args.size(); j++) {
						if (sdef->fields[j].name == info.field_names[i]) {
							fv = encode_expr(e->args[j]);
							break;
						}
					}
				} else if (i < e->args.size()) {
					fv = encode_expr(e->args[i]);
				}
				if (!fv && !has_error) {
					fv = mk_default_val(info.field_types[i]);
				}
				if (!fv) return nullptr;
				vals.push_back(fv);
			}
			return mk_tuple_val(info, vals);
		}
		case EX_STRUCT_GET: {
			if (e->args.size() != 1) {
				fail("EX_STRUCT_GET requires 1 argument");
				return nullptr;
			}
			TupleInfo info;
			if (!get_or_build_tuple(e->args[0]->type, &info)) return nullptr;
			z3::Ast base = encode_expr(e->args[0]);
			if (!base) return nullptr;
			for (size_t i = 0; i < info.field_names.size(); i++) {
				if (info.field_names[i] == e->field_or_callee) {
					return get_tuple_field(base, info, i);
				}
			}
			fail("unknown struct field '" + e->field_or_callee + "' in " + type_to_string(e->args[0]->type));
			return nullptr;
		}
		case EX_STRUCT_SET: {
			if (e->args.size() != 2) {
				fail("EX_STRUCT_SET requires 2 arguments");
				return nullptr;
			}
			TupleInfo info;
			if (!get_or_build_tuple(e->args[0]->type, &info)) return nullptr;
			z3::Ast base = encode_expr(e->args[0]);
			if (!base) return nullptr;
			if (info.is_empty_unit) {
				return base;
			}
			int hit = -1;
			for (size_t i = 0; i < info.field_names.size(); i++) {
				if (info.field_names[i] == e->field_or_callee) {
					hit = (int)i;
					break;
				}
			}
			if (hit < 0) {
				const Type &ut = unwrap_ref(e->args[0]->type);
				if (use_field_pruning && whole_structs.count(ut.name) == 0) {
					return base;
				}
				fail("unknown struct field '" + e->field_or_callee + "' in " + type_to_string(e->args[0]->type));
				return nullptr;
			}
			z3::Ast nv = encode_expr(e->args[1]);
			if (!nv) return nullptr;
			std::vector<z3::Ast> fields;
			fields.reserve(info.field_names.size());
			for (size_t i = 0; i < info.field_names.size(); i++) {
				if ((int)i == hit) {
					fields.push_back(nv);
				} else {
					fields.push_back(get_tuple_field(base, info, i));
				}
			}
			return mk_tuple_val(info, fields);
		}
		case EX_SLICE_LEN: {
			if (e->args.size() != 1) {
				fail("EX_SLICE_LEN requires 1 argument");
				return nullptr;
			}
			const Type &st = unwrap_ref(e->args[0]->type);
			if (st.kind == TY_FIXED_ARRAY) {
				z3::Ast len64 = mk_bv_u64(st.array_len, 64);
				return encode_cast(len64, Type::make_bv(64, true), e->type);
			}
			TupleInfo info;
			if (!get_or_build_tuple(st, &info)) return nullptr;
			z3::Ast s = encode_expr(e->args[0]);
			if (!s) return nullptr;
			z3::Ast len_ast = get_tuple_field(s, info, 0);
			return encode_cast(len_ast, Type::make_bv(64, true), e->type);
		}
		case EX_SLICE_CAP: {
			if (e->args.size() != 1) {
				fail("EX_SLICE_CAP requires 1 argument");
				return nullptr;
			}
			const Type &st = unwrap_ref(e->args[0]->type);
			if (st.kind == TY_FIXED_ARRAY) {
				z3::Ast len64 = mk_bv_u64(st.array_len, 64);
				return encode_cast(len64, Type::make_bv(64, true), e->type);
			}
			TupleInfo info;
			if (!get_or_build_tuple(st, &info)) return nullptr;
			z3::Ast s = encode_expr(e->args[0]);
			if (!s) return nullptr;
			size_t cap_idx = (st.kind == TY_DYN_ARRAY) ? 1 : 0;
			z3::Ast cap_ast = get_tuple_field(s, info, cap_idx);
			return encode_cast(cap_ast, Type::make_bv(64, true), e->type);
		}
		case EX_SLICE_GET: {
			if (e->args.size() != 2) {
				fail("EX_SLICE_GET requires 2 arguments");
				return nullptr;
			}
			if (quant_depth > 0 && e->args[1] && e->args[1]->kind == EX_BINARY &&
			    (e->args[1]->bop == BOP_ADD || e->args[1]->bop == BOP_SUB ||
			     e->args[1]->bop == BOP_INT_ADD || e->args[1]->bop == BOP_INT_SUB)) {
				has_shifted_quant = true;
			}
			const Type &st = unwrap_ref(e->args[0]->type);
			z3::Ast s = encode_expr(e->args[0]);
			z3::Ast idx = encode_expr(e->args[1]);
			if (!s || !idx) return nullptr;
			z3::Ast idx64 = ast_to_bv64(idx, e->args[1]->type);
			if (!idx64) return nullptr;
			if (st.kind == TY_FIXED_ARRAY) {
				z3::Ast sel = api.mk_select(ctx, s, idx64);
				if (quant_depth == 0 && sel) assert_type_wellformedness(sel, e->type, 0);
				return sel;
			}
			TupleInfo info;
			if (!get_or_build_tuple(st, &info)) return nullptr;
			size_t data_idx = (st.kind == TY_DYN_ARRAY) ? 2 : 1;
			z3::Ast arr = get_tuple_field(s, info, data_idx);
			z3::Ast sel = api.mk_select(ctx, arr, idx64);
			if (quant_depth == 0 && sel) assert_type_wellformedness(sel, e->type, 0);
			return sel;
		}
		case EX_SLICE_SET: {
			if (e->args.size() != 3) {
				fail("EX_SLICE_SET requires 3 arguments");
				return nullptr;
			}
			const Type &st = unwrap_ref(e->args[0]->type);
			z3::Ast s = encode_expr(e->args[0]);
			z3::Ast idx = encode_expr(e->args[1]);
			z3::Ast val = encode_expr(e->args[2]);
			if (!s || !idx || !val) return nullptr;
			z3::Ast idx64 = ast_to_bv64(idx, e->args[1]->type);
			if (!idx64) return nullptr;
			if (st.kind == TY_FIXED_ARRAY) {
				return api.mk_store(ctx, s, idx64, val);
			}
			TupleInfo info;
			if (!get_or_build_tuple(st, &info)) return nullptr;
			size_t data_idx = (st.kind == TY_DYN_ARRAY) ? 2 : 1;
			z3::Ast arr = get_tuple_field(s, info, data_idx);
			z3::Ast new_arr = api.mk_store(ctx, arr, idx64, val);
			std::vector<z3::Ast> fields;
			fields.push_back(get_tuple_field(s, info, 0));
			if (st.kind == TY_DYN_ARRAY) {
				fields.push_back(get_tuple_field(s, info, 1));
			}
			fields.push_back(new_arr);
			return mk_tuple_val(info, fields);
		}
		case EX_SLICE_SUB: {
			if (e->args.size() != 3) {
				fail("EX_SLICE_SUB requires 3 arguments");
				return nullptr;
			}
			const Type &st = unwrap_ref(e->args[0]->type);
			z3::Ast s = encode_expr(e->args[0]);
			z3::Ast lo = encode_expr(e->args[1]);
			z3::Ast hi = encode_expr(e->args[2]);
			if (!s || !lo || !hi) return nullptr;
			z3::Ast lo64 = ast_to_bv64(lo, e->args[1]->type);
			z3::Ast hi64 = ast_to_bv64(hi, e->args[2]->type);
			if (!lo64 || !hi64) return nullptr;

			z3::Ast src_data = s;
			if (st.kind != TY_FIXED_ARRAY) {
				TupleInfo src_info;
				if (!get_or_build_tuple(st, &src_info)) return nullptr;
				size_t data_idx = (st.kind == TY_DYN_ARRAY) ? 2 : 1;
				src_data = get_tuple_field(s, src_info, data_idx);
			}
			TupleInfo dst_info;
			if (!get_or_build_tuple(e->type, &dst_info)) return nullptr;
			z3::Ast new_len = api.mk_bvsub(ctx, hi64, lo64);
			z3::Ast new_data = src_data;

			int64_t lo_s = 0;
			int64_t hi_s = 0;
			if (!is_zero_const_expr(e->args[1])) {
				if (extract_const_int64(e->args[1], &lo_s) && extract_const_int64(e->args[2], &hi_s) &&
				    lo_s >= 0 && hi_s >= lo_s && (uint64_t)(hi_s - lo_s) <= 64) {
					const Type &dst_t = unwrap_ref(e->type);
					z3::Ast def_e = mk_default_val(*dst_t.elem);
					if (!def_e) return nullptr;
					new_data = api.mk_const_array(ctx, api.mk_bv_sort(ctx, 64), def_e);
					uint64_t n = (uint64_t)(hi_s - lo_s);
					for (uint64_t i = 0; i < n; i++) {
						z3::Ast elem = api.mk_select(ctx, src_data, mk_bv_u64((uint64_t)lo_s + i, 64));
						new_data = api.mk_store(ctx, new_data, mk_bv_u64(i, 64), elem);
					}
				} else {
					const Type &dst_t = unwrap_ref(e->type);
					z3::Sort arr_s = api.get_sort(ctx, src_data);
					new_data = api.mk_fresh_const(ctx, "subslice", arr_s);
					bool need_elem_axiom = !use_field_pruning || !dst_t.elem || (slice_elems_read.count(make_type_key(*dst_t.elem)) > 0);
					if (need_elem_axiom) {
						if (quant_depth > 0) {
							fail("non-constant slice sub-range inside quantifier not supported in SMT encoding");
							return nullptr;
						}
						z3::Ast qidx = api.mk_fresh_const(ctx, "si", api.mk_bv_sort(ctx, 64));
						z3::App qapp = api.to_app(ctx, qidx);
						z3::Ast zero = mk_bv_u64(0, 64);
						z3::Ast bounds[2] = {api.mk_bvsge(ctx, qidx, zero), api.mk_bvslt(ctx, qidx, new_len)};
						z3::Ast body = api.mk_implies(
							ctx,
							api.mk_and(ctx, 2, bounds),
							api.mk_eq(
								ctx,
								api.mk_select(ctx, new_data, qidx),
								api.mk_select(ctx, src_data, api.mk_bvadd(ctx, lo64, qidx))
							)
						);
						add_assert(api.mk_forall_const(ctx, 0, 1, &qapp, 0, nullptr, body));
					}
				}
			}

			std::vector<z3::Ast> fields;
			fields.push_back(new_len);
			if (unwrap_ref(e->type).kind == TY_DYN_ARRAY) {
				fields.push_back(new_len);
			}
			fields.push_back(new_data);
			return mk_tuple_val(dst_info, fields);
		}
		case EX_SLICE_MK: {
			const Type &dt = unwrap_ref(e->type);
			if (!dt.elem) {
				fail("EX_SLICE_MK missing element type");
				return nullptr;
			}
			z3::Ast def_e = mk_default_val(*dt.elem);
			if (!def_e) return nullptr;
			z3::Ast arr = api.mk_const_array(ctx, api.mk_bv_sort(ctx, 64), def_e);
			if (e->bool_val && e->args.size() == 1) {
				z3::Ast len_ast = encode_expr(e->args[0]);
				if (!len_ast) return nullptr;
				len_ast = coerce_bv_width(len_ast, api.get_bv_sort_size(ctx, api.get_sort(ctx, len_ast)), 64, true);
				if (dt.kind == TY_FIXED_ARRAY) {
					return arr;
				}
				TupleInfo info;
				if (!get_or_build_tuple(dt, &info)) return nullptr;
				std::vector<z3::Ast> fields;
				fields.push_back(len_ast);
				if (dt.kind == TY_DYN_ARRAY) fields.push_back(len_ast);
				fields.push_back(arr);
				return mk_tuple_val(info, fields);
			}
			for (size_t i = 0; i < e->args.size(); i++) {
				z3::Ast ev = encode_expr(e->args[i]);
				if (!ev) return nullptr;
				arr = api.mk_store(ctx, arr, mk_bv_u64((uint64_t)i, 64), ev);
			}
			if (dt.kind == TY_FIXED_ARRAY) {
				return arr;
			}
			TupleInfo info;
			if (!get_or_build_tuple(dt, &info)) return nullptr;
			z3::Ast len_ast = mk_bv_u64((uint64_t)e->args.size(), 64);
			std::vector<z3::Ast> fields;
			fields.push_back(len_ast);
			if (dt.kind == TY_DYN_ARRAY) fields.push_back(len_ast);
			fields.push_back(arr);
			return mk_tuple_val(info, fields);
		}
		case EX_MAP_MK: {
			return mk_default_val(e->type);
		}
		case EX_MAP_LEN: {
			if (e->args.size() != 1) {
				fail("EX_MAP_LEN requires 1 argument");
				return nullptr;
			}
			const Type &mt = unwrap_ref(e->args[0]->type);
			TupleInfo info;
			if (!get_or_build_tuple(mt, &info)) return nullptr;
			z3::Ast m = encode_expr(e->args[0]);
			if (!m) return nullptr;
			return encode_cast(get_tuple_field(m, info, 0), Type::make_bv(64, true), e->type);
		}
		case EX_MAP_HAS: {
			if (e->args.size() != 2) {
				fail("EX_MAP_HAS requires 2 arguments");
				return nullptr;
			}
			const Type &mt = unwrap_ref(e->args[0]->type);
			TupleInfo info;
			if (!get_or_build_tuple(mt, &info) || !mt.key) return nullptr;
			z3::Ast m = encode_expr(e->args[0]);
			z3::Ast k = encode_expr(e->args[1]);
			if (!m || !k) return nullptr;
			z3::Ast kc = encode_cast(k, e->args[1]->type, *mt.key);
			z3::Ast pres = get_tuple_field(m, info, 1);
			if (!kc || !pres) return nullptr;
			return api.mk_select(ctx, pres, kc);
		}
		case EX_MAP_GET: {
			if (e->args.size() != 2) {
				fail("EX_MAP_GET requires 2 arguments");
				return nullptr;
			}
			const Type &mt = unwrap_ref(e->args[0]->type);
			TupleInfo info;
			if (!get_or_build_tuple(mt, &info) || !mt.key || !mt.elem) return nullptr;
			z3::Ast m = encode_expr(e->args[0]);
			z3::Ast k = encode_expr(e->args[1]);
			if (!m || !k) return nullptr;
			z3::Ast kc = encode_cast(k, e->args[1]->type, *mt.key);
			z3::Ast pres = get_tuple_field(m, info, 1);
			z3::Ast vals = get_tuple_field(m, info, 2);
			if (!kc || !pres || !vals) return nullptr;
			z3::Ast has_k = api.mk_select(ctx, pres, kc);
			z3::Ast got_v = api.mk_select(ctx, vals, kc);
			z3::Ast def_v = mk_default_val(*mt.elem);
			if (!def_v) return nullptr;
			return mk_tuple_ite(has_k, got_v, def_v, *mt.elem);
		}
		case EX_MAP_SET: {
			if (e->args.size() != 3) {
				fail("EX_MAP_SET requires 3 arguments");
				return nullptr;
			}
			const Type &mt = unwrap_ref(e->args[0]->type);
			TupleInfo info;
			if (!get_or_build_tuple(mt, &info) || !mt.key || !mt.elem) return nullptr;
			z3::Ast m = encode_expr(e->args[0]);
			z3::Ast k = encode_expr(e->args[1]);
			z3::Ast v = encode_expr(e->args[2]);
			if (!m || !k || !v) return nullptr;
			z3::Ast kc = encode_cast(k, e->args[1]->type, *mt.key);
			z3::Ast vc = encode_cast(v, e->args[2]->type, *mt.elem);
			z3::Ast old_len = get_tuple_field(m, info, 0);
			z3::Ast old_pres = get_tuple_field(m, info, 1);
			z3::Ast old_vals = get_tuple_field(m, info, 2);
			if (!kc || !vc || !old_len || !old_pres || !old_vals) return nullptr;
			z3::Ast had_k = api.mk_select(ctx, old_pres, kc);
			z3::Ast max_i64 = mk_bv_u64((uint64_t)INT64_MAX, 64);
			z3::Ast inc_len = api.mk_ite(ctx, api.mk_bvslt(ctx, old_len, max_i64), api.mk_bvadd(ctx, old_len, mk_bv_u64(1, 64)), old_len);
			z3::Ast new_len = api.mk_ite(ctx, had_k, old_len, inc_len);
			z3::Ast new_pres = api.mk_store(ctx, old_pres, kc, api.mk_true(ctx));
			z3::Ast new_vals = api.mk_store(ctx, old_vals, kc, vc);
			std::vector<z3::Ast> fields = {new_len, new_pres, new_vals};
			return mk_tuple_val(info, fields);
		}
		case EX_MAP_DEL: {
			if (e->args.size() != 2) {
				fail("EX_MAP_DEL requires 2 arguments");
				return nullptr;
			}
			const Type &mt = unwrap_ref(e->args[0]->type);
			TupleInfo info;
			if (!get_or_build_tuple(mt, &info) || !mt.key || !mt.elem) return nullptr;
			z3::Ast m = encode_expr(e->args[0]);
			z3::Ast k = encode_expr(e->args[1]);
			if (!m || !k) return nullptr;
			z3::Ast kc = encode_cast(k, e->args[1]->type, *mt.key);
			z3::Ast old_len = get_tuple_field(m, info, 0);
			z3::Ast old_pres = get_tuple_field(m, info, 1);
			z3::Ast old_vals = get_tuple_field(m, info, 2);
			if (!kc || !old_len || !old_pres || !old_vals) return nullptr;
			z3::Ast had_k = api.mk_select(ctx, old_pres, kc);
			z3::Ast zero64 = mk_bv_u64(0, 64);
			z3::Ast dec_len = api.mk_ite(ctx, api.mk_bvsgt(ctx, old_len, zero64), api.mk_bvsub(ctx, old_len, mk_bv_u64(1, 64)), zero64);
			z3::Ast new_len = api.mk_ite(ctx, had_k, dec_len, old_len);
			z3::Ast new_pres = api.mk_store(ctx, old_pres, kc, api.mk_false(ctx));
			std::vector<z3::Ast> fields = {new_len, new_pres, old_vals};
			return mk_tuple_val(info, fields);
		}
		case EX_BITSET_IN: {
			if (e->args.size() != 2) {
				fail("EX_BITSET_IN requires 2 arguments");
				return nullptr;
			}
			const Type &set_t = unwrap_ref(e->args[1]->type);
			uint32_t w = set_t.bv_width > 0 ? set_t.bv_width : 64;
			z3::Ast elem = encode_expr(e->args[0]);
			z3::Ast bset = encode_expr(e->args[1]);
			if (!elem || !bset) return nullptr;
			z3::Ast elem_bv = encode_cast(elem, e->args[0]->type, Type::make_bv(w, true));
			if (!elem_bv) return nullptr;
			z3::Ast lo_ast = mk_bv_u64((uint64_t)set_t.bit_set_lo, w);
			z3::Ast hi_ast = mk_bv_u64((uint64_t)set_t.bit_set_hi, w);
			z3::Ast in_range_p[2] = {api.mk_bvsge(ctx, elem_bv, lo_ast), api.mk_bvsle(ctx, elem_bv, hi_ast)};
			z3::Ast in_range = api.mk_and(ctx, 2, in_range_p);
			z3::Ast bit_idx = api.mk_bvsub(ctx, elem_bv, lo_ast);
			z3::Ast mask = api.mk_bvshl(ctx, mk_bv_u64(1, w), bit_idx);
			z3::Ast bit_set = api.mk_not(ctx, api.mk_eq(ctx, api.mk_bvand(ctx, bset, mask), mk_bv_u64(0, w)));
			z3::Ast both[2] = {in_range, bit_set};
			return api.mk_and(ctx, 2, both);
		}
		case EX_FORALL:
			return encode_quantifier(e, true);
		case EX_EXISTS:
			return encode_quantifier(e, false);
		case EX_SPEC_CALL:
			return encode_spec_call(e);
		case EX_UNION_MK: {
			if (e->args.size() != 1) {
				fail("EX_UNION_MK requires 1 payload argument");
				return nullptr;
			}
			TupleInfo info;
			if (!get_or_build_tuple(e->type, &info)) return nullptr;
			if (info.is_empty_unit) return mk_bv_u64(0, 1);
			if (e->union_tag < 0 || (size_t)(e->union_tag + 1) >= info.field_types.size()) {
				fail("union tag out of range in EX_UNION_MK");
				return nullptr;
			}
			z3::Ast payload = encode_expr(e->args[0]);
			if (!payload) return nullptr;
			std::vector<z3::Ast> fields;
			fields.push_back(mk_bv_u64((uint64_t)e->union_tag, 32));
			for (size_t i = 1; i < info.field_types.size(); i++) {
				if ((int)(i - 1) == e->union_tag) {
					fields.push_back(payload);
				} else {
					z3::Ast dv = mk_default_val(info.field_types[i]);
					if (!dv) return nullptr;
					fields.push_back(dv);
				}
			}
			return mk_tuple_val(info, fields);
		}
		case EX_UNION_TAG: {
			if (e->args.size() != 1) {
				fail("EX_UNION_TAG requires 1 argument");
				return nullptr;
			}
			TupleInfo info;
			if (!get_or_build_tuple(e->args[0]->type, &info)) return nullptr;
			z3::Ast u = encode_expr(e->args[0]);
			if (!u) return nullptr;
			if (info.is_empty_unit) return encode_cast(mk_bv_u64(0, 32), Type::make_bv(32, false), e->type);
			z3::Ast tag_ast = get_tuple_field(u, info, 0);
			return encode_cast(tag_ast, Type::make_bv(32, false), e->type);
		}
		case EX_UNION_GET: {
			if (e->args.size() != 1) {
				fail("EX_UNION_GET requires 1 argument");
				return nullptr;
			}
			TupleInfo info;
			if (!get_or_build_tuple(e->args[0]->type, &info)) return nullptr;
			if (e->union_tag < 0 || (size_t)(e->union_tag + 1) >= info.projs.size()) {
				fail("union tag out of range in EX_UNION_GET");
				return nullptr;
			}
			z3::Ast u = encode_expr(e->args[0]);
			if (!u) return nullptr;
			return get_tuple_field(u, info, (size_t)(e->union_tag + 1));
		}
		case EX_ANY: {
			if (quant_depth > 0) {
				fail("EX_ANY inside quantifier not supported in SMT encoding");
				return nullptr;
			}
			z3::Ast fv = mk_scalarized_var("any", e->type, 0, true);
			if (!fv) return nullptr;
			assert_type_wellformedness(fv, e->type, 0);
			return fv;
		}
		case EX_LEN_CONST: {
			uint64_t lv = e->max_len != 0 ? e->max_len : e->bv_val.lo;
			return encode_cast(mk_bv_u64(lv, 64), Type::make_bv(64, true), e->type);
		}
		}

		fail("unhandled expression kind in SMT encoding");
		return nullptr;
	}

	std::string format_model_val(z3::Model model, z3::Ast ast, const Type &t_in, int depth) {
		if (depth > 8) return "...";
		const Type &t = unwrap_ref(t_in);
		std::unordered_map<z3::Ast, std::vector<z3::Ast>>::const_iterator tup_it = tuple_fields.find(ast);
		if (tup_it != tuple_fields.end()) {
			if (t.kind == TY_STRUCT) {
				TupleInfo info;
				if (!get_or_build_tuple(t, &info)) return "?";
				if (info.is_empty_unit) return t.name + "{}";
				if (tup_it->second.size() == info.field_types.size()) {
					std::string out = t.name + "{";
					for (size_t i = 0; i < info.field_types.size(); i++) {
						if (i > 0) out += ", ";
						out += info.field_names[i] + " = " + format_model_val(model, tup_it->second[i], info.field_types[i], depth + 1);
					}
					out += "}";
					return out;
				}
			} else if (t.kind == TY_UNION) {
				TupleInfo info;
				if (!get_or_build_tuple(t, &info)) return "?";
				if (info.is_empty_unit) return t.name + "{}";
				if (tup_it->second.size() == info.field_types.size()) {
					z3::Ast tag_val = nullptr;
					uint64_t tag = 0;
					if (api.model_eval(ctx, model, tup_it->second[0], true, &tag_val) && tag_val &&
					    api.get_numeral_uint64(ctx, tag_val, &tag) && (size_t)(tag + 1) < tup_it->second.size()) {
						char buf[64];
						snprintf(buf, sizeof(buf), "%llu", (unsigned long long)tag);
						return t.name + "{tag=" + buf + ", payload=" + format_model_val(model, tup_it->second[tag + 1], info.field_types[tag + 1], depth + 1) + "}";
					}
					return t.name + "{?}";
				}
			} else if ((t.kind == TY_SLICE || t.kind == TY_DYN_ARRAY) && t.elem) {
				size_t data_idx = (t.kind == TY_DYN_ARRAY) ? 2 : 1;
				if (tup_it->second.size() > data_idx) {
					z3::Ast len_val = nullptr;
					int64_t len = 0;
					bool got_len = api.model_eval(ctx, model, tup_it->second[0], true, &len_val) && len_val &&
					               api.get_numeral_int64(ctx, len_val, &len);
					if (!got_len) return "[len=?]";
					char lbuf[64];
					snprintf(lbuf, sizeof(lbuf), "%lld", (long long)len);
					std::string out = "[len=" + std::string(lbuf);
					z3::Ast arr = tup_it->second[data_idx];
					int64_t sample = len < 0 ? 0 : (len > 8 ? 8 : len);
					for (int64_t i = 0; i < sample; i++) {
						z3::Ast ev = api.mk_select(ctx, arr, mk_bv_u64((uint64_t)i, 64));
						out += ", " + format_model_val(model, ev, *t.elem, depth + 1);
					}
					if (len > 8) out += ", ...";
					out += "]";
					return out;
				}
			}
		}
		z3::Ast val = nullptr;
		if (!api.model_eval(ctx, model, ast, true, &val) || !val) {
			return "<unevaluated>";
		}
		switch (t.kind) {
		case TY_BOOL: {
			int bv = api.get_bool_value(ctx, val);
			if (bv == z3::L_TRUE) return "true";
			if (bv == z3::L_FALSE) return "false";
			return "?";
		}
		case TY_UNIT:
			return "{}";
		case TY_MATH_INT: {
			const char *ns = api.get_numeral_string(ctx, val);
			return ns ? std::string(ns) : std::string("?");
		}
		case TY_BV: {
			const char *ns = api.get_numeral_string(ctx, val);
			return format_bv_value(ns, t.bv_width, t.is_signed);
		}
		case TY_BIT_SET: {
			const char *ns = api.get_numeral_string(ctx, val);
			U128 v;
			if (parse_dec_to_u128(ns, &v)) {
				return u128_to_hex(u128_mask_width(v, t.bv_width));
			}
			return ns ? std::string(ns) : std::string("?");
		}
		case TY_FLOAT: {
			const char *ns = api.get_numeral_string(ctx, val);
			U128 v;
			if (parse_dec_to_u128(ns, &v)) {
				return "float(" + u128_to_hex(u128_mask_width(v, t.bv_width > 0 ? t.bv_width : 64)) + ")";
			}
			return ns ? std::string(ns) : std::string("?");
		}
		case TY_ENUM: {
			const char *ns = api.get_numeral_string(ctx, val);
			const EnumDef *def = prog.find_enum(t.name);
			U128 v;
			if (def && parse_dec_to_u128(ns, &v)) {
				v = u128_mask_width(v, def->bv_width);
				int64_t decoded = 0;
				if (def->is_signed && def->bv_width > 0 && def->bv_width < 64 && u128_sign_bit(v, def->bv_width)) {
					decoded = (int64_t)(v.lo | ~bv_mask64(def->bv_width));
				} else {
					decoded = (int64_t)v.lo;
				}
				for (size_t i = 0; i < def->variants.size(); i++) {
					if (def->variants[i].value == decoded) {
						return "." + def->variants[i].name;
					}
				}
			}
			return t.name + "(" + format_bv_value(ns, bv_like_width(prog, t), bv_like_signed(prog, t)) + ")";
		}
		case TY_STRUCT: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return "?";
			if (info.is_empty_unit) return t.name + "{}";
			if (info.is_recursive) return t.name + "{...}";
			std::string out = t.name + "{";
			for (size_t i = 0; i < info.projs.size(); i++) {
				if (i > 0) out += ", ";
				z3::Ast fv = api.mk_app(ctx, info.projs[i], 1, &val);
				out += info.field_names[i] + " = " + format_model_val(model, fv, info.field_types[i], depth + 1);
			}
			out += "}";
			return out;
		}
		case TY_UNION: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return "?";
			if (info.is_empty_unit) return t.name + "{}";
			if (info.is_recursive) {
				z3::Ast tag_ast = get_tuple_field(val, info, 0);
				z3::Ast tag_val = nullptr;
				uint64_t tag = 0;
				if (tag_ast && api.model_eval(ctx, model, tag_ast, true, &tag_val) && tag_val &&
				    api.get_numeral_uint64(ctx, tag_val, &tag)) {
					char buf[64];
					snprintf(buf, sizeof(buf), "%llu", (unsigned long long)tag);
					return t.name + "{tag=" + buf + "}";
				}
				return t.name + "{?}";
			}
			z3::Ast tag_ast = api.mk_app(ctx, info.projs[0], 1, &val);
			z3::Ast tag_val = nullptr;
			uint64_t tag = 0;
			if (api.model_eval(ctx, model, tag_ast, true, &tag_val) && tag_val &&
			    api.get_numeral_uint64(ctx, tag_val, &tag) && (size_t)(tag + 1) < info.projs.size()) {
				z3::Ast pv = api.mk_app(ctx, info.projs[tag + 1], 1, &val);
				char buf[64];
				snprintf(buf, sizeof(buf), "%llu", (unsigned long long)tag);
				return t.name + "{tag=" + buf + ", payload=" + format_model_val(model, pv, info.field_types[tag + 1], depth + 1) + "}";
			}
			return t.name + "{?}";
		}
		case TY_SLICE:
		case TY_DYN_ARRAY: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info) || !t.elem) return "?";
			z3::Ast len_ast = api.mk_app(ctx, info.projs[0], 1, &val);
			z3::Ast len_val = nullptr;
			int64_t len = 0;
			bool got_len = api.model_eval(ctx, model, len_ast, true, &len_val) && len_val &&
			               api.get_numeral_int64(ctx, len_val, &len);
			if (!got_len) {
				return "[len=?]";
			}
			char lbuf[64];
			snprintf(lbuf, sizeof(lbuf), "%lld", (long long)len);
			std::string out = "[len=" + std::string(lbuf);
			size_t data_idx = (t.kind == TY_DYN_ARRAY) ? 2 : 1;
			z3::Ast arr = api.mk_app(ctx, info.projs[data_idx], 1, &val);
			int64_t sample = len < 0 ? 0 : (len > 8 ? 8 : len);
			for (int64_t i = 0; i < sample; i++) {
				z3::Ast ev = api.mk_select(ctx, arr, mk_bv_u64((uint64_t)i, 64));
				out += ", " + format_model_val(model, ev, *t.elem, depth + 1);
			}
			if (len > 8) {
				out += ", ...";
			}
			out += "]";
			return out;
		}
		case TY_MAP: {
			TupleInfo info;
			if (!get_or_build_tuple(t, &info)) return "map{?}";
			z3::Ast len_ast = api.mk_app(ctx, info.projs[0], 1, &val);
			z3::Ast len_val = nullptr;
			int64_t len = 0;
			if (api.model_eval(ctx, model, len_ast, true, &len_val) && len_val &&
			    api.get_numeral_int64(ctx, len_val, &len)) {
				char lbuf[64];
				snprintf(lbuf, sizeof(lbuf), "%lld", (long long)len);
				return "map[len=" + std::string(lbuf) + "]";
			}
			return "map[len=?]";
		}
		case TY_FIXED_ARRAY: {
			if (!t.elem) return "[]";
			uint64_t sample = t.array_len > 8 ? 8 : t.array_len;
			std::string out = "[";
			for (uint64_t i = 0; i < sample; i++) {
				if (i > 0) out += ", ";
				z3::Ast ev = api.mk_select(ctx, val, mk_bv_u64(i, 64));
				out += format_model_val(model, ev, *t.elem, depth + 1);
			}
			if (t.array_len > 8) {
				out += ", ...";
			}
			out += "]";
			return out;
		}
		case TY_REF:
			return "?";
		}
		return "?";
	}

	void extract_counterexample(z3::Model model, const VC &vc, std::vector<CounterexampleBinding> *out) {
		std::unordered_set<std::string> seen;
		for (size_t i = 0; i < vc.env.size(); i++) {
			const std::string &name = vc.env[i].first;
			if (seen.count(name) > 0) continue;
			std::unordered_map<std::string, z3::Ast>::const_iterator it = var_asts.find(name);
			if (it == var_asts.end()) continue;
			seen.insert(name);
			CounterexampleBinding b;
			b.name = name;
			b.type = vc.env[i].second;
			b.formatted_value = format_model_val(model, it->second, b.type, 0);
			out->push_back(std::move(b));
		}
		for (size_t i = 0; i < vc.obligation.tracked_vars.size(); i++) {
			const std::string &name = vc.obligation.tracked_vars[i];
			if (seen.count(name) > 0) continue;
			std::unordered_map<std::string, z3::Ast>::const_iterator it = var_asts.find(name);
			std::unordered_map<std::string, Type>::const_iterator tit = var_types.find(name);
			if (it == var_asts.end() || tit == var_types.end()) continue;
			seen.insert(name);
			CounterexampleBinding b;
			b.name = name;
			b.type = tit->second;
			b.formatted_value = format_model_val(model, it->second, b.type, 0);
			out->push_back(std::move(b));
		}
	}
};

struct AstTheoryProfile {
	bool has_quant;
	bool has_array;
	bool has_non_bv;
	bool has_uf;
	int bool_sk;
	int bv_sk;
	int arr_sk;
	int app_ak;
	int uninterp_dk;
	std::unordered_set<z3::Ast> visited;

	AstTheoryProfile()
		: has_quant(false), has_array(false), has_non_bv(false), has_uf(false),
		  bool_sk(-1), bv_sk(-1), arr_sk(-1), app_ak(-1), uninterp_dk(-1) {}
};

static void classify_sort_rec(const z3::Api &api, z3::Context ctx, z3::Sort s, AstTheoryProfile *prof, int depth) {
	if (!s || depth > 8) {
		prof->has_non_bv = true;
		return;
	}
	int sk = api.get_sort_kind(ctx, s);
	if (sk == prof->bool_sk || sk == prof->bv_sk) {
		return;
	}
	if (sk == prof->arr_sk) {
		prof->has_array = true;
		if (!api.get_array_sort_domain || !api.get_array_sort_range) {
			prof->has_non_bv = true;
			return;
		}
		z3::Sort dom = api.get_array_sort_domain(ctx, s);
		z3::Sort rng = api.get_array_sort_range(ctx, s);
		int dom_sk = dom ? api.get_sort_kind(ctx, dom) : -1;
		int rng_sk = rng ? api.get_sort_kind(ctx, rng) : -1;
		if (dom_sk != prof->bv_sk || (rng_sk != prof->bv_sk && rng_sk != prof->bool_sk)) {
			prof->has_non_bv = true;
		}
		return;
	}
	prof->has_non_bv = true;
}

static void classify_ast_rec(const z3::Api &api, z3::Context ctx, z3::Ast root, AstTheoryProfile *prof) {
	if (!root) return;
	std::vector<z3::Ast> stack;
	stack.push_back(root);
	while (!stack.empty()) {
		z3::Ast node = stack.back();
		stack.pop_back();
		if (!node || !prof->visited.insert(node).second) continue;
		int ak = api.get_ast_kind(ctx, node);
		if (ak == 3) {
			prof->has_quant = true;
			continue;
		}
		z3::Sort s = api.get_sort(ctx, node);
		if (s) {
			classify_sort_rec(api, ctx, s, prof, 0);
		}
		if (ak == prof->app_ak) {
			z3::App app = api.to_app(ctx, node);
			unsigned n = api.get_app_num_args(ctx, app);
			if (n > 0) {
				z3::FuncDecl d = api.get_app_decl(ctx, app);
				if (api.get_decl_kind(ctx, d) == prof->uninterp_dk) {
					prof->has_uf = true;
				}
				for (unsigned i = 0; i < n; i++) {
					stack.push_back(api.get_app_arg(ctx, app, i));
				}
			}
		} else if (ak != 0) {
			prof->has_non_bv = true;
		}
	}
}

static uint64_t elapsed_ms_since(std::chrono::steady_clock::time_point start) {
	std::chrono::steady_clock::time_point now = std::chrono::steady_clock::now();
	return (uint64_t)std::chrono::duration_cast<std::chrono::milliseconds>(now - start).count();
}

} // namespace smt_z3_impl

CheckResult smt_check_vc(
	const z3::Api &z3api,
	const Program &prog,
	const VC &vc,
	const SmtOptions &opts,
	uint32_t dump_index
) {
	std::chrono::steady_clock::time_point t0 = std::chrono::steady_clock::now();
	CheckResult res;
	res.obligation = vc.obligation;

	if (!z3api.loaded) {
		res.status = CHECK_ERROR;
		res.message = z3api.load_error.empty() ? "Z3 library not loaded" : z3api.load_error;
		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
		return res;
	}

	smt_z3_impl::ErrorSlotScope err_scope(&z3api);
	smt_z3_impl::SmtEncoder enc(z3api, prog);
	if (!enc.init()) {
		res.status = CHECK_ERROR;
		res.message = enc.error_msg;
		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
		return res;
	}

	enc.analyze_vc(vc);

	for (size_t i = 0; i < vc.env.size(); i++) {
		if (enc.referenced_vars.count(vc.env[i].first) == 0) continue;
		if (!enc.declare_env_var(vc.env[i].first, vc.env[i].second)) {
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			return res;
		}
	}

	for (size_t i = 0; i < vc.assumptions.size(); i++) {
		z3::Ast a = enc.encode_expr(vc.assumptions[i]);
		if (!a || enc.check_z3_err()) {
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			return res;
		}
		enc.add_assert(a);
	}

	z3::Ast goal = enc.encode_expr(vc.goal);
	if (!goal || enc.check_z3_err()) {
		res.status = CHECK_ERROR;
		res.message = enc.error_msg;
		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
		return res;
	}
	enc.add_assert(z3api.mk_not(enc.ctx, goal));

	if (enc.check_z3_err()) {
		res.status = CHECK_ERROR;
		res.message = enc.error_msg;
		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
		return res;
	}

	std::vector<z3::Ast> final_asserts;
	final_asserts.reserve(enc.pending_asserts.size());
	for (size_t i = 0; i < enc.pending_asserts.size(); i++) {
		z3::Ast sa = z3api.simplify ? z3api.simplify(enc.ctx, enc.pending_asserts[i]) : enc.pending_asserts[i];
		if (!sa || enc.check_z3_err()) {
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			return res;
		}
		int bv = z3api.get_bool_value(enc.ctx, sa);
		if (bv == z3::L_TRUE) {
			continue;
		}
		if (bv == z3::L_FALSE) {
			res.status = CHECK_PROVED;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			return res;
		}
		final_asserts.push_back(sa);
	}

	smt_z3_impl::AstTheoryProfile prof;
	z3::Sort bool_s = z3api.mk_bool_sort(enc.ctx);
	z3::Sort bv1_s = z3api.mk_bv_sort(enc.ctx, 1);
	z3::Sort arr_s = z3api.mk_array_sort(enc.ctx, bv1_s, bv1_s);
	z3::Ast probe = z3api.mk_fresh_const(enc.ctx, "__logic_probe", bool_s);
	prof.bool_sk = z3api.get_sort_kind(enc.ctx, bool_s);
	prof.bv_sk = z3api.get_sort_kind(enc.ctx, bv1_s);
	prof.arr_sk = z3api.get_sort_kind(enc.ctx, arr_s);
	prof.app_ak = z3api.get_ast_kind(enc.ctx, probe);
	prof.uninterp_dk = z3api.get_decl_kind(enc.ctx, z3api.get_app_decl(enc.ctx, z3api.to_app(enc.ctx, probe)));

	for (size_t i = 0; i < final_asserts.size(); i++) {
		smt_z3_impl::classify_ast_rec(z3api, enc.ctx, final_asserts[i], &prof);
	}

	if (!prof.has_quant && !prof.has_non_bv && !prof.has_uf && z3api.mk_solver_for_logic) {
		const char *logic_name = prof.has_array ? "QF_ABV" : "QF_BV";
		enc.solver = z3api.mk_solver_for_logic(enc.ctx, enc.mk_sym(logic_name));
	}
	if (!enc.solver) {
		enc.solver = z3api.mk_solver(enc.ctx);
	}
	if (!enc.solver) {
		res.status = CHECK_ERROR;
		res.message = "Z3_mk_solver returned null";
		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
		return res;
	}
	z3api.solver_inc_ref(enc.ctx, enc.solver);

	if (opts.timeout_ms > 0) {
		enc.params = z3api.mk_params(enc.ctx);
		if (enc.params) {
			z3api.params_inc_ref(enc.ctx, enc.params);
			z3api.params_set_uint(enc.ctx, enc.params, z3api.mk_string_symbol(enc.ctx, "timeout"), opts.timeout_ms);
			if (enc.has_shifted_quant && prof.has_quant) {
				z3api.params_set_uint(enc.ctx, enc.params, z3api.mk_string_symbol(enc.ctx, "smt.qi.max_instances"), 500);
			}
			z3api.solver_set_params(enc.ctx, enc.solver, enc.params);
		}
	} else if (enc.has_shifted_quant && prof.has_quant) {
		enc.params = z3api.mk_params(enc.ctx);
		if (enc.params) {
			z3api.params_inc_ref(enc.ctx, enc.params);
			z3api.params_set_uint(enc.ctx, enc.params, z3api.mk_string_symbol(enc.ctx, "smt.qi.max_instances"), 500);
			z3api.solver_set_params(enc.ctx, enc.solver, enc.params);
		}
	}

	for (size_t i = 0; i < final_asserts.size(); i++) {
		z3api.solver_assert(enc.ctx, enc.solver, final_asserts[i]);
	}

	if (enc.check_z3_err()) {
		res.status = CHECK_ERROR;
		res.message = enc.error_msg;
		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
		return res;
	}

	if (!opts.dump_smt_dir.empty()) {
		const char *s = z3api.solver_to_string(enc.ctx, enc.solver);
		if (s) {
			std::string content(s);
			content += "\n(check-sat)\n";
			std::string path = opts.dump_smt_dir + "/" +
				smt_z3_impl::sanitize_filename(vc.obligation.proc_name) + "_" +
				std::to_string(dump_index) + ".smt2";
			std::string dump_err;
			if (!smt_z3_impl::write_text_file(path, content, &dump_err)) {
				res.status = CHECK_ERROR;
				res.message = dump_err;
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				return res;
			}
		}
	}

	int status = z3api.solver_check(enc.ctx, enc.solver);
	if (enc.check_z3_err()) {
		res.status = CHECK_ERROR;
		res.message = enc.error_msg;
		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
		return res;
	}

	if (status == z3::L_UNDEF && prof.has_quant && z3api.params_set_bool) {
		z3::Params mbqi_p = z3api.mk_params(enc.ctx);
		if (mbqi_p) {
			z3api.params_inc_ref(enc.ctx, mbqi_p);
			if (opts.timeout_ms > 0) {
				z3api.params_set_uint(enc.ctx, mbqi_p, z3api.mk_string_symbol(enc.ctx, "timeout"), opts.timeout_ms);
			}
			z3api.params_set_bool(enc.ctx, mbqi_p, z3api.mk_string_symbol(enc.ctx, "smt.ematching"), false);
			z3api.solver_set_params(enc.ctx, enc.solver, mbqi_p);
			z3api.params_dec_ref(enc.ctx, mbqi_p);
			status = z3api.solver_check(enc.ctx, enc.solver);
			if (enc.check_z3_err()) {
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				return res;
			}
		}
	}

	if (status == z3::L_FALSE) {
		res.status = CHECK_PROVED;
	} else if (status == z3::L_TRUE) {
		res.status = CHECK_REFUTED;
		z3::Model model = z3api.solver_get_model(enc.ctx, enc.solver);
		if (model) {
			z3api.model_inc_ref(enc.ctx, model);
			enc.extract_counterexample(model, vc, &res.model);
			z3api.model_dec_ref(enc.ctx, model);
		}
		if (enc.check_z3_err()) {
			res.message = enc.error_msg;
		}
	} else {
		res.status = CHECK_UNKNOWN;
		const char *reason = z3api.solver_get_reason_unknown(enc.ctx, enc.solver);
		res.message = reason ? reason : "solver returned unknown";
	}

	res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
	return res;
}

} // namespace vir
} // namespace odin_verify
