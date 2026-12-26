#include "smt_z3.hpp"

#include <chrono>
#include <mutex>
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
	bool has_opaque_rest;

	TupleInfo() : sort(nullptr), ctor(nullptr), is_empty_unit(false), is_recursive(false), has_opaque_rest(false) {}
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

static std::string u128_to_odin_hex(U128 v) {
	std::string raw = u128_to_hex(v);
	if (raw.size() <= 6) return raw;
	std::string digits = raw.substr(2);
	std::string out = "0x";
	size_t n = digits.size();
	for (size_t i = 0; i < n; i++) {
		if (i > 0 && ((n - i) % 4) == 0) {
			out.push_back('_');
		}
		out.push_back(digits[i]);
	}
	return out;
}

static std::string short_type_display_name(const std::string &name) {
	size_t dot = name.rfind('.');
	if (dot != std::string::npos && dot + 1 < name.size()) {
		return name.substr(dot + 1);
	}
	return name;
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
		return dec + " (" + u128_to_odin_hex(v) + ")";
	}
	if (u128_sign_bit(v, width)) {
		U128 mag = u128_twos_neg(v, width);
		std::string dec = "-" + u128_to_dec(mag);
		if (mag.hi == 0 && mag.lo < 16) {
			return dec;
		}
		return dec + " (" + u128_to_odin_hex(v) + ")";
	}
	std::string dec = u128_to_dec(v);
	if (v.hi == 0 && v.lo < 16) {
		return dec;
	}
	return dec + " (" + u128_to_odin_hex(v) + ")";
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
	z3::Solver qf_solver;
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
	std::unordered_map<std::string, std::vector<z3::Ast>> var_wf_asserts;
	std::unordered_map<std::string, z3::FuncDecl> uf_cache;
	std::unordered_set<std::string> uf_axioms_emitted;
	std::unordered_map<z3::Ast, std::vector<z3::Ast>> tuple_fields;
	std::unordered_map<const Expr *, z3::Ast> base_expr_cache;
	std::unordered_map<const Expr *, z3::Ast> expr_cache;
	std::vector<z3::Ast> pending_asserts;
	std::vector<z3::Ast> global_axioms;
	bool                 in_vc_encode;
	std::vector<std::unordered_map<std::string, z3::Ast>> scopes;
	std::vector<std::string> inline_stack;
	uint32_t quant_depth;
	int bv_sort_kind;
	bool in_old;
	bool has_shifted_quant;
	bool use_field_pruning;
	std::unordered_set<std::string> referenced_vars;
	std::unordered_set<std::string> whole_structs;
	std::unordered_set<std::string> opaque_rest_structs;
	std::unordered_set<std::string> slice_elems_read;
	std::unordered_map<std::string, std::unordered_set<std::string>> used_struct_fields;
	std::unordered_set<std::string> analyzed_specs;
	std::unordered_set<std::string> analyzing_specs;
	std::unordered_set<std::string> vc_revealed_funcs;
	z3::Sort fuel_sort;
	z3::Ast fuel_zero;
	z3::FuncDecl fuel_succ;
	std::unordered_map<std::string, z3::FuncDecl> fuel_uf_cache;
	std::unordered_set<std::string> fuel_axioms_emitted;
	std::unordered_map<std::string, bool> recursive_spec_cache;
	bool encoding_fuel_body;
	std::string encoding_fuel_fn;
	z3::Ast encoding_fuel_k;
	z3::FuncDecl encoding_fuel_decl;
	int app_ak_cached;
	int numeral_ak_cached;
	int uninterp_dk_cached;
	int select_dk_cached;
	int store_dk_cached;
	int ite_dk_cached;
	int zext_dk_cached;
	int sext_dk_cached;
	int concat_dk_cached;

	SmtEncoder(const z3::Api &z3api, const Program &p)
		: api(z3api), prog(p), ctx(nullptr), solver(nullptr), qf_solver(nullptr), params(nullptr),
		  has_error(false), in_vc_encode(false), quant_depth(0), bv_sort_kind(-1),
		  in_old(false), has_shifted_quant(false), use_field_pruning(false),
		  fuel_sort(nullptr), fuel_zero(nullptr), fuel_succ(nullptr),
		  encoding_fuel_body(false), encoding_fuel_k(nullptr), encoding_fuel_decl(nullptr),
		  app_ak_cached(-1), numeral_ak_cached(-1), uninterp_dk_cached(-1), select_dk_cached(-1),
		  store_dk_cached(-1), ite_dk_cached(-1), zext_dk_cached(-1), sext_dk_cached(-1), concat_dk_cached(-1) {}

	bool is_recursive_spec(const Func *fn) {
		if (!fn || !fn->spec_body) return false;
		std::unordered_map<std::string, bool>::const_iterator it = recursive_spec_cache.find(fn->name);
		if (it != recursive_spec_cache.end()) return it->second;
		bool rec = false;
		std::vector<const Expr *> stk;
		std::unordered_set<const Expr *> vis;
		stk.push_back(fn->spec_body.get());
		while (!stk.empty()) {
			const Expr *cur = stk.back();
			stk.pop_back();
			if (!cur || !vis.insert(cur).second) continue;
			if (cur->kind == EX_SPEC_CALL && cur->field_or_callee == fn->name) {
				rec = true;
				break;
			}
			for (size_t i = 0; i < cur->args.size(); i++) {
				if (cur->args[i]) stk.push_back(cur->args[i].get());
			}
		}
		recursive_spec_cache[fn->name] = rec;
		return rec;
	}

	bool ensure_fuel_sort() {
		if (fuel_sort) return true;
		fuel_sort = api.mk_uninterpreted_sort(ctx, mk_sym("__Fuel"));
		if (!fuel_sort || check_z3_err()) return false;
		fuel_zero = api.mk_const(ctx, mk_sym("__Fuel_Z"), fuel_sort);
		fuel_succ = api.mk_func_decl(ctx, mk_sym("__Fuel_S"), 1, &fuel_sort, fuel_sort);
		return fuel_zero != nullptr && fuel_succ != nullptr && !check_z3_err();
	}

	z3::Ast mk_fuel_n(uint32_t n) {
		if (!ensure_fuel_sort()) return nullptr;
		z3::Ast cur = fuel_zero;
		for (uint32_t i = 0; i < n; i++) {
			cur = api.mk_app(ctx, fuel_succ, 1, &cur);
		}
		return cur;
	}

	static void get_extra_trigger_probes(
		const z3::Api &api,
		int *numeral_ak,
		int *store_dk,
		int *ite_dk,
		int *zext_dk,
		int *sext_dk,
		int *concat_dk
	) {
		struct ExtraProbeCache {
			bool ready;
			int numeral_ak;
			int store_dk;
			int ite_dk;
			int zext_dk;
			int sext_dk;
			int concat_dk;
			ExtraProbeCache()
				: ready(false), numeral_ak(-1), store_dk(-1), ite_dk(-1),
				  zext_dk(-1), sext_dk(-1), concat_dk(-1) {}
		};
		static std::mutex probe_mu;
		static ExtraProbeCache cache;
		std::lock_guard<std::mutex> lk(probe_mu);
		if (!cache.ready) {
			z3::Config pcfg = api.mk_config();
			if (pcfg) {
				z3::Context pctx = api.mk_context(pcfg);
				api.del_config(pcfg);
				if (pctx) {
					z3::Sort bs = api.mk_bool_sort(pctx);
					z3::Sort bv1 = api.mk_bv_sort(pctx, 1);
					z3::Sort arrs = api.mk_array_sort(pctx, bv1, bv1);
					z3::Ast p = api.mk_fresh_const(pctx, "__trig_p", bs);
					z3::Ast a = api.mk_fresh_const(pctx, "__trig_a", arrs);
					z3::Ast k = api.mk_fresh_const(pctx, "__trig_k", bv1);
					z3::Ast num = api.mk_unsigned_int64(pctx, 0, bv1);
					z3::Ast sto = api.mk_store(pctx, a, k, k);
					z3::Ast ite = api.mk_ite(pctx, p, k, k);
					z3::Ast zex = api.mk_zero_ext(pctx, 1, k);
					z3::Ast sex = api.mk_sign_ext(pctx, 1, k);
					z3::Ast cat = api.mk_concat(pctx, k, k);
					if (num) cache.numeral_ak = api.get_ast_kind(pctx, num);
					if (sto) cache.store_dk = api.get_decl_kind(pctx, api.get_app_decl(pctx, api.to_app(pctx, sto)));
					if (ite) cache.ite_dk = api.get_decl_kind(pctx, api.get_app_decl(pctx, api.to_app(pctx, ite)));
					if (zex) cache.zext_dk = api.get_decl_kind(pctx, api.get_app_decl(pctx, api.to_app(pctx, zex)));
					if (sex) cache.sext_dk = api.get_decl_kind(pctx, api.get_app_decl(pctx, api.to_app(pctx, sex)));
					if (cat) cache.concat_dk = api.get_decl_kind(pctx, api.get_app_decl(pctx, api.to_app(pctx, cat)));
					api.del_context(pctx);
				}
			}
			cache.ready = true;
		}
		*numeral_ak = cache.numeral_ak;
		*store_dk = cache.store_dk;
		*ite_dk = cache.ite_dk;
		*zext_dk = cache.zext_dk;
		*sext_dk = cache.sext_dk;
		*concat_dk = cache.concat_dk;
	}

	void ensure_trigger_probes() {
		if (app_ak_cached >= 0) return;
		z3::Sort bs = api.mk_bool_sort(ctx);
		z3::Sort bv1 = api.mk_bv_sort(ctx, 1);
		z3::Sort arrs = api.mk_array_sort(ctx, bv1, bv1);
		z3::Ast p = api.mk_fresh_const(ctx, "__trig_p", bs);
		z3::Ast a = api.mk_fresh_const(ctx, "__trig_a", arrs);
		z3::Ast k = api.mk_fresh_const(ctx, "__trig_k", bv1);
		z3::Ast sel = api.mk_select(ctx, a, k);
		if (p) {
			app_ak_cached = api.get_ast_kind(ctx, p);
			uninterp_dk_cached = api.get_decl_kind(ctx, api.get_app_decl(ctx, api.to_app(ctx, p)));
		}
		if (sel) {
			select_dk_cached = api.get_decl_kind(ctx, api.get_app_decl(ctx, api.to_app(ctx, sel)));
		}
		get_extra_trigger_probes(
			api,
			&numeral_ak_cached,
			&store_dk_cached,
			&ite_dk_cached,
			&zext_dk_cached,
			&sext_dk_cached,
			&concat_dk_cached
		);
	}

	bool is_direct_index_bvar(z3::Ast arg, z3::Ast bvar) {
		if (!arg || !bvar) return false;
		if (arg == bvar) return true;
		if (api.get_ast_kind(ctx, arg) != app_ak_cached) return false;
		z3::App app = api.to_app(ctx, arg);
		int dk = api.get_decl_kind(ctx, api.get_app_decl(ctx, app));
		unsigned nargs = api.get_app_num_args(ctx, app);
		if ((dk == zext_dk_cached || dk == sext_dk_cached) && nargs == 1) {
			return api.get_app_arg(ctx, app, 0) == bvar;
		}
		if (dk == concat_dk_cached && nargs == 2) {
			return api.get_app_arg(ctx, app, 1) == bvar && !ast_contains_var(api.get_app_arg(ctx, app, 0), bvar);
		}
		return false;
	}

	bool is_ground_pattern_base(z3::Ast root, z3::Ast bvar) {
		if (!root) return false;
		std::vector<z3::Ast> stk;
		std::unordered_set<z3::Ast> vis;
		stk.push_back(root);
		while (!stk.empty()) {
			z3::Ast cur = stk.back();
			stk.pop_back();
			if (!cur || !vis.insert(cur).second) continue;
			if (cur == bvar) return false;
			int ak = api.get_ast_kind(ctx, cur);
			if (ak == numeral_ak_cached) continue;
			if (ak != app_ak_cached) return false;
			z3::App app = api.to_app(ctx, cur);
			int dk = api.get_decl_kind(ctx, api.get_app_decl(ctx, app));
			if (dk == select_dk_cached || dk == store_dk_cached || dk == ite_dk_cached) return false;
			unsigned nargs = api.get_app_num_args(ctx, app);
			for (unsigned i = 0; i < nargs; i++) {
				stk.push_back(api.get_app_arg(ctx, app, i));
			}
		}
		return true;
	}

	bool ast_contains_var(z3::Ast root, z3::Ast target) {
		if (!root || !target) return false;
		if (root == target) return true;
		std::vector<z3::Ast> stk;
		std::unordered_set<z3::Ast> vis;
		stk.push_back(root);
		while (!stk.empty()) {
			z3::Ast cur = stk.back();
			stk.pop_back();
			if (!cur || !vis.insert(cur).second) continue;
			if (cur == target) return true;
			if (api.get_ast_kind(ctx, cur) != app_ak_cached) continue;
			z3::App app = api.to_app(ctx, cur);
			unsigned nargs = api.get_app_num_args(ctx, app);
			for (unsigned i = 0; i < nargs; i++) {
				stk.push_back(api.get_app_arg(ctx, app, i));
			}
		}
		return false;
	}

	bool expr_has_nested_quant(const ExprPtr &ex) {
		if (!ex) return false;
		std::vector<const Expr *> stk;
		std::unordered_set<const Expr *> vis;
		stk.push_back(ex.get());
		while (!stk.empty()) {
			const Expr *cur = stk.back();
			stk.pop_back();
			if (!cur || !vis.insert(cur).second) continue;
			if (cur->kind == EX_FORALL || cur->kind == EX_EXISTS) return true;
			for (size_t i = 0; i < cur->args.size(); i++) {
				if (cur->args[i]) stk.push_back(cur->args[i].get());
			}
		}
		return false;
	}

	void collect_safe_auto_triggers(z3::Ast root, z3::Ast bvar, std::vector<z3::Ast> *out) {
		if (!root || !bvar || !out) return;
		ensure_trigger_probes();
		if (app_ak_cached < 0) return;
		z3::Sort bool_s = api.mk_bool_sort(ctx);
		std::vector<std::pair<z3::Ast, z3::Ast>> select_trigs;
		std::unordered_set<z3::Ast> select_added;
		std::unordered_set<z3::Ast> shifted_arr_bases;
		std::vector<z3::Ast> uf_trigs;
		std::unordered_set<z3::Ast> uf_added;
		bool has_bvar_in_arr_base = false;
		bool uf_blocked = false;
		std::vector<std::pair<z3::Ast, bool>> stk;
		std::unordered_set<z3::Ast> vis;
		stk.push_back(std::make_pair(root, false));
		while (!stk.empty()) {
			z3::Ast cur = stk.back().first;
			bool inside_uf = stk.back().second;
			stk.pop_back();
			if (!cur) continue;
			if (api.get_ast_kind(ctx, cur) != app_ak_cached) continue;
			z3::App app = api.to_app(ctx, cur);
			z3::FuncDecl d = api.get_app_decl(ctx, app);
			int dk = api.get_decl_kind(ctx, d);
			unsigned nargs = api.get_app_num_args(ctx, app);
			if (dk == select_dk_cached && nargs == 2) {
				z3::Ast arr_base = api.get_app_arg(ctx, app, 0);
				z3::Ast idx_arg = api.get_app_arg(ctx, app, 1);
				if (ast_contains_var(arr_base, bvar)) {
					has_bvar_in_arr_base = true;
				} else if (ast_contains_var(idx_arg, bvar)) {
					if (is_direct_index_bvar(idx_arg, bvar)) {
						if (is_ground_pattern_base(arr_base, bvar) &&
						    select_added.insert(cur).second) {
							select_trigs.push_back(std::make_pair(cur, arr_base));
						}
					} else {
						shifted_arr_bases.insert(arr_base);
					}
				}
			} else if (dk == uninterp_dk_cached && nargs > 0 && !uf_blocked) {
				bool has_direct_bvar = false;
				bool has_complex_bvar = false;
				bool all_other_ground = true;
				for (unsigned i = 0; i < nargs; i++) {
					z3::Ast arg = api.get_app_arg(ctx, app, i);
					if (is_direct_index_bvar(arg, bvar)) {
						has_direct_bvar = true;
					} else if (ast_contains_var(arg, bvar)) {
						has_complex_bvar = true;
					} else if (!is_ground_pattern_base(arg, bvar)) {
						all_other_ground = false;
					}
				}
				if (inside_uf && (has_direct_bvar || has_complex_bvar)) {
					uf_blocked = true;
				} else if (has_complex_bvar) {
					uf_blocked = true;
				} else if (has_direct_bvar && all_other_ground && api.get_sort(ctx, cur) != bool_s &&
				           uf_added.insert(cur).second && uf_trigs.size() < 2) {
					uf_trigs.push_back(cur);
				}
			}
			if (!vis.insert(cur).second) continue;
			bool child_inside_uf = inside_uf || (dk == uninterp_dk_cached && nargs > 0);
			for (unsigned i = 0; i < nargs; i++) {
				stk.push_back(std::make_pair(api.get_app_arg(ctx, app, i), child_inside_uf));
			}
		}
		if (has_bvar_in_arr_base || !shifted_arr_bases.empty() || uf_blocked) {
			out->clear();
			return;
		}
		std::vector<z3::Ast> filtered_select;
		for (size_t i = 0; i < select_trigs.size() && filtered_select.size() < 4; i++) {
			filtered_select.push_back(select_trigs[i].first);
		}
		if (!filtered_select.empty()) {
			*out = std::move(filtered_select);
			return;
		}
		if (!uf_trigs.empty()) {
			*out = std::move(uf_trigs);
		}
	}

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

	void mark_opaque_identity_rec(const Type &t_in, std::unordered_set<std::string> *vis_unions) {
		const Type &t = unwrap_ref(t_in);
		switch (t.kind) {
		case TY_STRUCT: {
			if (!opaque_rest_structs.insert(t.name).second) return;
			const StructDef *def = prog.find_struct(t.name);
			if (def) {
				for (size_t i = 0; i < def->fields.size(); i++) {
					mark_opaque_identity_rec(def->fields[i].type, vis_unions);
				}
			}
			break;
		}
		case TY_UNION: {
			if (!vis_unions->insert(t.name).second) return;
			const UnionDef *def = prog.find_union(t.name);
			if (def) {
				for (size_t i = 0; i < def->variants.size(); i++) {
					mark_opaque_identity_rec(def->variants[i], vis_unions);
				}
			}
			break;
		}
		case TY_SLICE:
		case TY_DYN_ARRAY:
		case TY_FIXED_ARRAY:
			if (t.elem) {
				mark_opaque_identity_rec(*t.elem, vis_unions);
			}
			break;
		case TY_MAP:
			if (t.key) mark_opaque_identity_rec(*t.key, vis_unions);
			if (t.elem) mark_opaque_identity_rec(*t.elem, vis_unions);
			break;
		default:
			break;
		}
	}

	void mark_opaque_identity(const Type &t_in) {
		std::unordered_set<std::string> vis_unions;
		mark_opaque_identity_rec(t_in, &vis_unions);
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
				ExprPtr base = e->args[0];
				while (base && base->kind == EX_STRUCT_SET && base->args.size() == 2) {
					if (base->field_or_callee == e->field_or_callee) {
						analyze_expr_rec(base->args[1], pol, vis);
						return;
					}
					base = base->args[0];
				}
				const Type &bt = unwrap_ref(base->type);
				if (bt.kind == TY_STRUCT) {
					used_struct_fields[bt.name].insert(e->field_or_callee);
				}
				analyze_expr_rec(base, 0, vis);
				return;
			}
			break;
		case EX_SLICE_LEN:
		case EX_SLICE_CAP:
			if (e->args.size() >= 1 && e->args[0]) {
				ExprPtr base = e->args[0];
				while (base && base->kind == EX_SLICE_SET && base->args.size() == 3) {
					base = base->args[0];
				}
				analyze_expr_rec(base, 0, vis);
				return;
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
			const Func *fn = prog.find_func(e->field_or_callee);
			bool is_opaque_hidden = fn && fn->is_opaque && vc_revealed_funcs.count(fn->name) == 0;
			bool is_rec = fn && is_recursive_spec(fn);
			bool can_inline = fn && fn->spec_body && !is_opaque_hidden && !is_rec &&
				e->args.size() == fn->params.size() &&
				analyzing_specs.count(fn->name) == 0 && analyzing_specs.size() < 16;
			if (!can_inline) {
				mark_opaque_identity(e->type);
				for (size_t i = 0; i < e->args.size(); i++) {
					mark_opaque_identity(e->args[i]->type);
				}
			}
			if (fn && fn->spec_body && !is_opaque_hidden && analyzed_specs.insert(fn->name).second) {
				analyzing_specs.insert(fn->name);
				analyze_expr_rec(fn->spec_body, 0, vis);
				analyzing_specs.erase(fn->name);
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

	void analyze_func_vcs(const std::vector<VC> &vcs) {
		use_field_pruning = true;
		std::unordered_map<const Expr *, int> vis;
		for (size_t k = 0; k < vcs.size(); k++) {
			for (size_t i = 0; i < vcs[k].assumptions.size(); i++) {
				analyze_expr_rec(vcs[k].assumptions[i], 1, &vis);
			}
			analyze_expr_rec(vcs[k].goal, -1, &vis);
		}
	}

	~SmtEncoder() {
		if (ctx) {
			if (params) api.params_dec_ref(ctx, params);
			if (qf_solver) api.solver_dec_ref(ctx, qf_solver);
			if (solver) api.solver_dec_ref(ctx, solver);
			api.del_context(ctx);
		}
	}

	void add_assert(z3::Ast a) {
		if (a) {
			pending_asserts.push_back(a);
		}
	}

	void add_global_axiom(z3::Ast a) {
		if (a) {
			global_axioms.push_back(a);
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
						add_global_axiom(api.mk_eq(ctx, papp, fields[i]));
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
			bool any_pruned = false;
			for (size_t i = 0; i < def->fields.size(); i++) {
				if (prune && (used_set == nullptr || used_set->count(def->fields[i].name) == 0)) {
					any_pruned = true;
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
			if (prune && any_pruned && opaque_rest_structs.count(t.name) > 0) {
				info.has_opaque_rest = true;
				field_syms.push_back(mk_sym(t.name + "::__opaque_rest"));
				field_sorts.push_back(api.mk_bv_sort(ctx, 64));
				info.field_names.push_back("__opaque_rest");
				info.field_types.push_back(Type::make_bv(64, false));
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
					if (tag_e) add_global_axiom(api.mk_eq(ctx, tag_e, mk_bv_u64(0, 32)));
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

	bool declare_env_var(const std::string &name, const Type &t, bool emit_wf_to_pending = true) {
		if (var_asts.count(name) > 0) {
			return true;
		}
		z3::Ast v = mk_scalarized_var(name, t, 0, false);
		if (!v || check_z3_err()) return false;
		var_asts[name] = v;
		var_types[name] = t;
		size_t prev_p = pending_asserts.size();
		assert_type_wellformedness(v, t, 0);
		std::vector<z3::Ast> wf;
		for (size_t i = prev_p; i < pending_asserts.size(); i++) {
			wf.push_back(pending_asserts[i]);
		}
		if (!emit_wf_to_pending) {
			pending_asserts.resize(prev_p);
		}
		var_wf_asserts[name] = std::move(wf);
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
					if (mw >= 64 && e->args[1]->kind != EX_BV_LIT) {
						z3::Ast z = mk_bv_u64(0, mw);
						z3::Ast one = mk_bv_u64(1, mw);
						z3::Ast b_nz = api.mk_not(ctx, api.mk_eq(ctx, b, z));
						z3::Ast c_zero[2] = {api.mk_eq(ctx, a, z), b_nz};
						z3::Ast c_self[2] = {api.mk_eq(ctx, a, b), b_nz};
						res = api.mk_ite(ctx, api.mk_eq(ctx, b, one), a, res);
						res = api.mk_ite(ctx, api.mk_and(ctx, 2, c_self), one, res);
						res = api.mk_ite(ctx, api.mk_and(ctx, 2, c_zero), z, res);
					}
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
					if (mw >= 64 && e->args[1]->kind != EX_BV_LIT) {
						z3::Ast z = mk_bv_u64(0, mw);
						z3::Ast one = mk_bv_u64(1, mw);
						z3::Ast b_nz = api.mk_not(ctx, api.mk_eq(ctx, b, z));
						z3::Ast c_zero[2] = {api.mk_eq(ctx, a, z), b_nz};
						z3::Ast c_self[2] = {api.mk_eq(ctx, a, b), b_nz};
						res = api.mk_ite(ctx, api.mk_eq(ctx, b, one), a, res);
						res = api.mk_ite(ctx, api.mk_and(ctx, 2, c_self), one, res);
						res = api.mk_ite(ctx, api.mk_and(ctx, 2, c_zero), z, res);
					}
				}
				break;
			case BOP_UREM:
				if (rhs_is_pow2 && pow2_k < 64 && pow2_k < mw) {
					res = pow2_k == 0 ? mk_bv_u64(0, mw) : api.mk_bvand(ctx, a, mk_bv_u64((uint64_t(1) << pow2_k) - 1, mw));
				} else {
					res = api.mk_bvurem(ctx, a, b);
					if (mw >= 64 && e->args[1]->kind != EX_BV_LIT) {
						z3::Ast z = mk_bv_u64(0, mw);
						z3::Ast one = mk_bv_u64(1, mw);
						z3::Ast b_nz = api.mk_not(ctx, api.mk_eq(ctx, b, z));
						z3::Ast triv[3] = {api.mk_eq(ctx, a, z), api.mk_eq(ctx, a, b), api.mk_eq(ctx, b, one)};
						z3::Ast conds[2] = {api.mk_or(ctx, 3, triv), b_nz};
						res = api.mk_ite(ctx, api.mk_and(ctx, 2, conds), z, res);
					}
				}
				break;
			case BOP_SREM:
				if (rhs_is_pow2 && pow2_k < 64 && pow2_k + 1 < mw) {
					if (pow2_k == 0) {
						res = mk_bv_u64(0, mw);
					} else {
						z3::Ast mask = mk_bv_u64((uint64_t(1) << pow2_k) - 1, mw);
						z3::Ast zero = mk_bv_u64(0, mw);
						z3::Ast pos_r = api.mk_bvand(ctx, a, mask);
						z3::Ast neg_r = api.mk_bvneg(ctx, api.mk_bvand(ctx, api.mk_bvneg(ctx, a), mask));
						res = api.mk_ite(ctx, api.mk_bvslt(ctx, a, zero), neg_r, pos_r);
					}
				} else {
					res = api.mk_bvsrem(ctx, a, b);
					if (mw >= 64 && e->args[1]->kind != EX_BV_LIT) {
						z3::Ast z = mk_bv_u64(0, mw);
						z3::Ast one = mk_bv_u64(1, mw);
						z3::Ast b_nz = api.mk_not(ctx, api.mk_eq(ctx, b, z));
						z3::Ast triv[3] = {api.mk_eq(ctx, a, z), api.mk_eq(ctx, a, b), api.mk_eq(ctx, b, one)};
						z3::Ast conds[2] = {api.mk_or(ctx, 3, triv), b_nz};
						res = api.mk_ite(ctx, api.mk_and(ctx, 2, conds), z, res);
					}
				}
				break;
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

		std::vector<z3::Ast> arg_asts;
		std::vector<z3::Sort> arg_sorts;
		for (size_t i = 0; i < e->args.size(); i++) {
			z3::Ast av = encode_expr(e->args[i]);
			if (!av) return nullptr;
			arg_asts.push_back(av);
			arg_sorts.push_back(api.get_sort(ctx, av));
		}

		if (encoding_fuel_body && callee == encoding_fuel_fn && encoding_fuel_decl && encoding_fuel_k) {
			std::vector<z3::Ast> fargs;
			fargs.reserve(arg_asts.size() + 1);
			fargs.push_back(encoding_fuel_k);
			for (size_t i = 0; i < arg_asts.size(); i++) {
				z3::Ast av = arg_asts[i];
				if (fn && i < fn->params.size()) {
					z3::Sort ps = encode_sort(fn->params[i].type);
					if (ps && api.get_sort(ctx, av) != ps) {
						av = encode_cast(av, e->args[i]->type, fn->params[i].type);
					}
				}
				fargs.push_back(av);
			}
			return api.mk_app(ctx, encoding_fuel_decl, (unsigned)fargs.size(), fargs.data());
		}

		bool is_opaque_hidden = fn && fn->is_opaque && vc_revealed_funcs.count(callee) == 0;
		bool is_rec = fn && is_recursive_spec(fn);

		bool active = false;
		for (size_t i = 0; i < inline_stack.size(); i++) {
			if (inline_stack[i] == callee) {
				active = true;
				break;
			}
		}

		if (fn && fn->spec_body && !is_opaque_hidden && !is_rec && !active &&
		    inline_stack.size() < 16 && arg_asts.size() == fn->params.size()) {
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

		std::vector<z3::Sort> canon_arg_sorts = arg_sorts;
		std::vector<z3::Ast> canon_arg_asts = arg_asts;
		if (fn && fn->params.size() == arg_asts.size()) {
			for (size_t i = 0; i < fn->params.size(); i++) {
				z3::Sort ps = encode_sort(fn->params[i].type);
				if (ps) {
					canon_arg_sorts[i] = ps;
					if (api.get_sort(ctx, canon_arg_asts[i]) != ps) {
						canon_arg_asts[i] = encode_cast(canon_arg_asts[i], e->args[i]->type, fn->params[i].type);
						if (!canon_arg_asts[i]) return nullptr;
					}
				}
			}
		}

		std::string uf_key = callee + "(";
		for (size_t i = 0; i < canon_arg_sorts.size(); i++) {
			if (i > 0) uf_key += ",";
			uf_key += (fn && i < fn->params.size()) ? make_type_key(fn->params[i].type) : make_type_key(e->args[i]->type);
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
				(unsigned)canon_arg_sorts.size(),
				canon_arg_sorts.empty() ? nullptr : canon_arg_sorts.data(),
				ret_s
			);
			if (!decl || check_z3_err()) return nullptr;
			uf_cache[uf_key] = decl;
		}

		if (fn && fn->spec_body && !is_opaque_hidden && is_rec && !fn->decreases.empty() && fn->fuel > 0 &&
		    !fn->params.empty() && fn->params.size() == canon_arg_sorts.size() && ensure_fuel_sort()) {
			z3::FuncDecl fdecl = nullptr;
			std::unordered_map<std::string, z3::FuncDecl>::iterator fit = fuel_uf_cache.find(uf_key);
			if (fit != fuel_uf_cache.end()) {
				fdecl = fit->second;
			} else {
				std::vector<z3::Sort> fsorts;
				fsorts.reserve(canon_arg_sorts.size() + 1);
				fsorts.push_back(fuel_sort);
				for (size_t i = 0; i < canon_arg_sorts.size(); i++) fsorts.push_back(canon_arg_sorts[i]);
				z3::Sort ret_s = encode_sort(e->type);
				if (!ret_s) return nullptr;
				fdecl = api.mk_func_decl(ctx, mk_sym(callee + "$fuel"), (unsigned)fsorts.size(), fsorts.data(), ret_s);
				if (!fdecl || check_z3_err()) return nullptr;
				fuel_uf_cache[uf_key] = fdecl;
			}

			if (fuel_axioms_emitted.count(uf_key) == 0) {
				fuel_axioms_emitted.insert(uf_key);
				z3::Ast kv = api.mk_fresh_const(ctx, "k", fuel_sort);
				std::vector<z3::App> bound_apps;
				std::vector<z3::Ast> param_asts;
				std::unordered_map<std::string, z3::Ast> frame;
				bound_apps.push_back(api.to_app(ctx, kv));
				for (size_t i = 0; i < fn->params.size(); i++) {
					z3::Ast bv = api.mk_fresh_const(ctx, fn->params[i].name.c_str(), canon_arg_sorts[i]);
					param_asts.push_back(bv);
					bound_apps.push_back(api.to_app(ctx, bv));
					frame[fn->params[i].name] = bv;
				}
				z3::Ast sk = api.mk_app(ctx, fuel_succ, 1, &kv);
				std::vector<z3::Ast> lhs_b_args;
				lhs_b_args.reserve(param_asts.size() + 1);
				lhs_b_args.push_back(sk);
				for (size_t i = 0; i < param_asts.size(); i++) lhs_b_args.push_back(param_asts[i]);
				z3::Ast lhs_b = api.mk_app(ctx, fdecl, (unsigned)lhs_b_args.size(), lhs_b_args.data());

				bool prev_efb = encoding_fuel_body;
				std::string prev_efn = encoding_fuel_fn;
				z3::Ast prev_efk = encoding_fuel_k;
				z3::FuncDecl prev_efd = encoding_fuel_decl;
				encoding_fuel_body = true;
				encoding_fuel_fn = callee;
				encoding_fuel_k = kv;
				encoding_fuel_decl = fdecl;
				scopes.push_back(std::move(frame));
				quant_depth++;
				z3::Ast body_ast = encode_expr(fn->spec_body);
				quant_depth--;
				scopes.pop_back();
				encoding_fuel_body = prev_efb;
				encoding_fuel_fn = prev_efn;
				encoding_fuel_k = prev_efk;
				encoding_fuel_decl = prev_efd;

				if (body_ast && !has_error && !g_smt_err_slot.has_error) {
					z3::Sort ret_s = encode_sort(e->type);
					if (ret_s && api.get_sort(ctx, body_ast) != ret_s && fn->spec_body->type.kind != TY_UNIT) {
						body_ast = encode_cast(body_ast, fn->spec_body->type, e->type);
					}
					z3::Ast eq_b = api.mk_eq(ctx, lhs_b, body_ast);
					z3::Ast pat_b = api.mk_pattern ? api.mk_pattern(ctx, 1, &lhs_b) : nullptr;
					z3::Ast qb = api.mk_forall_const(ctx, 0, (unsigned)bound_apps.size(), bound_apps.data(), pat_b ? 1 : 0, pat_b ? &pat_b : nullptr, eq_b);
					add_global_axiom(qb);

					std::vector<z3::Ast> lhs_c_args;
					lhs_c_args.reserve(param_asts.size() + 1);
					lhs_c_args.push_back(kv);
					for (size_t i = 0; i < param_asts.size(); i++) lhs_c_args.push_back(param_asts[i]);
					z3::Ast lhs_c = api.mk_app(ctx, fdecl, (unsigned)lhs_c_args.size(), lhs_c_args.data());
					z3::Ast rhs_c = api.mk_app(ctx, decl, (unsigned)param_asts.size(), param_asts.data());
					z3::Ast eq_c = api.mk_eq(ctx, lhs_c, rhs_c);
					z3::Ast pat_c = api.mk_pattern ? api.mk_pattern(ctx, 1, &lhs_c) : nullptr;
					z3::Ast qc = api.mk_forall_const(ctx, 0, (unsigned)bound_apps.size(), bound_apps.data(), pat_c ? 1 : 0, pat_c ? &pat_c : nullptr, eq_c);
					add_global_axiom(qc);
				} else if (!g_smt_err_slot.has_error) {
					has_error = false;
					error_msg.clear();
				}
			}

			z3::Ast call_uf = api.mk_app(ctx, decl, (unsigned)canon_arg_asts.size(), canon_arg_asts.data());
			if (quant_depth == 0 && fn->fuel > 0) {
				z3::Ast fn_fuel = mk_fuel_n(fn->fuel);
				if (fn_fuel) {
					std::vector<z3::Ast> gargs;
					gargs.reserve(canon_arg_asts.size() + 1);
					gargs.push_back(fn_fuel);
					for (size_t i = 0; i < canon_arg_asts.size(); i++) gargs.push_back(canon_arg_asts[i]);
					z3::Ast call_fuel = api.mk_app(ctx, fdecl, (unsigned)gargs.size(), gargs.data());
					add_assert(api.mk_eq(ctx, call_uf, call_fuel));
				}
			}
			return call_uf;
		}

		if (fn && fn->spec_body && !is_opaque_hidden && !is_rec && quant_depth == 0 && uf_axioms_emitted.count(uf_key) == 0 &&
		    !fn->params.empty() && fn->params.size() == canon_arg_sorts.size()) {
			uf_axioms_emitted.insert(uf_key);
			std::vector<z3::App> bound_apps;
			std::vector<z3::Ast> bound_asts;
			std::unordered_map<std::string, z3::Ast> frame;
			bool ok = true;
			for (size_t i = 0; i < fn->params.size(); i++) {
				z3::Sort ps = encode_sort(fn->params[i].type);
				if (!ps || ps != canon_arg_sorts[i]) {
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
					z3::Ast pat = api.mk_pattern ? api.mk_pattern(ctx, 1, &lhs) : nullptr;
					z3::Ast q = api.mk_forall_const(ctx, 0, (unsigned)bound_apps.size(), bound_apps.data(), pat ? 1 : 0, pat ? &pat : nullptr, eq);
					add_global_axiom(q);
				} else if (!g_smt_err_slot.has_error) {
					has_error = false;
					error_msg.clear();
				}
			}
		}

		return api.mk_app(ctx, decl, (unsigned)canon_arg_asts.size(), canon_arg_asts.empty() ? nullptr : canon_arg_asts.data());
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
			std::vector<z3::Ast> patterns;
			if (body_ast && api.mk_pattern) {
				if (!e->triggers.empty()) {
					for (size_t ti = 0; ti < e->triggers.size(); ti++) {
						std::vector<z3::Ast> terms;
						for (size_t tj = 0; tj < e->triggers[ti].size(); tj++) {
							z3::Ast ta = encode_expr(e->triggers[ti][tj]);
							if (ta) terms.push_back(ta);
						}
						if (!terms.empty()) {
							z3::Pattern pat = api.mk_pattern(ctx, (unsigned)terms.size(), terms.data());
							if (pat) patterns.push_back((z3::Ast)pat);
						}
					}
				} else if (quant_depth == 1 && (e->binder.size() < 2 || e->binder[0] != '_' || e->binder[1] != '_') && !expr_has_nested_quant(body_e)) {
					std::vector<z3::Ast> auto_terms;
					collect_safe_auto_triggers(body_ast, bvar, &auto_terms);
					for (size_t ti = 0; ti < auto_terms.size(); ti++) {
						z3::Pattern pat = api.mk_pattern(ctx, 1, &auto_terms[ti]);
						if (pat) patterns.push_back((z3::Ast)pat);
					}
				}
			}
			quant_depth--;
			scopes.pop_back();
			if (!body_ast) return nullptr;

			if (is_forall) {
				z3::Ast full = api.mk_implies(ctx, in_range, body_ast);
				return api.mk_forall_const(ctx, 0, 1, &bapp, (unsigned)patterns.size(), patterns.empty() ? nullptr : patterns.data(), full);
			}
			z3::Ast both[2] = {in_range, body_ast};
			return api.mk_exists_const(ctx, 0, 1, &bapp, (unsigned)patterns.size(), patterns.empty() ? nullptr : patterns.data(), api.mk_and(ctx, 2, both));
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
		std::vector<z3::Ast> patterns;
		if (body_ast && api.mk_pattern) {
			if (!e->triggers.empty()) {
				for (size_t ti = 0; ti < e->triggers.size(); ti++) {
					std::vector<z3::Ast> terms;
					for (size_t tj = 0; tj < e->triggers[ti].size(); tj++) {
						z3::Ast ta = encode_expr(e->triggers[ti][tj]);
						if (ta) terms.push_back(ta);
					}
					if (!terms.empty()) {
						z3::Pattern pat = api.mk_pattern(ctx, (unsigned)terms.size(), terms.data());
						if (pat) patterns.push_back((z3::Ast)pat);
					}
				}
			} else if (quant_depth == 1 && (e->binder.size() < 2 || e->binder[0] != '_' || e->binder[1] != '_') && !expr_has_nested_quant(e->args[0])) {
				std::vector<z3::Ast> auto_terms;
				collect_safe_auto_triggers(body_ast, bvar, &auto_terms);
				for (size_t ti = 0; ti < auto_terms.size(); ti++) {
					z3::Pattern pat = api.mk_pattern(ctx, 1, &auto_terms[ti]);
					if (pat) patterns.push_back((z3::Ast)pat);
				}
			}
		}
		quant_depth--;
		scopes.pop_back();
		if (!body_ast) return nullptr;

		if (is_forall) {
			return api.mk_forall_const(ctx, 0, 1, &bapp, (unsigned)patterns.size(), patterns.empty() ? nullptr : patterns.data(), body_ast);
		}
		return api.mk_exists_const(ctx, 0, 1, &bapp, (unsigned)patterns.size(), patterns.empty() ? nullptr : patterns.data(), body_ast);
	}

	bool encode_negated_goal(const ExprPtr &g, std::vector<z3::Ast> *out_asserts) {
		if (!g) {
			fail("null goal expression in SMT encoding");
			return false;
		}
		if (g->kind == EX_BINARY && g->bop == BOP_IMPLIES && g->args.size() == 2) {
			z3::Ast ant = encode_expr(g->args[0]);
			if (!ant || check_z3_err()) return false;
			out_asserts->push_back(ant);
			return encode_negated_goal(g->args[1], out_asserts);
		}
		if (g->kind == EX_FORALL) {
			if (g->is_range_quant && g->args.size() >= 3) {
				int64_t lo_val = 0, hi_val = 0;
				bool small_const = extract_const_int64(g->args[0], &lo_val) && extract_const_int64(g->args[1], &hi_val) &&
					(!g->range_inclusive || hi_val < INT64_MAX);
				if (small_const) {
					int64_t end_excl = g->range_inclusive ? (hi_val + 1) : hi_val;
					if (end_excl <= lo_val || (uint64_t)(end_excl - lo_val) <= 64) {
						z3::Ast ga = encode_expr(g);
						if (!ga || check_z3_err()) return false;
						out_asserts->push_back(api.mk_not(ctx, ga));
						return true;
					}
				}
				z3::Ast lo_ast = encode_expr(g->args[0]);
				z3::Ast hi_ast = encode_expr(g->args[1]);
				if (!lo_ast || !hi_ast || check_z3_err()) return false;
				Type bt = g->binder_type.kind == TY_UNIT ? g->args[0]->type : g->binder_type;
				z3::Sort bs = encode_sort(bt);
				if (!bs || check_z3_err()) return false;
				z3::Ast sk = api.mk_fresh_const(ctx, g->binder.c_str(), bs);
				if (!sk || check_z3_err()) return false;
				z3::Ast ge_lo = nullptr;
				z3::Ast cmp_hi = nullptr;
				if (bt.kind == TY_MATH_INT) {
					if (is_bv_like_kind(g->args[0]->type.kind)) lo_ast = api.mk_bv2int(ctx, lo_ast, bv_like_signed(prog, g->args[0]->type));
					if (is_bv_like_kind(g->args[1]->type.kind)) hi_ast = api.mk_bv2int(ctx, hi_ast, bv_like_signed(prog, g->args[1]->type));
					ge_lo = api.mk_ge(ctx, sk, lo_ast);
					cmp_hi = g->range_inclusive ? api.mk_le(ctx, sk, hi_ast) : api.mk_lt(ctx, sk, hi_ast);
				} else {
					uint32_t bw = api.get_bv_sort_size(ctx, bs);
					lo_ast = coerce_bv_width(lo_ast, api.get_bv_sort_size(ctx, api.get_sort(ctx, lo_ast)), bw, bv_like_signed(prog, g->args[0]->type));
					hi_ast = coerce_bv_width(hi_ast, api.get_bv_sort_size(ctx, api.get_sort(ctx, hi_ast)), bw, bv_like_signed(prog, g->args[1]->type));
					if (!lo_ast || !hi_ast) return false;
					bool is_s = bv_like_signed(prog, bt);
					ge_lo = is_s ? api.mk_bvsge(ctx, sk, lo_ast) : api.mk_bvuge(ctx, sk, lo_ast);
					cmp_hi = g->range_inclusive
						? (is_s ? api.mk_bvsle(ctx, sk, hi_ast) : api.mk_bvule(ctx, sk, hi_ast))
						: (is_s ? api.mk_bvslt(ctx, sk, hi_ast) : api.mk_bvult(ctx, sk, hi_ast));
				}
				out_asserts->push_back(ge_lo);
				out_asserts->push_back(cmp_hi);
				std::unordered_map<std::string, z3::Ast> frame;
				frame[g->binder] = sk;
				scopes.push_back(std::move(frame));
				bool ok = encode_negated_goal(g->args[2], out_asserts);
				scopes.pop_back();
				return ok;
			}
			if (!g->is_range_quant && !g->args.empty()) {
				z3::Sort bs = encode_sort(g->binder_type);
				if (!bs || check_z3_err()) return false;
				z3::Ast sk = api.mk_fresh_const(ctx, g->binder.c_str(), bs);
				if (!sk || check_z3_err()) return false;
				size_t prev_p = pending_asserts.size();
				assert_type_wellformedness(sk, g->binder_type, 0);
				for (size_t i = prev_p; i < pending_asserts.size(); i++) {
					out_asserts->push_back(pending_asserts[i]);
				}
				pending_asserts.resize(prev_p);
				std::unordered_map<std::string, z3::Ast> frame;
				frame[g->binder] = sk;
				scopes.push_back(std::move(frame));
				bool ok = encode_negated_goal(g->args[0], out_asserts);
				scopes.pop_back();
				return ok;
			}
		}
		z3::Ast ga = encode_expr(g);
		if (!ga || check_z3_err()) return false;
		out_asserts->push_back(api.mk_not(ctx, ga));
		return true;
	}

	z3::Ast encode_expr(const ExprPtr &e) {
		if (has_error) return nullptr;
		if (!e) {
			fail("null expression in SMT encoding");
			return nullptr;
		}
		bool can_cache = scopes.empty() && !in_old && quant_depth == 0 && e->kind != EX_ANY;
		if (can_cache) {
			std::unordered_map<const Expr *, z3::Ast>::const_iterator bit = base_expr_cache.find(e.get());
			if (bit != base_expr_cache.end()) {
				return bit->second;
			}
			if (in_vc_encode) {
				std::unordered_map<const Expr *, z3::Ast>::const_iterator cit = expr_cache.find(e.get());
				if (cit != expr_cache.end()) {
					return cit->second;
				}
			}
		}
		z3::Ast res = encode_expr_uncached(e);
		if (res && can_cache && !has_error) {
			if (in_vc_encode) {
				expr_cache[e.get()] = res;
			} else {
				base_expr_cache[e.get()] = res;
			}
		}
		return res;
	}

	z3::Ast encode_expr_uncached(const ExprPtr &e) {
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
					if (info.has_opaque_rest && i + 1 == info.field_names.size()) {
						fv = api.mk_fresh_const(ctx, "__opaque_rest_mk", api.mk_bv_sort(ctx, 64));
					} else {
						fv = mk_default_val(info.field_types[i]);
					}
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
			ExprPtr base_e = e->args[0];
			while (base_e && base_e->kind == EX_STRUCT_SET && base_e->args.size() == 2) {
				if (base_e->field_or_callee == e->field_or_callee) {
					return encode_expr(base_e->args[1]);
				}
				base_e = base_e->args[0];
			}
			TupleInfo info;
			if (!get_or_build_tuple(base_e->type, &info)) return nullptr;
			z3::Ast base = encode_expr(base_e);
			if (!base) return nullptr;
			for (size_t i = 0; i < info.field_names.size(); i++) {
				if (info.field_names[i] == e->field_or_callee) {
					return get_tuple_field(base, info, i);
				}
			}
			fail("unknown struct field '" + e->field_or_callee + "' in " + type_to_string(base_e->type));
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
					if (info.has_opaque_rest) {
						std::vector<z3::Ast> fields;
						fields.reserve(info.field_names.size());
						for (size_t i = 0; i + 1 < info.field_names.size(); i++) {
							fields.push_back(get_tuple_field(base, info, i));
						}
						fields.push_back(api.mk_fresh_const(ctx, "__opaque_rest_upd", api.mk_bv_sort(ctx, 64)));
						return mk_tuple_val(info, fields);
					}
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
			ExprPtr base_e = e->args[0];
			while (base_e && base_e->kind == EX_SLICE_SET && base_e->args.size() == 3) {
				base_e = base_e->args[0];
			}
			const Type &st = unwrap_ref(base_e->type);
			if (st.kind == TY_FIXED_ARRAY) {
				z3::Ast len64 = mk_bv_u64(st.array_len, 64);
				return encode_cast(len64, Type::make_bv(64, true), e->type);
			}
			TupleInfo info;
			if (!get_or_build_tuple(st, &info)) return nullptr;
			z3::Ast s = encode_expr(base_e);
			if (!s) return nullptr;
			z3::Ast len_ast = get_tuple_field(s, info, 0);
			return encode_cast(len_ast, Type::make_bv(64, true), e->type);
		}
		case EX_SLICE_CAP: {
			if (e->args.size() != 1) {
				fail("EX_SLICE_CAP requires 1 argument");
				return nullptr;
			}
			ExprPtr base_e = e->args[0];
			while (base_e && base_e->kind == EX_SLICE_SET && base_e->args.size() == 3) {
				base_e = base_e->args[0];
			}
			const Type &st = unwrap_ref(base_e->type);
			if (st.kind == TY_FIXED_ARRAY) {
				z3::Ast len64 = mk_bv_u64(st.array_len, 64);
				return encode_cast(len64, Type::make_bv(64, true), e->type);
			}
			TupleInfo info;
			if (!get_or_build_tuple(st, &info)) return nullptr;
			z3::Ast s = encode_expr(base_e);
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
				std::string sdisp = short_type_display_name(t.name);
				if (info.is_empty_unit) return sdisp + "{}";
				if (tup_it->second.size() == info.field_types.size()) {
					std::string out = sdisp + "{";
					size_t printed = 0;
					for (size_t i = 0; i < info.field_types.size(); i++) {
						if (info.has_opaque_rest && i + 1 == info.field_types.size()) continue;
						if (printed > 0) out += ", ";
						out += info.field_names[i] + " = " + format_model_val(model, tup_it->second[i], info.field_types[i], depth + 1);
						printed++;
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
			std::string sdisp = short_type_display_name(t.name);
			if (info.is_empty_unit) return sdisp + "{}";
			if (info.is_recursive) return sdisp + "{...}";
			std::string out = sdisp + "{";
			size_t printed = 0;
			for (size_t i = 0; i < info.projs.size(); i++) {
				if (info.has_opaque_rest && i + 1 == info.projs.size()) continue;
				if (printed > 0) out += ", ";
				z3::Ast fv = api.mk_app(ctx, info.projs[i], 1, &val);
				out += info.field_names[i] + " = " + format_model_val(model, fv, info.field_types[i], depth + 1);
				printed++;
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
		auto base_user_name = [](const std::string &n) -> std::string {
			size_t h = n.find('#');
			return h == std::string::npos ? n : n.substr(0, h);
		};
		auto is_internal_name = [](const std::string &n) -> bool {
			if (n.empty()) return true;
			if (n[0] == '_') return true;
			if (n.find("$is_nil") != std::string::npos) return true;
			return false;
		};
		auto format_var_with_ptr_nil = [&](const std::string &name, z3::Ast ast, const Type &ty) -> std::string {
			if (ty.kind == TY_REF) {
				std::string nil_key = base_user_name(name) + "$is_nil";
				std::unordered_map<std::string, z3::Ast>::const_iterator nit = var_asts.find(nil_key);
				if (nit != var_asts.end()) {
					z3::Ast nv = nullptr;
					if (api.model_eval(ctx, model, nit->second, true, &nv) && nv && api.get_bool_value(ctx, nv) == z3::L_TRUE) {
						return "nil";
					}
				}
				return "&" + format_model_val(model, ast, unwrap_ref(ty), 0);
			}
			return format_model_val(model, ast, ty, 0);
		};

		std::vector<CounterexampleBinding> all_raw;
		std::vector<CounterexampleBinding> clean;
		std::unordered_map<std::string, size_t> clean_last_idx;
		std::unordered_set<std::string> seen;

		auto consider = [&](const std::string &name, const Type &ty) {
			if (seen.count(name) > 0) return;
			std::unordered_map<std::string, z3::Ast>::const_iterator it = var_asts.find(name);
			if (it == var_asts.end()) return;
			seen.insert(name);
			std::string fval = format_var_with_ptr_nil(name, it->second, ty);
			CounterexampleBinding raw_b;
			raw_b.name = name;
			raw_b.type = ty;
			raw_b.formatted_value = fval;
			all_raw.push_back(raw_b);

			if (is_internal_name(name)) return;
			std::string base = base_user_name(name);
			if (is_internal_name(base)) return;
			bool is_ssa = (name.find('#') != std::string::npos);
			std::string disp = is_ssa ? (base + "'") : base;
			std::unordered_map<std::string, size_t>::iterator cit = clean_last_idx.find(disp);
			if (cit != clean_last_idx.end()) {
				clean[cit->second].formatted_value = fval;
			} else {
				CounterexampleBinding cb;
				cb.name = disp;
				cb.type = ty;
				cb.formatted_value = fval;
				clean_last_idx[disp] = clean.size();
				clean.push_back(std::move(cb));
			}
		};

		for (size_t i = 0; i < vc.env.size(); i++) {
			consider(vc.env[i].first, vc.env[i].second);
		}
		for (size_t i = 0; i < vc.obligation.tracked_vars.size(); i++) {
			const std::string &name = vc.obligation.tracked_vars[i];
			std::unordered_map<std::string, Type>::const_iterator tit = var_types.find(name);
			if (tit != var_types.end()) consider(name, tit->second);
		}

		if (!clean.empty()) {
			*out = std::move(clean);
		} else {
			*out = std::move(all_raw);
		}
	}
};

struct AstTheoryProfile {
	bool has_quant;
	bool has_array;
	bool has_non_bv;
	bool has_general_sort;
	bool has_uf;
	int bool_sk;
	int bv_sk;
	int arr_sk;
	int int_sk;
	int uninterp_sk;
	int app_ak;
	int uninterp_dk;
	std::unordered_set<z3::Ast> visited;

	AstTheoryProfile()
		: has_quant(false), has_array(false), has_non_bv(false), has_general_sort(false), has_uf(false),
		  bool_sk(-1), bv_sk(-1), arr_sk(-1), int_sk(-1), uninterp_sk(-1), app_ak(-1), uninterp_dk(-1) {}
};

static void classify_sort_rec(const z3::Api &api, z3::Context ctx, z3::Sort s, AstTheoryProfile *prof, int depth) {
	if (!s || depth > 8) {
		prof->has_non_bv = true;
		prof->has_general_sort = true;
		return;
	}
	int sk = api.get_sort_kind(ctx, s);
	if (sk == prof->bool_sk || sk == prof->bv_sk) {
		return;
	}
	if (sk == prof->int_sk || sk == prof->uninterp_sk) {
		prof->has_general_sort = true;
		prof->has_non_bv = true;
		return;
	}
	if (sk == prof->arr_sk) {
		prof->has_array = true;
		if (!api.get_array_sort_domain || !api.get_array_sort_range) {
			prof->has_non_bv = true;
			prof->has_general_sort = true;
			return;
		}
		z3::Sort dom = api.get_array_sort_domain(ctx, s);
		z3::Sort rng = api.get_array_sort_range(ctx, s);
		int dom_sk = dom ? api.get_sort_kind(ctx, dom) : -1;
		int rng_sk = rng ? api.get_sort_kind(ctx, rng) : -1;
		if (dom_sk != prof->bv_sk) {
			prof->has_general_sort = true;
		}
		if (rng_sk == prof->int_sk || rng_sk == prof->uninterp_sk || rng_sk == prof->arr_sk) {
			prof->has_general_sort = true;
		}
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

static void apply_solver_params(
	const z3::Api &z3api,
	z3::Context ctx,
	z3::Solver solver,
	const SmtOptions &opts,
	bool limit_qi,
	bool set_ematching,
	bool enable_ematching
) {
	z3::Params p = z3api.mk_params(ctx);
	if (!p) return;
	z3api.params_inc_ref(ctx, p);
	if (opts.rlimit > 0) {
		z3api.params_set_uint(ctx, p, z3api.mk_string_symbol(ctx, "rlimit"), opts.rlimit);
	}
	if (opts.timeout_ms > 0) {
		z3api.params_set_uint(ctx, p, z3api.mk_string_symbol(ctx, "timeout"), opts.timeout_ms);
	}
	if (limit_qi) {
		z3api.params_set_uint(ctx, p, z3api.mk_string_symbol(ctx, "smt.qi.max_instances"), 500);
	}
	if (set_ematching && z3api.params_set_bool) {
		z3api.params_set_bool(ctx, p, z3api.mk_string_symbol(ctx, "smt.ematching"), enable_ematching);
	}
	z3api.solver_set_params(ctx, solver, p);
	z3api.params_dec_ref(ctx, p);
}

static void scan_vir_theory_type(const Program &prog, const Type &t_in, bool *has_array, bool *has_general, std::unordered_set<std::string> *vis) {
	const Type &t = unwrap_ref(t_in);
	switch (t.kind) {
	case TY_BOOL:
	case TY_BV:
	case TY_ENUM:
	case TY_BIT_SET:
	case TY_UNIT:
		return;
	case TY_SLICE:
	case TY_DYN_ARRAY:
	case TY_FIXED_ARRAY:
		*has_array = true;
		if (t.elem) scan_vir_theory_type(prog, *t.elem, has_array, has_general, vis);
		return;
	case TY_STRUCT: {
		std::string key = "S:" + t.name;
		if (!vis->insert(key).second) {
			*has_general = true;
			return;
		}
		const StructDef *sd = prog.find_struct(t.name);
		if (!sd) {
			*has_general = true;
			return;
		}
		for (size_t i = 0; i < sd->fields.size(); i++) {
			scan_vir_theory_type(prog, sd->fields[i].type, has_array, has_general, vis);
		}
		vis->erase(key);
		return;
	}
	case TY_UNION: {
		std::string key = "U:" + t.name;
		if (!vis->insert(key).second) {
			*has_general = true;
			return;
		}
		const UnionDef *ud = prog.find_union(t.name);
		if (!ud) {
			*has_general = true;
			return;
		}
		for (size_t i = 0; i < ud->variants.size(); i++) {
			scan_vir_theory_type(prog, ud->variants[i], has_array, has_general, vis);
		}
		vis->erase(key);
		return;
	}
	case TY_MAP:
	case TY_MATH_INT:
	case TY_FLOAT:
	case TY_REF:
		*has_general = true;
		return;
	}
}

static void scan_vir_theory_expr(const Program &prog, const ExprPtr &root, bool *has_array, bool *has_general, std::unordered_set<const Expr *> *vis) {
	if (!root) return;
	std::vector<const Expr *> stack;
	stack.push_back(root.get());
	std::unordered_set<std::string> tvis;
	while (!stack.empty()) {
		const Expr *e = stack.back();
		stack.pop_back();
		if (!e || !vis->insert(e).second) continue;
		scan_vir_theory_type(prog, e->type, has_array, has_general, &tvis);
		if (*has_general) return;
		switch (e->kind) {
		case EX_FORALL:
		case EX_EXISTS:
		case EX_INT_LIT:
		case EX_MATH_INT:
		case EX_MAP_MK:
		case EX_MAP_LEN:
		case EX_MAP_HAS:
		case EX_MAP_GET:
		case EX_MAP_SET:
		case EX_MAP_DEL:
		case EX_SLICE_SUB:
		case EX_SPEC_CALL:
			*has_general = true;
			return;
		case EX_SLICE_LEN:
		case EX_SLICE_GET:
		case EX_SLICE_SET:
		case EX_SLICE_MK:
		case EX_SLICE_CAP:
			*has_array = true;
			break;
		default:
			break;
		}
		for (size_t i = 0; i < e->args.size(); i++) {
			if (e->args[i]) stack.push_back(e->args[i].get());
		}
	}
}

} // namespace smt_z3_impl

static void collect_expr_vars(const ExprPtr &root, std::unordered_set<std::string> *out, std::unordered_set<const Expr *> *vis) {
	if (!root) return;
	std::vector<const Expr *> stack;
	stack.push_back(root.get());
	while (!stack.empty()) {
		const Expr *e = stack.back();
		stack.pop_back();
		if (!e || !vis->insert(e).second) continue;
		if (e->kind == EX_VAR) {
			out->insert(e->name);
			out->insert("old_" + e->name);
		}
		for (size_t i = 0; i < e->args.size(); i++) {
			if (e->args[i]) stack.push_back(e->args[i].get());
		}
	}
}

static void smt_check_vc_chunk(
	const z3::Api &z3api,
	const Program &prog,
	const std::vector<VC> &vcs,
	size_t chunk_start,
	size_t chunk_end,
	const SmtOptions &opts,
	uint32_t dump_base_index,
	std::vector<CheckResult> *out
) {
	smt_z3_impl::ErrorSlotScope err_scope(&z3api);
	smt_z3_impl::SmtEncoder enc(z3api, prog);
	if (!enc.init()) {
		for (size_t k = chunk_start; k < chunk_end; k++) {
			CheckResult &res = (*out)[k];
			res.obligation = vcs[k].obligation;
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
		}
		return;
	}
	for (size_t i = 0; i < vcs[chunk_start].revealed_funcs.size(); i++) {
		enc.vc_revealed_funcs.insert(vcs[chunk_start].revealed_funcs[i]);
	}

	{
		enc.use_field_pruning = true;
		std::unordered_map<const Expr *, int> vis;
		for (size_t k = chunk_start; k < chunk_end; k++) {
			for (size_t i = 0; i < vcs[k].assumptions.size(); i++) {
				enc.analyze_expr_rec(vcs[k].assumptions[i], 1, &vis);
			}
			enc.analyze_expr_rec(vcs[k].goal, -1, &vis);
		}
	}

	size_t common_prefix = vcs[chunk_start].assumptions.size();
	for (size_t k = chunk_start + 1; k < chunk_end && common_prefix > 0; k++) {
		size_t lim = vcs[k].assumptions.size() < common_prefix ? vcs[k].assumptions.size() : common_prefix;
		size_t match = 0;
		while (match < lim && vcs[chunk_start].assumptions[match].get() == vcs[k].assumptions[match].get()) {
			match++;
		}
		common_prefix = match;
	}

	std::unordered_map<std::string, Type> env_type_map;
	for (size_t k = chunk_start; k < chunk_end; k++) {
		for (size_t i = 0; i < vcs[k].env.size(); i++) {
			if (env_type_map.find(vcs[k].env[i].first) == env_type_map.end()) {
				env_type_map[vcs[k].env[i].first] = vcs[k].env[i].second;
			}
		}
	}

	std::unordered_set<std::string> base_vars;
	{
		std::unordered_set<const Expr *> vis;
		for (size_t i = 0; i < common_prefix; i++) {
			collect_expr_vars(vcs[chunk_start].assumptions[i], &base_vars, &vis);
		}
	}

	for (std::unordered_set<std::string>::const_iterator it = base_vars.begin(); it != base_vars.end(); ++it) {
		std::unordered_map<std::string, Type>::const_iterator tit = env_type_map.find(*it);
		if (tit == env_type_map.end()) continue;
		if (!enc.declare_env_var(tit->first, tit->second, true)) {
			for (size_t m = chunk_start; m < chunk_end; m++) {
				CheckResult &res = (*out)[m];
				res.obligation = vcs[m].obligation;
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
			}
			return;
		}
	}

	bool base_unsat = false;
	for (size_t i = 0; i < common_prefix; i++) {
		z3::Ast a = enc.encode_expr(vcs[chunk_start].assumptions[i]);
		if (!a || enc.check_z3_err()) {
			for (size_t m = chunk_start; m < chunk_end; m++) {
				CheckResult &res = (*out)[m];
				res.obligation = vcs[m].obligation;
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
			}
			return;
		}
		enc.add_assert(a);
	}

	std::vector<z3::Ast> base_asserts;
	base_asserts.reserve(enc.pending_asserts.size());
	for (size_t i = 0; i < enc.pending_asserts.size(); i++) {
		z3::Ast sa = z3api.simplify ? z3api.simplify(enc.ctx, enc.pending_asserts[i]) : enc.pending_asserts[i];
		if (!sa || enc.check_z3_err()) {
			for (size_t m = chunk_start; m < chunk_end; m++) {
				CheckResult &res = (*out)[m];
				res.obligation = vcs[m].obligation;
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
			}
			return;
		}
		int bv = z3api.get_bool_value(enc.ctx, sa);
		if (bv == z3::L_TRUE) continue;
		if (bv == z3::L_FALSE) {
			base_unsat = true;
			break;
		}
		base_asserts.push_back(sa);
	}
	enc.pending_asserts.clear();

	if (base_unsat) {
		for (size_t k = chunk_start; k < chunk_end; k++) {
			(*out)[k].obligation = vcs[k].obligation;
			(*out)[k].status = CHECK_PROVED;
		}
		return;
	}

	smt_z3_impl::AstTheoryProfile base_prof;
	z3::Sort bool_s = z3api.mk_bool_sort(enc.ctx);
	z3::Sort bv1_s = z3api.mk_bv_sort(enc.ctx, 1);
	z3::Sort arr_s = z3api.mk_array_sort(enc.ctx, bv1_s, bv1_s);
	z3::Sort int_s = z3api.mk_int_sort(enc.ctx);
	z3::Sort uninterp_s = z3api.mk_uninterpreted_sort(enc.ctx, enc.mk_sym("__uninterp_probe"));
	z3::Ast probe = z3api.mk_fresh_const(enc.ctx, "__logic_probe", bool_s);
	base_prof.bool_sk = z3api.get_sort_kind(enc.ctx, bool_s);
	base_prof.bv_sk = z3api.get_sort_kind(enc.ctx, bv1_s);
	base_prof.arr_sk = z3api.get_sort_kind(enc.ctx, arr_s);
	base_prof.int_sk = z3api.get_sort_kind(enc.ctx, int_s);
	base_prof.uninterp_sk = z3api.get_sort_kind(enc.ctx, uninterp_s);
	base_prof.app_ak = z3api.get_ast_kind(enc.ctx, probe);
	base_prof.uninterp_dk = z3api.get_decl_kind(enc.ctx, z3api.get_app_decl(enc.ctx, z3api.to_app(enc.ctx, probe)));

	int and_dk = -1;
	int sleq_dk = -1;
	int uleq_dk = -1;
	{
		z3::Ast p_bv = z3api.mk_fresh_const(enc.ctx, "__p_bv", bv1_s);
		z3::Ast p_b = z3api.mk_fresh_const(enc.ctx, "__p_b", bool_s);
		z3::Ast pa[2] = {p_b, p_b};
		z3::Ast a_ast = z3api.mk_and(enc.ctx, 2, pa);
		z3::Ast s_ast = z3api.mk_bvsle(enc.ctx, p_bv, p_bv);
		z3::Ast u_ast = z3api.mk_bvule(enc.ctx, p_bv, p_bv);
		if (a_ast) and_dk = z3api.get_decl_kind(enc.ctx, z3api.get_app_decl(enc.ctx, z3api.to_app(enc.ctx, a_ast)));
		if (s_ast) sleq_dk = z3api.get_decl_kind(enc.ctx, z3api.get_app_decl(enc.ctx, z3api.to_app(enc.ctx, s_ast)));
		if (u_ast) uleq_dk = z3api.get_decl_kind(enc.ctx, z3api.get_app_decl(enc.ctx, z3api.to_app(enc.ctx, u_ast)));
	}
	auto assert_antisym_eqs = [&](z3::Solver sv, const std::vector<z3::Ast> *v1, const std::vector<z3::Ast> *v2) {
		std::vector<z3::Ast> work;
		if (v1) work.insert(work.end(), v1->begin(), v1->end());
		if (v2) work.insert(work.end(), v2->begin(), v2->end());
		struct PairHash {
			size_t operator()(const std::pair<z3::Ast, z3::Ast> &p) const {
				size_t h1 = std::hash<const void *>()(p.first);
				size_t h2 = std::hash<const void *>()(p.second);
				return h1 ^ (h2 + 0x9e3779b9U + (h1 << 6) + (h1 >> 2));
			}
		};
		std::unordered_set<std::pair<z3::Ast, z3::Ast>, PairHash> seen_s;
		std::unordered_set<std::pair<z3::Ast, z3::Ast>, PairHash> seen_u;
		while (!work.empty()) {
			z3::Ast cur = work.back();
			work.pop_back();
			if (!cur || z3api.get_ast_kind(enc.ctx, cur) != base_prof.app_ak) continue;
			z3::App app = z3api.to_app(enc.ctx, cur);
			z3::FuncDecl d = z3api.get_app_decl(enc.ctx, app);
			int dk = z3api.get_decl_kind(enc.ctx, d);
			unsigned nargs = z3api.get_app_num_args(enc.ctx, app);
			if (dk == and_dk) {
				for (unsigned i = 0; i < nargs; i++) {
					work.push_back(z3api.get_app_arg(enc.ctx, app, i));
				}
			} else if ((dk == sleq_dk || dk == uleq_dk) && nargs == 2) {
				z3::Ast lhs = z3api.get_app_arg(enc.ctx, app, 0);
				z3::Ast rhs = z3api.get_app_arg(enc.ctx, app, 1);
				if (lhs == rhs) continue;
				std::unordered_set<std::pair<z3::Ast, z3::Ast>, PairHash> &tbl = (dk == sleq_dk) ? seen_s : seen_u;
				if (tbl.count(std::make_pair(rhs, lhs)) > 0) {
					z3api.solver_assert(enc.ctx, sv, z3api.mk_eq(enc.ctx, lhs, rhs));
				} else {
					tbl.insert(std::make_pair(lhs, rhs));
				}
			}
		}
	};

	auto ast_has_quant = [&](z3::Ast a, bool *out_array, bool *out_non_bv, bool *out_general_sort, bool *out_uf) -> bool {
		smt_z3_impl::AstTheoryProfile p;
		p.bool_sk = base_prof.bool_sk;
		p.bv_sk = base_prof.bv_sk;
		p.arr_sk = base_prof.arr_sk;
		p.int_sk = base_prof.int_sk;
		p.uninterp_sk = base_prof.uninterp_sk;
		p.app_ak = base_prof.app_ak;
		p.uninterp_dk = base_prof.uninterp_dk;
		smt_z3_impl::classify_ast_rec(z3api, enc.ctx, a, &p);
		if (out_array && p.has_array) *out_array = true;
		if (out_non_bv && p.has_non_bv) *out_non_bv = true;
		if (out_general_sort && p.has_general_sort) *out_general_sort = true;
		if (out_uf && p.has_uf) *out_uf = true;
		return p.has_quant;
	};

	std::vector<z3::Ast> base_qf_asserts;
	std::vector<z3::Ast> base_bv_asserts;
	std::vector<z3::Ast> base_quant_asserts;
	std::vector<z3::Ast> chunk_global_qf_axioms;
	std::vector<z3::Ast> chunk_global_bv_axioms;
	std::vector<z3::Ast> chunk_global_quant_axioms;
	bool base_qf_has_array = false;
	bool base_qf_has_non_bv = false;
	bool base_qf_has_int = false;
	bool base_qf_has_uf = false;
	bool global_qf_has_array = false;
	bool global_qf_has_non_bv = false;
	bool global_qf_has_int = false;
	bool global_qf_has_uf = false;
	auto ingest_global_axiom = [&](z3::Ast raw) -> bool {
		z3::Ast sa = z3api.simplify ? z3api.simplify(enc.ctx, raw) : raw;
		if (!sa || enc.check_z3_err()) return false;
		int bv = z3api.get_bool_value(enc.ctx, sa);
		if (bv == z3::L_TRUE) return true;
		if (bv == z3::L_FALSE) {
			base_unsat = true;
			return true;
		}
		bool ha = false, hnb = false, hint = false, huf = false;
		if (ast_has_quant(sa, &ha, &hnb, &hint, &huf)) {
			chunk_global_quant_axioms.push_back(sa);
			base_prof.has_quant = true;
		} else {
			chunk_global_qf_axioms.push_back(sa);
			if (!ha && !hnb && !hint && !huf) {
				chunk_global_bv_axioms.push_back(sa);
			}
			if (ha) global_qf_has_array = true;
			if (hnb) global_qf_has_non_bv = true;
			if (hint) global_qf_has_int = true;
			if (huf) global_qf_has_uf = true;
		}
		return true;
	};
	for (size_t i = 0; i < base_asserts.size(); i++) {
		bool ha = false, hnb = false, hint = false, huf = false;
		if (ast_has_quant(base_asserts[i], &ha, &hnb, &hint, &huf)) {
			base_quant_asserts.push_back(base_asserts[i]);
			base_prof.has_quant = true;
		} else {
			base_qf_asserts.push_back(base_asserts[i]);
			if (!ha && !hnb && !hint && !huf) {
				base_bv_asserts.push_back(base_asserts[i]);
			}
			if (ha) base_qf_has_array = true;
			if (hnb) base_qf_has_non_bv = true;
			if (hint) base_qf_has_int = true;
			if (huf) base_qf_has_uf = true;
		}
	}
	for (size_t i = 0; i < enc.global_axioms.size(); i++) {
		if (!ingest_global_axiom(enc.global_axioms[i])) {
			for (size_t m = chunk_start; m < chunk_end; m++) {
				CheckResult &res = (*out)[m];
				res.obligation = vcs[m].obligation;
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
			}
			return;
		}
	}
	enc.global_axioms.clear();
	if (base_unsat) {
		for (size_t k = chunk_start; k < chunk_end; k++) {
			(*out)[k].obligation = vcs[k].obligation;
			(*out)[k].status = CHECK_PROVED;
		}
		return;
	}

	struct FreshSolver {
		const z3::Api *api;
		z3::Context    ctx;
		z3::Solver     s;
		FreshSolver(const z3::Api *a, z3::Context c, z3::Solver sv) : api(a), ctx(c), s(sv) {
			if (s) api->solver_inc_ref(ctx, s);
		}
		~FreshSolver() {
			if (s) api->solver_dec_ref(ctx, s);
		}
	};

	struct TacticRef {
		const z3::Api *api;
		z3::Context    ctx;
		z3::Tactic     t;
		TacticRef(const z3::Api *a, z3::Context c, z3::Tactic tac) : api(a), ctx(c), t(tac) {
			if (t && api->tactic_inc_ref) api->tactic_inc_ref(ctx, t);
		}
		~TacticRef() {
			if (t && api->tactic_dec_ref) api->tactic_dec_ref(ctx, t);
		}
	};

	z3::Tactic qfbv_tactic_raw = nullptr;
	if (z3api.mk_tactic && z3api.tactic_inc_ref && z3api.tactic_dec_ref &&
	    z3api.tactic_and_then && z3api.mk_solver_from_tactic) {
		TacticRef t_simp(&z3api, enc.ctx, z3api.mk_tactic(enc.ctx, "simplify"));
		TacticRef t_prop(&z3api, enc.ctx, z3api.mk_tactic(enc.ctx, "propagate-values"));
		TacticRef t_eqs (&z3api, enc.ctx, z3api.mk_tactic(enc.ctx, "solve-eqs"));
		TacticRef t_bb  (&z3api, enc.ctx, z3api.mk_tactic(enc.ctx, "bit-blast"));
		TacticRef t_sat (&z3api, enc.ctx, z3api.mk_tactic(enc.ctx, "sat"));
		if (t_simp.t && t_prop.t && t_eqs.t && t_bb.t && t_sat.t) {
			TacticRef t1(&z3api, enc.ctx, z3api.tactic_and_then(enc.ctx, t_simp.t, t_prop.t));
			TacticRef t2(&z3api, enc.ctx, t1.t ? z3api.tactic_and_then(enc.ctx, t1.t, t_eqs.t) : nullptr);
			TacticRef t3(&z3api, enc.ctx, t2.t ? z3api.tactic_and_then(enc.ctx, t2.t, t_bb.t) : nullptr);
			if (t3.t) {
				qfbv_tactic_raw = z3api.tactic_and_then(enc.ctx, t3.t, t_sat.t);
			}
		}
	}
	TacticRef qfbv_tactic(&z3api, enc.ctx, qfbv_tactic_raw);

	auto make_qf_solver = [&](bool need_array, bool need_non_bv, bool need_general_sort, bool need_uf, bool prefer_bitblast = false) -> z3::Solver {
		z3::Solver sv = nullptr;
		if (!need_general_sort && !need_non_bv && !need_uf) {
			if (!need_array && prefer_bitblast && qfbv_tactic.t && z3api.mk_solver_from_tactic) {
				sv = z3api.mk_solver_from_tactic(enc.ctx, qfbv_tactic.t);
			}
			if (!sv && z3api.mk_solver_for_logic) {
				const char *lname = need_array ? "QF_ABV" : "QF_BV";
				sv = z3api.mk_solver_for_logic(enc.ctx, enc.mk_sym(lname));
			}
		}
		if (!sv) {
			sv = z3api.mk_solver(enc.ctx);
		}
		return sv;
	};

	std::unordered_map<const Expr *, std::vector<std::string>> expr_vars_cache;
	auto get_expr_vars = [&](const ExprPtr &ex) -> const std::vector<std::string> & {
		std::unordered_map<const Expr *, std::vector<std::string>>::iterator it = expr_vars_cache.find(ex.get());
		if (it != expr_vars_cache.end()) {
			return it->second;
		}
		std::unordered_set<std::string> vs;
		std::unordered_set<const Expr *> vis;
		collect_expr_vars(ex, &vs, &vis);
		std::vector<std::string> vec(vs.begin(), vs.end());
		return expr_vars_cache.emplace(ex.get(), std::move(vec)).first->second;
	};

	struct HeavyNlChecker {
		std::unordered_map<const Expr *, bool> cache;
		static bool is_const_bv(const ExprPtr &ex) {
			return ex && (ex->kind == EX_BV_LIT || ex->kind == EX_INT_LIT || ex->kind == EX_LEN_CONST);
		}
		static bool is_pow2_const_bv(const ExprPtr &ex) {
			if (!ex || ex->kind != EX_BV_LIT) return false;
			return ex->bv_val.hi == 0 && ex->bv_val.lo != 0 && (ex->bv_val.lo & (ex->bv_val.lo - 1ULL)) == 0;
		}
		bool check(const ExprPtr &ex) {
			if (!ex) return false;
			std::unordered_map<const Expr *, bool>::const_iterator it = cache.find(ex.get());
			if (it != cache.end()) return it->second;
			bool res = false;
			if (ex->kind == EX_BINARY && ex->args.size() == 2) {
				if (ex->bop == BOP_UDIV || ex->bop == BOP_SDIV || ex->bop == BOP_UREM || ex->bop == BOP_SREM) {
					if (!is_pow2_const_bv(ex->args[1])) res = true;
				} else if (ex->bop == BOP_MUL) {
					if (!is_const_bv(ex->args[0]) && !is_const_bv(ex->args[1])) res = true;
				}
			} else if (ex->kind == EX_NO_OVERFLOW && ex->args.size() == 2) {
				if (ex->ovf_op == OVF_MUL && !is_const_bv(ex->args[0]) && !is_const_bv(ex->args[1])) res = true;
			}
			if (!res) {
				for (size_t i = 0; i < ex->args.size(); i++) {
					if (check(ex->args[i])) {
						res = true;
						break;
					}
				}
			}
			cache[ex.get()] = res;
			return res;
		}
	};
	HeavyNlChecker nl_checker;
	auto has_heavy_nl = [&](const ExprPtr &ex) -> bool {
		return nl_checker.check(ex);
	};

	enc.in_vc_encode = true;
	for (size_t k = chunk_start; k < chunk_end; k++) {
		std::chrono::steady_clock::time_point t0 = std::chrono::steady_clock::now();
		const VC &vc = vcs[k];
		CheckResult &res = (*out)[k];
		res.obligation = vc.obligation;

		enc.has_error = false;
		enc.error_msg.clear();
		smt_z3_impl::g_smt_err_slot.has_error = false;
		smt_z3_impl::g_smt_err_slot.msg[0] = '\0';
		enc.pending_asserts.clear();
		enc.expr_cache.clear();

		// Stage 1: Monotonic cone-of-influence (COI) + nonlinear-assumption pruning.
		// Dropping irrelevant or nonlinear assumptions is strictly sound (monotonicity): if UNSAT, full VC is UNSAT.
		bool goal_has_nl = has_heavy_nl(vc.goal);
		bool any_assume_nl = false;
		if (!goal_has_nl) {
			for (size_t i = 0; i < vc.assumptions.size(); i++) {
				if (has_heavy_nl(vc.assumptions[i])) {
					any_assume_nl = true;
					break;
				}
			}
		}
		bool goal_is_univ_bv = (vc.goal && vc.goal->kind == EX_FORALL && !goal_has_nl && !any_assume_nl && vc.assumptions.size() <= 32);
		if ((vc.assumptions.size() > 48 || any_assume_nl) && opts.dump_smt_dir.empty()) {
			std::unordered_set<std::string> rel_vars;
			{
				const std::vector<std::string> &gv = get_expr_vars(vc.goal);
				for (size_t i = 0; i < gv.size(); i++) rel_vars.insert(gv[i]);
			}
			std::vector<bool> sel(vc.assumptions.size(), false);
			size_t sel_count = 0;
			size_t skipped_nl = 0;
			size_t max_worth = any_assume_nl ? vc.assumptions.size() : (vc.assumptions.size() * 3) / 4;
			int max_passes = any_assume_nl ? 4 : 3;
			for (int pass = 0; pass < max_passes && sel_count < max_worth; pass++) {
				bool changed = false;
				for (size_t ri = vc.assumptions.size(); ri > 0; ri--) {
					size_t i = ri - 1;
					if (sel[i]) continue;
					if (!goal_has_nl && has_heavy_nl(vc.assumptions[i])) {
						skipped_nl++;
						continue;
					}
					const std::vector<std::string> &av = get_expr_vars(vc.assumptions[i]);
					bool hit = false;
					for (size_t j = 0; j < av.size(); j++) {
						if (rel_vars.count(av[j]) > 0) {
							hit = true;
							break;
						}
					}
					if (hit) {
						sel[i] = true;
						sel_count++;
						changed = true;
						for (size_t j = 0; j < av.size(); j++) rel_vars.insert(av[j]);
						if (sel_count >= max_worth) break;
					}
				}
				if (!changed) break;
			}
			if (sel_count > 0 && (skipped_nl > 0 || sel_count < max_worth)) {
				std::vector<z3::Ast> s1_qf;
				std::vector<z3::Ast> s1_bv;
				std::vector<z3::Ast> s1_quant;
				bool s1_arr = global_qf_has_array;
				bool s1_nbv = global_qf_has_non_bv;
				bool s1_int = global_qf_has_int;
				bool s1_uf = global_qf_has_uf;
				bool s1_goal_quant = false;
				bool s1_goal_pure_bv = true;
				bool s1_trivial = false;
				bool s1_err = false;
				auto push_s1 = [&](z3::Ast a, bool is_g) -> bool {
					z3::Ast sa = z3api.simplify ? z3api.simplify(enc.ctx, a) : a;
					if (!sa || enc.check_z3_err()) { s1_err = true; return false; }
					int bv = z3api.get_bool_value(enc.ctx, sa);
					if (bv == z3::L_TRUE) return true;
					if (bv == z3::L_FALSE) { s1_trivial = true; return true; }
					bool ha = false, hnb = false, hint = false, huf = false;
					if (ast_has_quant(sa, &ha, &hnb, &hint, &huf)) {
						s1_quant.push_back(sa);
						if (is_g) {
							s1_goal_quant = true;
							s1_goal_pure_bv = false;
						}
					} else {
						s1_qf.push_back(sa);
						if (!ha && !hnb && !hint && !huf) {
							s1_bv.push_back(sa);
						} else if (is_g) {
							s1_goal_pure_bv = false;
						}
						if (ha) s1_arr = true;
						if (hnb) s1_nbv = true;
						if (hint) s1_int = true;
						if (huf) s1_uf = true;
					}
					return true;
				};
				for (std::unordered_set<std::string>::const_iterator vit = rel_vars.begin(); vit != rel_vars.end(); ++vit) {
					std::unordered_map<std::string, Type>::const_iterator tit = env_type_map.find(*vit);
					if (tit == env_type_map.end()) continue;
					if (!enc.declare_env_var(tit->first, tit->second, false)) { s1_err = true; break; }
					std::unordered_map<std::string, std::vector<z3::Ast>>::const_iterator wfit = enc.var_wf_asserts.find(tit->first);
					if (wfit != enc.var_wf_asserts.end()) {
						for (size_t wi = 0; wi < wfit->second.size(); wi++) {
							if (!push_s1(wfit->second[wi], false) || s1_trivial) break;
						}
					}
					if (s1_err || s1_trivial) break;
				}
				if (!s1_err && !s1_trivial) {
					for (size_t i = 0; i < vc.assumptions.size(); i++) {
						if (!sel[i]) continue;
						z3::Ast a = enc.encode_expr(vc.assumptions[i]);
						if (!a || enc.check_z3_err()) { s1_err = true; break; }
						if (!push_s1(a, false) || s1_trivial) break;
					}
				}
				if (!s1_err && !s1_trivial) {
					std::vector<z3::Ast> s1_ng;
					if (!enc.encode_negated_goal(vc.goal, &s1_ng) || enc.check_z3_err()) {
						s1_err = true;
					} else {
						for (size_t i = 0; i < s1_ng.size(); i++) {
							if (!push_s1(s1_ng[i], true) || s1_trivial) break;
						}
					}
				}
				if (!s1_err && !s1_trivial) {
					for (size_t i = 0; i < enc.pending_asserts.size(); i++) {
						if (!push_s1(enc.pending_asserts[i], false) || s1_trivial) break;
					}
				}
				enc.pending_asserts.clear();
				for (size_t i = 0; i < enc.global_axioms.size(); i++) {
					if (!ingest_global_axiom(enc.global_axioms[i])) { s1_err = true; break; }
				}
				enc.global_axioms.clear();
				if (base_unsat) s1_trivial = true;
				if (!s1_err && s1_trivial) {
					res.status = CHECK_PROVED;
					res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
					continue;
				}
				if (!s1_err) {
					bool s1_proved = false;
					SmtOptions s1_opts = opts;
					if (s1_opts.rlimit > 1000000U) s1_opts.rlimit = 1000000U;
					if (s1_goal_pure_bv && (s1_arr || s1_nbv || s1_int || s1_uf || !s1_quant.empty()) && z3api.mk_solver_for_logic) {
						FreshSolver bvg(&z3api, enc.ctx, z3api.mk_solver_for_logic(enc.ctx, enc.mk_sym("QF_BV")));
						if (bvg.s) {
							for (size_t i = 0; i < chunk_global_bv_axioms.size(); i++) z3api.solver_assert(enc.ctx, bvg.s, chunk_global_bv_axioms[i]);
							for (size_t i = 0; i < s1_bv.size(); i++) z3api.solver_assert(enc.ctx, bvg.s, s1_bv[i]);
							assert_antisym_eqs(bvg.s, &s1_bv, nullptr);
							if (!enc.check_z3_err()) {
								smt_z3_impl::apply_solver_params(z3api, enc.ctx, bvg.s, s1_opts, false, false, true);
								if (z3api.solver_check(enc.ctx, bvg.s) == z3::L_FALSE && !enc.check_z3_err()) {
									s1_proved = true;
								}
							}
						}
					}
					if (!s1_proved && !s1_goal_quant) {
						bool q_arr = s1_arr || global_qf_has_array;
						bool q_nbv = s1_nbv || global_qf_has_non_bv;
						bool q_int = s1_int || global_qf_has_int;
						bool q_uf = s1_uf || global_qf_has_uf;
						FreshSolver qfg(&z3api, enc.ctx, make_qf_solver(q_arr, q_nbv, q_int, q_uf, goal_is_univ_bv));
						if (qfg.s) {
							for (size_t i = 0; i < chunk_global_qf_axioms.size(); i++) z3api.solver_assert(enc.ctx, qfg.s, chunk_global_qf_axioms[i]);
							for (size_t i = 0; i < s1_qf.size(); i++) z3api.solver_assert(enc.ctx, qfg.s, s1_qf[i]);
							assert_antisym_eqs(qfg.s, &s1_qf, nullptr);
							if (!enc.check_z3_err()) {
								smt_z3_impl::apply_solver_params(z3api, enc.ctx, qfg.s, s1_opts, false, false, true);
								if (z3api.solver_check(enc.ctx, qfg.s) == z3::L_FALSE && !enc.check_z3_err()) {
									s1_proved = true;
								}
							}
						}
					}
					if (!s1_proved && (!s1_quant.empty() || !chunk_global_quant_axioms.empty())) {
						FreshSolver gsg(&z3api, enc.ctx, z3api.mk_solver(enc.ctx));
						if (gsg.s) {
							for (size_t i = 0; i < chunk_global_qf_axioms.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, chunk_global_qf_axioms[i]);
							for (size_t i = 0; i < chunk_global_quant_axioms.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, chunk_global_quant_axioms[i]);
							for (size_t i = 0; i < s1_qf.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, s1_qf[i]);
							for (size_t i = 0; i < s1_quant.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, s1_quant[i]);
							assert_antisym_eqs(gsg.s, &s1_qf, nullptr);
							if (!enc.check_z3_err()) {
								smt_z3_impl::apply_solver_params(z3api, enc.ctx, gsg.s, s1_opts, enc.has_shifted_quant, true, true);
								if (z3api.solver_check(enc.ctx, gsg.s) == z3::L_FALSE && !enc.check_z3_err()) {
									s1_proved = true;
								}
							}
						}
					}
					if (s1_proved) {
						res.status = CHECK_PROVED;
						res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
						continue;
					}
				}
				enc.has_error = false;
				enc.error_msg.clear();
				smt_z3_impl::g_smt_err_slot.has_error = false;
				smt_z3_impl::g_smt_err_slot.msg[0] = '\0';
				enc.pending_asserts.clear();
				enc.expr_cache.clear();
			}
		}

		std::vector<z3::Ast> vc_qf_asserts;
		std::vector<z3::Ast> vc_bv_asserts;
		std::vector<z3::Ast> vc_quant_asserts;
		bool vc_qf_has_array = false;
		bool vc_qf_has_non_bv = false;
		bool vc_qf_has_int = false;
		bool vc_qf_has_uf = false;
		bool goal_has_quant = false;
		bool goal_is_pure_bv = true;
		bool trivial_proved = false;
		bool encode_err = false;

		auto push_vc_ast = [&](z3::Ast a, bool is_goal_part) -> bool {
			z3::Ast sa = z3api.simplify ? z3api.simplify(enc.ctx, a) : a;
			if (!sa || enc.check_z3_err()) {
				encode_err = true;
				return false;
			}
			int bv = z3api.get_bool_value(enc.ctx, sa);
			if (bv == z3::L_TRUE) return true;
			if (bv == z3::L_FALSE) {
				trivial_proved = true;
				return true;
			}
			bool ha = false, hnb = false, hint = false, huf = false;
			if (ast_has_quant(sa, &ha, &hnb, &hint, &huf)) {
				vc_quant_asserts.push_back(sa);
				if (is_goal_part) {
					goal_has_quant = true;
					goal_is_pure_bv = false;
				}
			} else {
				vc_qf_asserts.push_back(sa);
				if (!ha && !hnb && !hint && !huf) {
					vc_bv_asserts.push_back(sa);
				} else if (is_goal_part) {
					goal_is_pure_bv = false;
				}
				if (ha) vc_qf_has_array = true;
				if (hnb) vc_qf_has_non_bv = true;
				if (hint) vc_qf_has_int = true;
				if (huf) vc_qf_has_uf = true;
			}
			return true;
		};

		std::unordered_set<std::string> vc_vars;
		for (size_t i = common_prefix; i < vc.assumptions.size(); i++) {
			const std::vector<std::string> &av = get_expr_vars(vc.assumptions[i]);
			for (size_t j = 0; j < av.size(); j++) vc_vars.insert(av[j]);
		}
		{
			const std::vector<std::string> &gv = get_expr_vars(vc.goal);
			for (size_t j = 0; j < gv.size(); j++) vc_vars.insert(gv[j]);
		}
		for (std::unordered_set<std::string>::const_iterator vit = vc_vars.begin(); vit != vc_vars.end(); ++vit) {
			if (base_vars.count(*vit) > 0) continue;
			std::unordered_map<std::string, Type>::const_iterator tit = env_type_map.find(*vit);
			if (tit == env_type_map.end()) continue;
			if (!enc.declare_env_var(tit->first, tit->second, false)) {
				encode_err = true;
				break;
			}
			std::unordered_map<std::string, std::vector<z3::Ast>>::const_iterator wfit = enc.var_wf_asserts.find(tit->first);
			if (wfit != enc.var_wf_asserts.end()) {
				for (size_t wi = 0; wi < wfit->second.size(); wi++) {
					if (!push_vc_ast(wfit->second[wi], false) || trivial_proved) break;
				}
			}
			if (encode_err || trivial_proved) break;
		}

		if (!encode_err && !trivial_proved) {
			for (size_t i = common_prefix; i < vc.assumptions.size(); i++) {
				z3::Ast a = enc.encode_expr(vc.assumptions[i]);
				if (!a || enc.check_z3_err()) {
					encode_err = true;
					break;
				}
				if (!push_vc_ast(a, false) || trivial_proved) break;
			}
		}

		auto flush_pending_vc = [&]() -> bool {
			for (size_t i = 0; i < enc.pending_asserts.size(); i++) {
				if (!push_vc_ast(enc.pending_asserts[i], false)) return false;
				if (trivial_proved) break;
			}
			enc.pending_asserts.clear();
			for (size_t i = 0; i < enc.global_axioms.size(); i++) {
				if (!ingest_global_axiom(enc.global_axioms[i])) {
					encode_err = true;
					return false;
				}
			}
			enc.global_axioms.clear();
			if (base_unsat) trivial_proved = true;
			return true;
		};

		if (encode_err) {
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			enc.pending_asserts.clear();
			enc.global_axioms.clear();
			continue;
		}
		if (trivial_proved) {
			enc.pending_asserts.clear();
			enc.global_axioms.clear();
			res.status = CHECK_PROVED;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			continue;
		}

		std::vector<z3::Ast> neg_goal_parts;
		if (!enc.encode_negated_goal(vc.goal, &neg_goal_parts) || enc.check_z3_err()) {
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			enc.pending_asserts.clear();
			enc.global_axioms.clear();
			continue;
		}
		for (size_t i = 0; i < neg_goal_parts.size(); i++) {
			if (!push_vc_ast(neg_goal_parts[i], true) || trivial_proved) break;
		}
		if (!encode_err && !trivial_proved) {
			flush_pending_vc();
		}

		if (encode_err) {
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			enc.pending_asserts.clear();
			enc.global_axioms.clear();
			continue;
		}
		if (trivial_proved) {
			enc.pending_asserts.clear();
			enc.global_axioms.clear();
			res.status = CHECK_PROVED;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			continue;
		}

		bool eff_qf_has_array = base_qf_has_array || global_qf_has_array || vc_qf_has_array;
		bool eff_qf_has_non_bv = base_qf_has_non_bv || global_qf_has_non_bv || vc_qf_has_non_bv;
		bool eff_qf_has_int = base_qf_has_int || global_qf_has_int || vc_qf_has_int;
		bool eff_qf_has_uf = base_qf_has_uf || global_qf_has_uf || vc_qf_has_uf;
		bool has_quant_assumes = !base_quant_asserts.empty() || !chunk_global_quant_axioms.empty() || !vc_quant_asserts.empty();

		bool can_try_bv_proj = goal_is_pure_bv && (eff_qf_has_array || eff_qf_has_non_bv || eff_qf_has_int || eff_qf_has_uf || has_quant_assumes) && z3api.mk_solver_for_logic != nullptr;
		auto try_bv_projection = [&](uint32_t max_rl) -> bool {
			if (!can_try_bv_proj) return false;
			z3::Solver bv_sv = (goal_is_univ_bv && qfbv_tactic.t && z3api.mk_solver_from_tactic)
				? z3api.mk_solver_from_tactic(enc.ctx, qfbv_tactic.t)
				: z3api.mk_solver_for_logic(enc.ctx, enc.mk_sym("QF_BV"));
			FreshSolver bvg(&z3api, enc.ctx, bv_sv);
			if (!bvg.s) return false;
			for (size_t i = 0; i < base_bv_asserts.size(); i++) z3api.solver_assert(enc.ctx, bvg.s, base_bv_asserts[i]);
			for (size_t i = 0; i < chunk_global_bv_axioms.size(); i++) z3api.solver_assert(enc.ctx, bvg.s, chunk_global_bv_axioms[i]);
			for (size_t i = 0; i < vc_bv_asserts.size(); i++) z3api.solver_assert(enc.ctx, bvg.s, vc_bv_asserts[i]);
			assert_antisym_eqs(bvg.s, &base_bv_asserts, &vc_bv_asserts);
			bool proved = false;
			if (!enc.check_z3_err()) {
				SmtOptions bv_opts = opts;
				if (bv_opts.rlimit > max_rl) bv_opts.rlimit = max_rl;
				smt_z3_impl::apply_solver_params(z3api, enc.ctx, bvg.s, bv_opts, false, false, true);
				if (z3api.solver_check(enc.ctx, bvg.s) == z3::L_FALSE && !enc.check_z3_err()) {
					proved = true;
				}
			}
			enc.has_error = false;
			enc.error_msg.clear();
			smt_z3_impl::g_smt_err_slot.has_error = false;
			smt_z3_impl::g_smt_err_slot.msg[0] = '\0';
			return proved;
		};
		// For large non-BV VCs with pure-BV goals, try fast QF_BV projection first to avoid heavy datatype/array setup.
		bool tried_bv_proj = false;
		if (can_try_bv_proj && (base_qf_asserts.size() + vc_qf_asserts.size() > 64)) {
			tried_bv_proj = true;
			if (try_bv_projection(6000000U)) {
				res.status = CHECK_PROVED;
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				continue;
			}
		}

		if (!goal_has_quant) {
			FreshSolver qfg(&z3api, enc.ctx, make_qf_solver(eff_qf_has_array, eff_qf_has_non_bv, eff_qf_has_int, eff_qf_has_uf, goal_is_univ_bv));
			if (!qfg.s) {
				res.status = CHECK_ERROR;
				res.message = "Z3_mk_solver returned null";
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				continue;
			}
			for (size_t i = 0; i < base_qf_asserts.size(); i++) {
				z3api.solver_assert(enc.ctx, qfg.s, base_qf_asserts[i]);
			}
			for (size_t i = 0; i < chunk_global_qf_axioms.size(); i++) {
				z3api.solver_assert(enc.ctx, qfg.s, chunk_global_qf_axioms[i]);
			}
			for (size_t i = 0; i < vc_qf_asserts.size(); i++) {
				z3api.solver_assert(enc.ctx, qfg.s, vc_qf_asserts[i]);
			}
			assert_antisym_eqs(qfg.s, &base_qf_asserts, &vc_qf_asserts);
			if (enc.check_z3_err()) {
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				continue;
			}
			if (!opts.dump_smt_dir.empty() && !has_quant_assumes) {
				const char *s = z3api.solver_to_string(enc.ctx, qfg.s);
				if (s) {
					std::string content(s);
					content += "\n(check-sat)\n";
					std::string path = opts.dump_smt_dir + "/" +
						smt_z3_impl::sanitize_filename(vc.obligation.proc_name) + "_" +
						std::to_string(dump_base_index + (uint32_t)k) + ".smt2";
					std::string dump_err;
					if (!smt_z3_impl::write_text_file(path, content, &dump_err)) {
						res.status = CHECK_ERROR;
						res.message = dump_err;
						res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
						continue;
					}
				}
			}
			SmtOptions qf_opts = opts;
			if (has_quant_assumes && qf_opts.rlimit > 10000000U) {
				qf_opts.rlimit = 10000000U;
			}
			smt_z3_impl::apply_solver_params(z3api, enc.ctx, qfg.s, qf_opts, false, false, true);
			int qstatus = z3api.solver_check(enc.ctx, qfg.s);
			if (enc.check_z3_err()) {
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				continue;
			}
			if (qstatus == z3::L_FALSE) {
				res.status = CHECK_PROVED;
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				continue;
			}
			if (qstatus == z3::L_UNDEF && can_try_bv_proj && !tried_bv_proj) {
				tried_bv_proj = true;
				if (try_bv_projection(10000000U)) {
					res.status = CHECK_PROVED;
					res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
					continue;
				}
			}
			if (!has_quant_assumes) {
				if (qstatus == z3::L_TRUE) {
					res.status = CHECK_REFUTED;
					z3::Model model = z3api.solver_get_model(enc.ctx, qfg.s);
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
					const char *reason = z3api.solver_get_reason_unknown(enc.ctx, qfg.s);
					res.message = reason ? reason : "solver returned unknown";
				}
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				continue;
			}
		}

		auto run_general_check = [&](bool enable_em, bool limit_qi, bool do_dump, int *out_status, z3::Model *out_model, std::string *out_reason) -> bool {
			FreshSolver gsg(&z3api, enc.ctx, z3api.mk_solver(enc.ctx));
			if (!gsg.s) {
				enc.fail("Z3_mk_solver returned null");
				return false;
			}
			for (size_t i = 0; i < base_qf_asserts.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, base_qf_asserts[i]);
			for (size_t i = 0; i < chunk_global_qf_axioms.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, chunk_global_qf_axioms[i]);
			for (size_t i = 0; i < base_quant_asserts.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, base_quant_asserts[i]);
			for (size_t i = 0; i < chunk_global_quant_axioms.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, chunk_global_quant_axioms[i]);
			for (size_t i = 0; i < vc_qf_asserts.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, vc_qf_asserts[i]);
			for (size_t i = 0; i < vc_quant_asserts.size(); i++) z3api.solver_assert(enc.ctx, gsg.s, vc_quant_asserts[i]);
			assert_antisym_eqs(gsg.s, &base_qf_asserts, &vc_qf_asserts);
			if (enc.check_z3_err()) return false;
			if (do_dump && !opts.dump_smt_dir.empty()) {
				const char *s = z3api.solver_to_string(enc.ctx, gsg.s);
				if (s) {
					std::string content(s);
					content += "\n(check-sat)\n";
					std::string path = opts.dump_smt_dir + "/" +
						smt_z3_impl::sanitize_filename(vc.obligation.proc_name) + "_" +
						std::to_string(dump_base_index + (uint32_t)k) + ".smt2";
					std::string dump_err;
					if (!smt_z3_impl::write_text_file(path, content, &dump_err)) {
						enc.fail(dump_err);
						return false;
					}
				}
			}
			smt_z3_impl::apply_solver_params(z3api, enc.ctx, gsg.s, opts, limit_qi, true, enable_em);
			int st = z3api.solver_check(enc.ctx, gsg.s);
			if (enc.check_z3_err()) return false;
			*out_status = st;
			if (st == z3::L_TRUE && out_model) {
				z3::Model m = z3api.solver_get_model(enc.ctx, gsg.s);
				if (m) {
					z3api.model_inc_ref(enc.ctx, m);
					*out_model = m;
				}
			} else if (st != z3::L_FALSE && out_reason) {
				const char *reason = z3api.solver_get_reason_unknown(enc.ctx, gsg.s);
				*out_reason = reason ? reason : "solver returned unknown";
			}
			return true;
		};

		bool vc_has_quant = has_quant_assumes || goal_has_quant;
		bool limit_qi = enc.has_shifted_quant && vc_has_quant;
		int status = z3::L_UNDEF;
		z3::Model model = nullptr;
		std::string unk_reason;

		if (!run_general_check(true, limit_qi, true, &status, &model, &unk_reason)) {
			if (model) z3api.model_dec_ref(enc.ctx, model);
			res.status = CHECK_ERROR;
			res.message = enc.error_msg;
			res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
			continue;
		}

		if (status == z3::L_UNDEF && vc_has_quant && z3api.params_set_bool) {
			if (model) { z3api.model_dec_ref(enc.ctx, model); model = nullptr; }
			unk_reason.clear();
			if (!run_general_check(false, false, false, &status, &model, &unk_reason)) {
				if (model) z3api.model_dec_ref(enc.ctx, model);
				res.status = CHECK_ERROR;
				res.message = enc.error_msg;
				res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
				continue;
			}
		}

		if (status == z3::L_FALSE) {
			res.status = CHECK_PROVED;
		} else if (status == z3::L_TRUE) {
			res.status = CHECK_REFUTED;
			if (model) {
				enc.extract_counterexample(model, vc, &res.model);
			}
			if (enc.check_z3_err()) {
				res.message = enc.error_msg;
			}
		} else {
			res.status = CHECK_UNKNOWN;
			res.message = unk_reason.empty() ? "solver returned unknown" : unk_reason;
		}
		if (model) z3api.model_dec_ref(enc.ctx, model);

		res.elapsed_ms = smt_z3_impl::elapsed_ms_since(t0);
	}
}

void smt_check_func_vcs(
	const z3::Api &z3api,
	const Program &prog,
	const std::vector<VC> &vcs,
	const SmtOptions &opts,
	uint32_t dump_base_index,
	std::vector<CheckResult> *out
) {
	if (!out) return;
	out->clear();
	out->resize(vcs.size());
	if (vcs.empty()) return;

	if (!z3api.loaded) {
		for (size_t k = 0; k < vcs.size(); k++) {
			CheckResult &res = (*out)[k];
			res.obligation = vcs[k].obligation;
			res.status = CHECK_ERROR;
			res.message = z3api.load_error.empty() ? "Z3 library not loaded" : z3api.load_error;
		}
		return;
	}

	const size_t CHUNK_SIZE = 16;
	size_t start = 0;
	while (start < vcs.size()) {
		size_t end = start + 1;
		while (end < vcs.size() && (end - start) < CHUNK_SIZE &&
		       vcs[end].revealed_funcs == vcs[start].revealed_funcs) {
			end++;
		}
		smt_check_vc_chunk(z3api, prog, vcs, start, end, opts, dump_base_index, out);
		start = end;
	}
}

CheckResult smt_check_vc(
	const z3::Api &z3api,
	const Program &prog,
	const VC &vc,
	const SmtOptions &opts,
	uint32_t dump_index
) {
	std::vector<VC> single;
	single.push_back(vc);
	std::vector<CheckResult> results;
	smt_check_func_vcs(z3api, prog, single, opts, dump_index, &results);
	if (!results.empty()) {
		return results[0];
	}
	CheckResult res;
	res.obligation = vc.obligation;
	res.status = CHECK_ERROR;
	res.message = "smt_check_func_vcs returned empty result";
	return res;
}

} // namespace vir
} // namespace odin_verify
