#include "z3_dyn.hpp"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <vector>

#if defined(_WIN32)
#include <windows.h>
#else
#include <dlfcn.h>
#endif

namespace odin_verify {
namespace z3 {
namespace z3_dyn_impl {

static void *dyn_open(const char *path, std::string *err_out) {
#if defined(_WIN32)
	HMODULE mod = LoadLibraryA(path);
	if (!mod && err_out) {
		DWORD code = GetLastError();
		char buf[64];
		snprintf(buf, sizeof(buf), "LoadLibraryA error %lu", (unsigned long)code);
		*err_out = buf;
	}
	return (void *)mod;
#else
	dlerror();
	void *h = dlopen(path, RTLD_LAZY | RTLD_LOCAL);
	if (!h && err_out) {
		const char *msg = dlerror();
		*err_out = msg ? msg : "dlopen failed";
	}
	return h;
#endif
}

static void *dyn_sym(void *handle, const char *name) {
#if defined(_WIN32)
	return (void *)GetProcAddress((HMODULE)handle, name);
#else
	return dlsym(handle, name);
#endif
}

static void dyn_close(void *handle) {
	if (!handle) {
		return;
	}
#if defined(_WIN32)
	FreeLibrary((HMODULE)handle);
#else
	dlclose(handle);
#endif
}

template <typename FnPtr>
static bool bind_sym(void *handle, const char *sym_name, FnPtr *out, const std::string &lib_path, std::string *err_out) {
	void *raw = dyn_sym(handle, sym_name);
	if (!raw) {
		if (err_out) {
			*err_out = "missing Z3 symbol '" + std::string(sym_name) + "' in " + lib_path;
		}
		return false;
	}
	memcpy(out, &raw, sizeof(FnPtr));
	return true;
}

static bool bind_all_symbols(Api *api, void *handle, const std::string &lib_path, std::string *err_out) {
#define LOAD_Z3(field, sym) \
	do { \
		if (!bind_sym(handle, sym, &api->field, lib_path, err_out)) { \
			return false; \
		} \
	} while (0)

	LOAD_Z3(get_version, "Z3_get_version");
	LOAD_Z3(global_param_set, "Z3_global_param_set");
	LOAD_Z3(get_error_msg, "Z3_get_error_msg");
	LOAD_Z3(get_error_code, "Z3_get_error_code");
	LOAD_Z3(set_error_handler, "Z3_set_error_handler");

	LOAD_Z3(mk_config, "Z3_mk_config");
	LOAD_Z3(del_config, "Z3_del_config");
	LOAD_Z3(set_param_value, "Z3_set_param_value");
	LOAD_Z3(mk_context, "Z3_mk_context");
	LOAD_Z3(mk_context_rc, "Z3_mk_context_rc");
	LOAD_Z3(del_context, "Z3_del_context");
	LOAD_Z3(inc_ref, "Z3_inc_ref");
	LOAD_Z3(dec_ref, "Z3_dec_ref");

	LOAD_Z3(mk_int_symbol, "Z3_mk_int_symbol");
	LOAD_Z3(mk_string_symbol, "Z3_mk_string_symbol");

	LOAD_Z3(mk_bool_sort, "Z3_mk_bool_sort");
	LOAD_Z3(mk_bv_sort, "Z3_mk_bv_sort");
	LOAD_Z3(mk_int_sort, "Z3_mk_int_sort");
	LOAD_Z3(mk_array_sort, "Z3_mk_array_sort");
	LOAD_Z3(mk_uninterpreted_sort, "Z3_mk_uninterpreted_sort");
	LOAD_Z3(mk_tuple_sort, "Z3_mk_tuple_sort");
	LOAD_Z3(get_sort, "Z3_get_sort");
	LOAD_Z3(get_sort_kind, "Z3_get_sort_kind");
	LOAD_Z3(get_bv_sort_size, "Z3_get_bv_sort_size");
	LOAD_Z3(get_array_sort_domain, "Z3_get_array_sort_domain");
	LOAD_Z3(get_array_sort_range, "Z3_get_array_sort_range");

	LOAD_Z3(mk_func_decl, "Z3_mk_func_decl");
	LOAD_Z3(mk_app, "Z3_mk_app");
	LOAD_Z3(mk_const, "Z3_mk_const");
	LOAD_Z3(mk_fresh_const, "Z3_mk_fresh_const");
	LOAD_Z3(mk_bound, "Z3_mk_bound");

	LOAD_Z3(mk_true, "Z3_mk_true");
	LOAD_Z3(mk_false, "Z3_mk_false");
	LOAD_Z3(mk_not, "Z3_mk_not");
	LOAD_Z3(mk_and, "Z3_mk_and");
	LOAD_Z3(mk_or, "Z3_mk_or");
	LOAD_Z3(mk_xor, "Z3_mk_xor");
	LOAD_Z3(mk_implies, "Z3_mk_implies");
	LOAD_Z3(mk_iff, "Z3_mk_iff");
	LOAD_Z3(mk_eq, "Z3_mk_eq");
	LOAD_Z3(mk_distinct, "Z3_mk_distinct");
	LOAD_Z3(mk_ite, "Z3_mk_ite");

	LOAD_Z3(mk_numeral, "Z3_mk_numeral");
	LOAD_Z3(mk_int64, "Z3_mk_int64");
	LOAD_Z3(mk_unsigned_int64, "Z3_mk_unsigned_int64");

	LOAD_Z3(mk_add, "Z3_mk_add");
	LOAD_Z3(mk_sub, "Z3_mk_sub");
	LOAD_Z3(mk_mul, "Z3_mk_mul");
	LOAD_Z3(mk_unary_minus, "Z3_mk_unary_minus");
	LOAD_Z3(mk_div, "Z3_mk_div");
	LOAD_Z3(mk_mod, "Z3_mk_mod");
	LOAD_Z3(mk_lt, "Z3_mk_lt");
	LOAD_Z3(mk_le, "Z3_mk_le");
	LOAD_Z3(mk_gt, "Z3_mk_gt");
	LOAD_Z3(mk_ge, "Z3_mk_ge");

	LOAD_Z3(mk_bvnot, "Z3_mk_bvnot");
	LOAD_Z3(mk_bvredand, "Z3_mk_bvredand");
	LOAD_Z3(mk_bvredor, "Z3_mk_bvredor");
	LOAD_Z3(mk_bvand, "Z3_mk_bvand");
	LOAD_Z3(mk_bvor, "Z3_mk_bvor");
	LOAD_Z3(mk_bvxor, "Z3_mk_bvxor");
	LOAD_Z3(mk_bvneg, "Z3_mk_bvneg");
	LOAD_Z3(mk_bvadd, "Z3_mk_bvadd");
	LOAD_Z3(mk_bvsub, "Z3_mk_bvsub");
	LOAD_Z3(mk_bvmul, "Z3_mk_bvmul");
	LOAD_Z3(mk_bvudiv, "Z3_mk_bvudiv");
	LOAD_Z3(mk_bvsdiv, "Z3_mk_bvsdiv");
	LOAD_Z3(mk_bvurem, "Z3_mk_bvurem");
	LOAD_Z3(mk_bvsrem, "Z3_mk_bvsrem");
	LOAD_Z3(mk_bvult, "Z3_mk_bvult");
	LOAD_Z3(mk_bvule, "Z3_mk_bvule");
	LOAD_Z3(mk_bvugt, "Z3_mk_bvugt");
	LOAD_Z3(mk_bvuge, "Z3_mk_bvuge");
	LOAD_Z3(mk_bvslt, "Z3_mk_bvslt");
	LOAD_Z3(mk_bvsle, "Z3_mk_bvsle");
	LOAD_Z3(mk_bvsgt, "Z3_mk_bvsgt");
	LOAD_Z3(mk_bvsge, "Z3_mk_bvsge");
	LOAD_Z3(mk_concat, "Z3_mk_concat");
	LOAD_Z3(mk_extract, "Z3_mk_extract");
	LOAD_Z3(mk_sign_ext, "Z3_mk_sign_ext");
	LOAD_Z3(mk_zero_ext, "Z3_mk_zero_ext");
	LOAD_Z3(mk_bvshl, "Z3_mk_bvshl");
	LOAD_Z3(mk_bvlshr, "Z3_mk_bvlshr");
	LOAD_Z3(mk_bvashr, "Z3_mk_bvashr");
	LOAD_Z3(mk_bvadd_no_overflow, "Z3_mk_bvadd_no_overflow");
	LOAD_Z3(mk_bvadd_no_underflow, "Z3_mk_bvadd_no_underflow");
	LOAD_Z3(mk_bvsub_no_overflow, "Z3_mk_bvsub_no_overflow");
	LOAD_Z3(mk_bvsub_no_underflow, "Z3_mk_bvsub_no_underflow");
	LOAD_Z3(mk_bvmul_no_overflow, "Z3_mk_bvmul_no_overflow");
	LOAD_Z3(mk_bvmul_no_underflow, "Z3_mk_bvmul_no_underflow");
	LOAD_Z3(mk_bvsdiv_no_overflow, "Z3_mk_bvsdiv_no_overflow");
	LOAD_Z3(mk_bvneg_no_overflow, "Z3_mk_bvneg_no_overflow");
	LOAD_Z3(mk_bv2int, "Z3_mk_bv2int");
	LOAD_Z3(mk_int2bv, "Z3_mk_int2bv");

	LOAD_Z3(mk_select, "Z3_mk_select");
	LOAD_Z3(mk_store, "Z3_mk_store");
	LOAD_Z3(mk_const_array, "Z3_mk_const_array");

	LOAD_Z3(mk_forall_const, "Z3_mk_forall_const");
	LOAD_Z3(mk_exists_const, "Z3_mk_exists_const");
	LOAD_Z3(mk_pattern, "Z3_mk_pattern");

	LOAD_Z3(mk_tactic, "Z3_mk_tactic");
	LOAD_Z3(tactic_inc_ref, "Z3_tactic_inc_ref");
	LOAD_Z3(tactic_dec_ref, "Z3_tactic_dec_ref");
	LOAD_Z3(tactic_and_then, "Z3_tactic_and_then");
	LOAD_Z3(mk_solver_from_tactic, "Z3_mk_solver_from_tactic");

	LOAD_Z3(mk_solver, "Z3_mk_solver");
	LOAD_Z3(mk_solver_for_logic, "Z3_mk_solver_for_logic");
	LOAD_Z3(solver_inc_ref, "Z3_solver_inc_ref");
	LOAD_Z3(solver_dec_ref, "Z3_solver_dec_ref");
	LOAD_Z3(solver_push, "Z3_solver_push");
	LOAD_Z3(solver_pop, "Z3_solver_pop");
	LOAD_Z3(solver_reset, "Z3_solver_reset");
	LOAD_Z3(solver_assert, "Z3_solver_assert");
	LOAD_Z3(solver_check, "Z3_solver_check");
	LOAD_Z3(solver_get_model, "Z3_solver_get_model");
	LOAD_Z3(solver_get_reason_unknown, "Z3_solver_get_reason_unknown");
	LOAD_Z3(solver_to_string, "Z3_solver_to_string");
	LOAD_Z3(solver_set_params, "Z3_solver_set_params");

	LOAD_Z3(mk_params, "Z3_mk_params");
	LOAD_Z3(params_inc_ref, "Z3_params_inc_ref");
	LOAD_Z3(params_dec_ref, "Z3_params_dec_ref");
	LOAD_Z3(params_set_uint, "Z3_params_set_uint");
	LOAD_Z3(params_set_bool, "Z3_params_set_bool");

	LOAD_Z3(model_inc_ref, "Z3_model_inc_ref");
	LOAD_Z3(model_dec_ref, "Z3_model_dec_ref");
	LOAD_Z3(model_eval, "Z3_model_eval");
	LOAD_Z3(get_bool_value, "Z3_get_bool_value");
	LOAD_Z3(get_numeral_string, "Z3_get_numeral_string");
	LOAD_Z3(get_numeral_uint64, "Z3_get_numeral_uint64");
	LOAD_Z3(get_numeral_int64, "Z3_get_numeral_int64");
	LOAD_Z3(ast_to_string, "Z3_ast_to_string");
	LOAD_Z3(to_app, "Z3_to_app");
	LOAD_Z3(simplify, "Z3_simplify");
	LOAD_Z3(get_ast_kind, "Z3_get_ast_kind");
	LOAD_Z3(get_app_decl, "Z3_get_app_decl");
	LOAD_Z3(get_app_num_args, "Z3_get_app_num_args");
	LOAD_Z3(get_app_arg, "Z3_get_app_arg");
	LOAD_Z3(get_decl_kind, "Z3_get_decl_kind");

#undef LOAD_Z3
	return true;
}

static std::vector<std::string> build_search_candidates(const std::string &explicit_path) {
	std::vector<std::string> list;
	if (!explicit_path.empty()) {
		list.push_back(explicit_path);
		return list;
	}
	const char *env_path = getenv("ODIN_Z3_LIB");
	if (env_path && env_path[0] != '\0') {
		list.push_back(env_path);
	}
#if defined(_WIN32)
	list.push_back("libz3.dll");
	list.push_back("z3.dll");
#elif defined(__APPLE__)
	list.push_back("libz3.dylib");
	list.push_back("/opt/homebrew/lib/libz3.dylib");
	list.push_back("/usr/local/lib/libz3.dylib");
#else
	list.push_back("libz3.so.4");
	list.push_back("libz3.so");
	list.push_back("/usr/lib/libz3.so.4");
	list.push_back("/usr/lib/libz3.so");
	list.push_back("/usr/local/lib/libz3.so.4");
	list.push_back("/usr/lib/x86_64-linux-gnu/libz3.so.4");
	list.push_back("/usr/lib/aarch64-linux-gnu/libz3.so.4");
#endif
	return list;
}

static std::string format_z3_version(unsigned major, unsigned minor, unsigned build, unsigned rev) {
	char buf[64];
	snprintf(buf, sizeof(buf), "%u.%u.%u.%u", major, minor, build, rev);
	return std::string(buf);
}

} // namespace z3_dyn_impl

bool load_z3(Api *api, const std::string &explicit_path) {
	if (!api) {
		return false;
	}
	if (api->loaded) {
		if (explicit_path.empty() || api->loaded_path == explicit_path) {
			return true;
		}
		unload_z3(api);
	}
	*api = Api();

	std::vector<std::string> candidates = z3_dyn_impl::build_search_candidates(explicit_path);
	std::string last_err;
	std::string tried;

	for (size_t i = 0; i < candidates.size(); i++) {
		const std::string &cand = candidates[i];
		if (!tried.empty()) {
			tried += ", ";
		}
		tried += cand;

		std::string open_err;
		void *handle = z3_dyn_impl::dyn_open(cand.c_str(), &open_err);
		if (!handle) {
			last_err = open_err;
			continue;
		}

		std::string sym_err;
		if (!z3_dyn_impl::bind_all_symbols(api, handle, cand, &sym_err)) {
			z3_dyn_impl::dyn_close(handle);
			*api = Api();
			api->load_error = sym_err;
			return false;
		}

		unsigned maj = 0;
		unsigned min = 0;
		unsigned bld = 0;
		unsigned rev = 0;
		api->get_version(&maj, &min, &bld, &rev);

		api->handle = handle;
		api->loaded = true;
		api->loaded_path = cand;
		api->version_str = z3_dyn_impl::format_z3_version(maj, min, bld, rev);
		api->load_error.clear();
		return true;
	}

	api->load_error = "failed to load libz3 (tried: " + tried + ")";
	if (!last_err.empty()) {
		api->load_error += ": " + last_err;
	}
	return false;
}

void unload_z3(Api *api) {
	if (!api) {
		return;
	}
	if (api->handle) {
		z3_dyn_impl::dyn_close(api->handle);
	}
	*api = Api();
}

} // namespace z3
} // namespace odin_verify
