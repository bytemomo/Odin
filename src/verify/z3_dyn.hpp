#ifndef ODIN_VERIFY_Z3_DYN_HPP
#define ODIN_VERIFY_Z3_DYN_HPP

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <string.h>
#include <string>

namespace odin_verify {
namespace z3 {

typedef void *Config;
typedef void *Context;
typedef void *Symbol;
typedef void *Sort;
typedef void *Ast;
typedef void *App;
typedef void *FuncDecl;
typedef void *Solver;
typedef void *Model;
typedef void *Params;
typedef void *AstVector;
typedef void *Pattern;
typedef void *Tactic;
typedef void *Constructor;
typedef void *ConstructorList;
typedef void (*ErrorHandler)(Context ctx, int code);

enum Lbool {
	L_FALSE = -1,
	L_UNDEF = 0,
	L_TRUE  = 1,
};

struct Api {
	void *handle;
	bool  loaded;
	std::string loaded_path;
	std::string version_str;
	std::string load_error;

	void (*get_version)(unsigned *major, unsigned *minor, unsigned *build, unsigned *rev);
	void (*global_param_set)(const char *param_id, const char *param_value);
	const char *(*get_error_msg)(Context c, int err);
	int (*get_error_code)(Context c);
	void (*set_error_handler)(Context c, ErrorHandler h);

	Config (*mk_config)(void);
	void (*del_config)(Config c);
	void (*set_param_value)(Config c, const char *param_id, const char *param_value);
	Context (*mk_context)(Config c);
	Context (*mk_context_rc)(Config c);
	void (*del_context)(Context c);
	void (*inc_ref)(Context c, Ast a);
	void (*dec_ref)(Context c, Ast a);

	Symbol (*mk_int_symbol)(Context c, int i);
	Symbol (*mk_string_symbol)(Context c, const char *s);

	Sort (*mk_bool_sort)(Context c);
	Sort (*mk_bv_sort)(Context c, unsigned sz);
	Sort (*mk_int_sort)(Context c);
	Sort (*mk_array_sort)(Context c, Sort domain, Sort range);
	Sort (*mk_uninterpreted_sort)(Context c, Symbol s);
	Sort (*mk_tuple_sort)(Context c, Symbol mk_tuple_name, unsigned num_fields, const Symbol field_names[], const Sort field_sorts[], FuncDecl *mk_tuple_decl, FuncDecl proj_decl[]);
	Sort (*get_sort)(Context c, Ast a);
	int (*get_sort_kind)(Context c, Sort s);
	unsigned (*get_bv_sort_size)(Context c, Sort s);
	Sort (*get_array_sort_domain)(Context c, Sort t);
	Sort (*get_array_sort_range)(Context c, Sort t);

	FuncDecl (*mk_func_decl)(Context c, Symbol s, unsigned domain_size, const Sort domain[], Sort range);
	Ast (*mk_app)(Context c, FuncDecl d, unsigned num_args, const Ast args[]);
	Ast (*mk_const)(Context c, Symbol s, Sort ty);
	Ast (*mk_fresh_const)(Context c, const char *prefix, Sort ty);
	Ast (*mk_bound)(Context c, unsigned index, Sort ty);

	Ast (*mk_true)(Context c);
	Ast (*mk_false)(Context c);
	Ast mk_bool_val(Context c, bool v) const { return v ? mk_true(c) : mk_false(c); }
	Ast (*mk_not)(Context c, Ast a);
	Ast (*mk_and)(Context c, unsigned num_args, const Ast args[]);
	Ast (*mk_or)(Context c, unsigned num_args, const Ast args[]);
	Ast (*mk_xor)(Context c, Ast a, Ast b);
	Ast (*mk_implies)(Context c, Ast t1, Ast t2);
	Ast (*mk_iff)(Context c, Ast t1, Ast t2);
	Ast (*mk_eq)(Context c, Ast l, Ast r);
	Ast (*mk_distinct)(Context c, unsigned num_args, const Ast args[]);
	Ast (*mk_ite)(Context c, Ast t1, Ast t2, Ast t3);

	Ast (*mk_numeral)(Context c, const char *numeral, Sort ty);
	Ast (*mk_int64)(Context c, int64_t v, Sort ty);
	Ast (*mk_unsigned_int64)(Context c, uint64_t v, Sort ty);

	Ast (*mk_add)(Context c, unsigned num_args, const Ast args[]);
	Ast (*mk_sub)(Context c, unsigned num_args, const Ast args[]);
	Ast (*mk_mul)(Context c, unsigned num_args, const Ast args[]);
	Ast (*mk_unary_minus)(Context c, Ast arg);
	Ast (*mk_div)(Context c, Ast arg1, Ast arg2);
	Ast (*mk_mod)(Context c, Ast arg1, Ast arg2);
	Ast (*mk_lt)(Context c, Ast t1, Ast t2);
	Ast (*mk_le)(Context c, Ast t1, Ast t2);
	Ast (*mk_gt)(Context c, Ast t1, Ast t2);
	Ast (*mk_ge)(Context c, Ast t1, Ast t2);

	Ast (*mk_bvnot)(Context c, Ast t1);
	Ast (*mk_bvredand)(Context c, Ast t1);
	Ast (*mk_bvredor)(Context c, Ast t1);
	Ast (*mk_bvand)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvor)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvxor)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvneg)(Context c, Ast t1);
	Ast (*mk_bvadd)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsub)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvmul)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvudiv)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsdiv)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvurem)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsrem)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvult)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvule)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvugt)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvuge)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvslt)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsle)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsgt)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsge)(Context c, Ast t1, Ast t2);
	Ast (*mk_concat)(Context c, Ast t1, Ast t2);
	Ast (*mk_extract)(Context c, unsigned high, unsigned low, Ast t1);
	Ast (*mk_sign_ext)(Context c, unsigned i, Ast t1);
	Ast (*mk_zero_ext)(Context c, unsigned i, Ast t1);
	Ast (*mk_bvshl)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvlshr)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvashr)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvadd_no_overflow)(Context c, Ast t1, Ast t2, bool is_signed);
	Ast (*mk_bvadd_no_underflow)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsub_no_overflow)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsub_no_underflow)(Context c, Ast t1, Ast t2, bool is_signed);
	Ast (*mk_bvmul_no_overflow)(Context c, Ast t1, Ast t2, bool is_signed);
	Ast (*mk_bvmul_no_underflow)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvsdiv_no_overflow)(Context c, Ast t1, Ast t2);
	Ast (*mk_bvneg_no_overflow)(Context c, Ast t1);
	Ast (*mk_bv2int)(Context c, Ast t1, bool is_signed);
	Ast (*mk_int2bv)(Context c, unsigned n, Ast t1);

	Ast (*mk_select)(Context c, Ast a, Ast i);
	Ast (*mk_store)(Context c, Ast a, Ast i, Ast v);
	Ast (*mk_const_array)(Context c, Sort domain, Ast v);

	Ast (*mk_forall_const)(Context c, unsigned weight, unsigned num_bound, const App bound[], unsigned num_patterns, const Ast patterns[], Ast body);
	Ast (*mk_exists_const)(Context c, unsigned weight, unsigned num_bound, const App bound[], unsigned num_patterns, const Ast patterns[], Ast body);
	Pattern (*mk_pattern)(Context c, unsigned num_patterns, const Ast terms[]);

	Tactic (*mk_tactic)(Context c, const char *name);
	void (*tactic_inc_ref)(Context c, Tactic t);
	void (*tactic_dec_ref)(Context c, Tactic t);
	Tactic (*tactic_and_then)(Context c, Tactic t1, Tactic t2);
	Solver (*mk_solver_from_tactic)(Context c, Tactic t);

	Solver (*mk_solver)(Context c);
	Solver (*mk_solver_for_logic)(Context c, Symbol logic);
	void (*solver_inc_ref)(Context c, Solver s);
	void (*solver_dec_ref)(Context c, Solver s);
	void (*solver_push)(Context c, Solver s);
	void (*solver_pop)(Context c, Solver s, unsigned n);
	void (*solver_reset)(Context c, Solver s);
	void (*solver_assert)(Context c, Solver s, Ast a);
	int (*solver_check)(Context c, Solver s);
	Model (*solver_get_model)(Context c, Solver s);
	const char *(*solver_get_reason_unknown)(Context c, Solver s);
	const char *(*solver_to_string)(Context c, Solver s);
	void (*solver_set_params)(Context c, Solver s, Params p);

	Params (*mk_params)(Context c);
	void (*params_inc_ref)(Context c, Params p);
	void (*params_dec_ref)(Context c, Params p);
	void (*params_set_uint)(Context c, Params p, Symbol k, unsigned v);
	void (*params_set_bool)(Context c, Params p, Symbol k, bool v);

	void (*model_inc_ref)(Context c, Model m);
	void (*model_dec_ref)(Context c, Model m);
	bool (*model_eval)(Context c, Model m, Ast t, bool model_completion, Ast *v);
	int (*get_bool_value)(Context c, Ast a);
	const char *(*get_numeral_string)(Context c, Ast a);
	bool (*get_numeral_uint64)(Context c, Ast a, uint64_t *v);
	bool (*get_numeral_int64)(Context c, Ast a, int64_t *v);
	const char *(*ast_to_string)(Context c, Ast a);
	App (*to_app)(Context c, Ast a);
	Ast (*simplify)(Context c, Ast a);
	int (*get_ast_kind)(Context c, Ast a);
	FuncDecl (*get_app_decl)(Context c, App a);
	unsigned (*get_app_num_args)(Context c, App a);
	Ast (*get_app_arg)(Context c, App a, unsigned i);
	int (*get_decl_kind)(Context c, FuncDecl d);

	Api() : handle(nullptr), loaded(false),
		get_version(nullptr), global_param_set(nullptr), get_error_msg(nullptr), get_error_code(nullptr), set_error_handler(nullptr),
		mk_config(nullptr), del_config(nullptr), set_param_value(nullptr), mk_context(nullptr),
		mk_context_rc(nullptr), del_context(nullptr), inc_ref(nullptr), dec_ref(nullptr),
		mk_int_symbol(nullptr), mk_string_symbol(nullptr),
		mk_bool_sort(nullptr), mk_bv_sort(nullptr), mk_int_sort(nullptr), mk_array_sort(nullptr),
		mk_uninterpreted_sort(nullptr), mk_tuple_sort(nullptr), get_sort(nullptr),
		get_sort_kind(nullptr), get_bv_sort_size(nullptr),
		get_array_sort_domain(nullptr), get_array_sort_range(nullptr),
		mk_func_decl(nullptr), mk_app(nullptr), mk_const(nullptr), mk_fresh_const(nullptr), mk_bound(nullptr),
		mk_true(nullptr), mk_false(nullptr), mk_not(nullptr),
		mk_and(nullptr), mk_or(nullptr), mk_xor(nullptr), mk_implies(nullptr), mk_iff(nullptr),
		mk_eq(nullptr), mk_distinct(nullptr), mk_ite(nullptr),
		mk_numeral(nullptr), mk_int64(nullptr), mk_unsigned_int64(nullptr),
		mk_add(nullptr), mk_sub(nullptr), mk_mul(nullptr), mk_unary_minus(nullptr),
		mk_div(nullptr), mk_mod(nullptr), mk_lt(nullptr), mk_le(nullptr), mk_gt(nullptr), mk_ge(nullptr),
		mk_bvnot(nullptr), mk_bvredand(nullptr), mk_bvredor(nullptr), mk_bvand(nullptr),
		mk_bvor(nullptr), mk_bvxor(nullptr), mk_bvneg(nullptr), mk_bvadd(nullptr),
		mk_bvsub(nullptr), mk_bvmul(nullptr), mk_bvudiv(nullptr), mk_bvsdiv(nullptr),
		mk_bvurem(nullptr), mk_bvsrem(nullptr), mk_bvult(nullptr), mk_bvule(nullptr),
		mk_bvugt(nullptr), mk_bvuge(nullptr), mk_bvslt(nullptr), mk_bvsle(nullptr),
		mk_bvsgt(nullptr), mk_bvsge(nullptr), mk_concat(nullptr), mk_extract(nullptr),
		mk_sign_ext(nullptr), mk_zero_ext(nullptr), mk_bvshl(nullptr), mk_bvlshr(nullptr),
		mk_bvashr(nullptr), mk_bvadd_no_overflow(nullptr), mk_bvadd_no_underflow(nullptr),
		mk_bvsub_no_overflow(nullptr), mk_bvsub_no_underflow(nullptr),
		mk_bvmul_no_overflow(nullptr), mk_bvmul_no_underflow(nullptr),
		mk_bvsdiv_no_overflow(nullptr), mk_bvneg_no_overflow(nullptr),
		mk_bv2int(nullptr), mk_int2bv(nullptr),
		mk_select(nullptr), mk_store(nullptr), mk_const_array(nullptr),
		mk_forall_const(nullptr), mk_exists_const(nullptr), mk_pattern(nullptr),
		mk_tactic(nullptr), tactic_inc_ref(nullptr), tactic_dec_ref(nullptr), tactic_and_then(nullptr), mk_solver_from_tactic(nullptr),
		mk_solver(nullptr), mk_solver_for_logic(nullptr), solver_inc_ref(nullptr),
		solver_dec_ref(nullptr), solver_push(nullptr), solver_pop(nullptr), solver_reset(nullptr),
		solver_assert(nullptr), solver_check(nullptr), solver_get_model(nullptr),
		solver_get_reason_unknown(nullptr), solver_to_string(nullptr), solver_set_params(nullptr),
		mk_params(nullptr), params_inc_ref(nullptr), params_dec_ref(nullptr),
		params_set_uint(nullptr), params_set_bool(nullptr),
		model_inc_ref(nullptr), model_dec_ref(nullptr), model_eval(nullptr),
		get_bool_value(nullptr), get_numeral_string(nullptr), get_numeral_uint64(nullptr),
		get_numeral_int64(nullptr), ast_to_string(nullptr), to_app(nullptr),
		simplify(nullptr), get_ast_kind(nullptr), get_app_decl(nullptr),
		get_app_num_args(nullptr), get_app_arg(nullptr), get_decl_kind(nullptr) {}
};

bool load_z3(Api *api, const std::string &explicit_path);
void unload_z3(Api *api);

} // namespace z3
} // namespace odin_verify

#endif
