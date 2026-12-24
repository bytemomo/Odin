#ifndef ODIN_VERIFY_API_HPP
#define ODIN_VERIFY_API_HPP

#include <stdint.h>

struct Ast;
struct AstFile;
struct Entity;
struct Type;
struct Checker;
struct CheckerContext;
struct Parser;
struct Token;
struct TokenPos;
struct String;

enum VerifyProcKind : u8 {
	VerifyProc_None  = 0,
	VerifyProc_Spec  = 1,
	VerifyProc_Proof = 2,
	VerifyProc_Model = 3,
};

enum VerifyClauseKind : u8 {
	VerifyClause_Refine = 0,
	VerifyClause_Pre,
	VerifyClause_Post,
	VerifyClause_Inv,
	VerifyClause_Decreases,
	VerifyClause_Mut,
	VerifyClause_Grows,
	VerifyClause_NoOverflow,
	VerifyClause_Wrapping,
	VerifyClause_Trusted,
	VerifyClause_Pure,
	VerifyClause_Bmc,
	VerifyClause_Depth,
	VerifyClause_States,
	VerifyClause_Unwind,
	VerifyClause_Oom,
};

struct VerifyClause {
	VerifyClauseKind kind;
	Token            token;
	Token            binder;
	Ast *            expr;
};

struct VerifyClauseList {
	Token               open;
	Token               close;
	Array<VerifyClause> items;
	bool                is_wrapping;
	bool                is_no_overflow;
	bool                is_trusted;
	bool                is_pure;
	bool                is_bmc;
	bool                is_oom;
	bool                has_depth;
	bool                has_states;
	bool                has_unwind;
	Ast *               depth_expr;
	Ast *               states_expr;
	Ast *               unwind_expr;
};

struct VerifyDepParam {
	Token name;
	Ast * type_expr;
	Type *checked_type;
};

struct VerifyDepType {
	Array<VerifyDepParam> params;
	VerifyClauseList *    clauses;
};

struct VerifyDepTypeInst {
	VerifyDepType *dep_type;
	Entity *       type_entity;
	Array<Ast *>   args;
	bool           args_checked;
};

enum VerifyExprKind : u8 {
	VerifyExpr_None = 0,
	VerifyExpr_Implies,
	VerifyExpr_Old,
	VerifyExpr_Int,
	VerifyExpr_Forall,
	VerifyExpr_Exists,
	VerifyExpr_Assert,
	VerifyExpr_Assume,
	VerifyExpr_Any,
	VerifyExpr_Ghost,
};

struct VerifyExprNode {
	VerifyExprKind kind;
	Token          token;
	Token          binder;
	Ast *          type_expr;
	Ast *          range_lo;
	Ast *          range_hi;
	bool           range_inclusive;
	Ast *          arg0;
	Ast *          arg1;
	Ast *          max_len_expr;
	bool           is_range_quant;
};

enum VerifyFormat : u8 {
	VerifyFormat_Text = 0,
	VerifyFormat_Json = 1,
};

struct VerifyConfig {
	bool         enabled;
	bool         subcommand_verify;
	VerifyFormat format;
	String       cache_dir;
	bool         no_cache;
	String       z3_path;
	String       dump_smt_dir;
	u32          timeout_ms;
	bool         debug_contracts;
};

gb_global VerifyConfig global_verify_config;

struct VerifyState {
	BlockingMutex                   mutex;
	PtrMap<Ast *, VerifyClauseList *>    ast_clauses;
	PtrMap<Ast *, VerifyProcKind>        ast_proc_kinds;
	PtrMap<Ast *, VerifyExprNode *>      ast_verify_exprs;
	PtrMap<Ast *, bool>                  ast_ghost;
	PtrMap<Entity *, VerifyProcKind>     entity_proc_kinds;
	PtrMap<Entity *, VerifyClauseList *> entity_clauses;
	PtrMap<Entity *, bool>               entity_ghost;
	PtrMap<Type *, VerifyClauseList *>   type_clauses;
	PtrMap<Ast *, VerifyDepType *>       ast_dep_types;
	PtrMap<Entity *, VerifyDepType *>    entity_dep_types;
	PtrMap<Type *, VerifyDepType *>      type_dep_types;
	PtrMap<Ast *, VerifyDepTypeInst *>   ast_dep_type_insts;
	PtrMap<Ast *, bool>                  ast_refinement_checked;
	PtrMap<Ast *, bool>                  ast_math_int;
	bool                                 initialized;
};

gb_global VerifyState global_verify_state;

gb_internal void verify_state_init(void);
gb_internal bool verify_file_enabled(AstFile *f);
gb_internal bool verify_file_strict(AstFile *f);
gb_internal bool verify_is_erased_entity(Entity *e);
gb_internal bool verify_is_spec_proc(Entity *e);
gb_internal bool verify_is_proof_proc(Entity *e);
gb_internal bool verify_is_model_proc(Entity *e);
gb_internal bool verify_is_ghost_entity(Entity *e);
gb_internal bool verify_is_ghost_ast(Ast *node);
gb_internal VerifyProcKind verify_get_ast_proc_kind(Ast *node);
gb_internal VerifyProcKind verify_get_entity_proc_kind(Entity *e);
gb_internal VerifyClauseList *verify_get_ast_clauses(Ast *node);
gb_internal VerifyClauseList *verify_get_entity_clauses(Entity *e);
gb_internal VerifyClauseList *verify_get_type_clauses(Type *t);
gb_internal VerifyDepType *verify_get_ast_dep_type(Ast *node);
gb_internal VerifyDepType *verify_get_entity_dep_type(Entity *e);
gb_internal VerifyDepType *verify_get_type_dep_type(Type *t);
gb_internal VerifyDepTypeInst *verify_get_ast_dep_type_inst(Ast *node);
gb_internal VerifyExprNode *verify_get_ast_expr(Ast *node);

gb_internal void verify_set_ast_clauses(Ast *node, VerifyClauseList *clauses);
gb_internal void verify_set_ast_proc_kind(Ast *node, VerifyProcKind kind);
gb_internal void verify_set_ast_expr(Ast *node, VerifyExprNode *expr);
gb_internal void verify_set_ast_ghost(Ast *node);
gb_internal void verify_set_entity_proc_kind(Entity *e, VerifyProcKind kind);
gb_internal void verify_set_entity_clauses(Entity *e, VerifyClauseList *clauses);
gb_internal void verify_set_entity_ghost(Entity *e);
gb_internal void verify_set_type_clauses(Type *t, VerifyClauseList *clauses);
gb_internal void verify_set_ast_dep_type(Ast *node, VerifyDepType *dt);
gb_internal void verify_set_entity_dep_type(Entity *e, VerifyDepType *dt);
gb_internal void verify_set_type_dep_type(Type *t, VerifyDepType *dt);
gb_internal void verify_set_ast_dep_type_inst(Ast *node, VerifyDepTypeInst *inst);
gb_internal void verify_clone_ast_meta(Ast *src, Ast *dst, AstFile *f);

gb_internal bool verify_parse_file_tag(AstFile *f, Token tok, String s);
gb_internal VerifyClauseList *verify_try_parse_clause_block(AstFile *f, bool allow_bare_refine);
gb_internal VerifyClauseList *verify_try_parse_type_refinement(AstFile *f);
gb_internal bool verify_is_dep_type_decl_start(AstFile *f);
gb_internal VerifyDepType *verify_try_parse_dep_type(AstFile *f);
gb_internal Ast *verify_try_parse_template_lit(AstFile *f, Token tok);
gb_internal Ast *verify_try_parse_hash_directive(AstFile *f, Token token, Token name);
gb_internal Ast *verify_try_parse_implies(AstFile *f, Ast *lhs);
gb_internal bool verify_is_clause_block_start(AstFile *f);
gb_internal bool verify_is_type_refinement_start(AstFile *f);
gb_internal bool verify_is_template_keyword(AstFile *f, Token tok);
gb_internal void verify_skip_newline_for_clause_block(AstFile *f, bool allow_bare);
gb_internal bool verify_is_assert_expr_form(AstFile *f);
gb_internal bool verify_clause_list_targets_slice(VerifyClauseList *cl, Ast *elem);

gb_internal void verify_check_attach_type_refinement(CheckerContext *c, Ast *type_node, Type *t);
gb_internal void verify_check_attach_dep_type(CheckerContext *c, Ast *type_node, Type *t);
gb_internal bool verify_check_dep_type_inst(CheckerContext *c, Ast *call_node, Type **type_out, Type *named_type);
gb_internal void verify_check_struct_clauses(CheckerContext *c, Ast *struct_node, Type *t);
gb_internal void verify_check_proc_decl_meta(CheckerContext *c, Entity *e, Ast *proc_lit);
gb_internal void verify_check_proc_clauses(CheckerContext *c, Entity *e, Ast *proc_lit);
gb_internal void verify_clone_poly_proc_meta(CheckerContext *c, Entity *base_entity, Entity *spec_entity, Ast *proc_lit);
gb_internal void verify_check_for_clauses(CheckerContext *c, Ast *for_node);
gb_internal bool verify_check_verify_expr(CheckerContext *c, Ast *node, struct Operand *o, Type *type_hint);
gb_internal void verify_promote_math_int_binary(CheckerContext *c, Ast *node, TokenKind op, struct Operand *x, struct Operand *y);
gb_internal void verify_check_post_pass(Checker *c);
gb_internal bool verify_should_skip_vet_unused(Entity *e);
gb_internal bool verify_should_skip_codegen_entity(Entity *e);
gb_internal bool verify_should_skip_codegen_ast(Ast *node);
gb_internal bool verify_should_skip_codegen_field(Entity *field);

gb_internal int verify_run_checker(Checker *c);

#endif
