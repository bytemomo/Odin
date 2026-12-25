#include "lower.hpp"

#include <limits.h>
#include <stdio.h>
#include <string.h>
#include <algorithm>
#include <functional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace odin_verify {
namespace vir {
namespace lower_impl {

static std::string odin_str(::String s) {
	if (s.len <= 0 || s.text == nullptr) {
		return std::string();
	}
	return std::string((const char *)s.text, (size_t)s.len);
}

static SourcePos make_pos(::TokenPos tp) {
	::String f = ::get_file_path_string(tp.file_id);
	return SourcePos(odin_str(f), (int)tp.line, (int)tp.column);
}

static SourcePos make_ast_pos(::Ast *node) {
	if (node == nullptr) {
		return SourcePos();
	}
	return make_pos(::ast_token(node).pos);
}

static const Type &unwrap_ref(const Type &t) {
	const Type *cur = &t;
	while (cur->kind == TY_REF && cur->elem) {
		cur = cur->elem.get();
	}
	return *cur;
}

static uint64_t mask64(uint32_t w) {
	if (w == 0) return 0;
	if (w >= 64) return ~uint64_t(0);
	return (uint64_t(1) << w) - 1;
}

static U128 u128_mask(U128 v, uint32_t w) {
	if (w == 0) return U128(0, 0);
	if (w < 64) return U128(0, v.lo & mask64(w));
	if (w == 64) return U128(0, v.lo);
	if (w < 128) return U128(v.hi & mask64(w - 64), v.lo);
	return v;
}

static U128 bigint_to_u128(const ::BigInt *x, uint32_t width) {
	if (x == nullptr || mp_iszero(x)) {
		return U128(0, 0);
	}
	::BigInt mag = {};
	::BigInt lo_bi = {};
	::BigInt hi_bi = {};
	::mp_init(&mag);
	::mp_init(&lo_bi);
	::mp_init(&hi_bi);
	::mp_abs(x, &mag);
	::mp_mod_2d(&mag, 64, &lo_bi);
	::mp_div_2d(&mag, 64, &hi_bi, nullptr);
	::mp_mod_2d(&hi_bi, 64, &hi_bi);
	uint64_t lo = (uint64_t)::mp_get_mag_u64(&lo_bi);
	uint64_t hi = (uint64_t)::mp_get_mag_u64(&hi_bi);
	::mp_clear(&hi_bi);
	::mp_clear(&lo_bi);
	::mp_clear(&mag);
	U128 val(hi, lo);
	if (x->sign != MP_ZPOS) {
		uint64_t nlo = ~val.lo + 1ULL;
		uint64_t nhi = ~val.hi + (nlo == 0 ? 1ULL : 0ULL);
		val = U128(nhi, nlo);
	}
	return u128_mask(val, width);
}

static std::string bigint_to_dec(const ::BigInt *x) {
	if (x == nullptr || mp_iszero(x)) {
		return "0";
	}
	::String s = ::big_int_to_string(::heap_allocator(), x, 10);
	std::string res = odin_str(s);
	if (s.text != nullptr) {
		::gb_free(::heap_allocator(), s.text);
	}
	return res;
}

static int64_t bigint_to_i64(const ::BigInt *x) {
	if (x == nullptr || mp_iszero(x)) {
		return 0;
	}
	U128 v = bigint_to_u128(x, 64);
	return (int64_t)v.lo;
}

static bool is_bv_like(const Type &t_in) {
	const Type &t = unwrap_ref(t_in);
	return t.kind == TY_BV || t.kind == TY_ENUM || t.kind == TY_BIT_SET;
}

static uint32_t bv_width_of(const Type &t_in) {
	const Type &t = unwrap_ref(t_in);
	if (t.kind == TY_BV || t.kind == TY_ENUM || t.kind == TY_BIT_SET) {
		return t.bv_width > 0 ? t.bv_width : 64;
	}
	return 64;
}

static bool bv_signed_of(const Type &t_in) {
	const Type &t = unwrap_ref(t_in);
	if (t.kind == TY_BV || t.kind == TY_ENUM) {
		return t.is_signed;
	}
	return false;
}

static uint32_t target_int_bits() {
	return ::build_context.int_size > 0 ? (uint32_t)(::build_context.int_size * 8) : 64;
}

static uint32_t target_ptr_bits() {
	return ::build_context.ptr_size > 0 ? (uint32_t)(::build_context.ptr_size * 8) : 64;
}

static ExprPtr make_enum_lit(const Type &enum_t, U128 val, const SourcePos &pos) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_BV_LIT;
	e->type = enum_t;
	e->bv_val = u128_mask(val, enum_t.bv_width > 0 ? enum_t.bv_width : 64);
	e->pos = pos;
	return e;
}

static ExprPtr make_union_mk(const Type &u_t, int tag, const ExprPtr &payload, const SourcePos &pos) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_UNION_MK;
	e->type = u_t;
	e->union_tag = tag;
	e->args.push_back(payload);
	e->pos = pos;
	return e;
}

static ExprPtr make_union_tag(const ExprPtr &u, const SourcePos &pos) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_UNION_TAG;
	e->type = Type::make_bv(32, false);
	e->args.push_back(u);
	e->pos = pos;
	return e;
}

static ExprPtr make_union_get(const ExprPtr &u, int tag, const Type &vt, const SourcePos &pos) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_UNION_GET;
	e->type = vt;
	e->union_tag = tag;
	e->args.push_back(u);
	e->pos = pos;
	return e;
}

static ExprPtr make_bitset_in(const ExprPtr &elem, const ExprPtr &bset, const SourcePos &pos) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_BITSET_IN;
	e->type = Type::make_bool();
	e->args.push_back(elem);
	e->args.push_back(bset);
	e->pos = pos;
	return e;
}

static ExprPtr make_unit_lit(const SourcePos &pos) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_BV_LIT;
	e->type = Type::make_unit();
	e->bv_val = U128(0, 0);
	e->pos = pos;
	return e;
}

static ExprPtr make_default_expr(const Program *prog, const Type &t_in, const SourcePos &pos, int depth = 0) {
	const Type &t = unwrap_ref(t_in);
	if (depth > 8) {
		return make_bv(0, 0, 64, false, pos);
	}
	switch (t.kind) {
	case TY_BOOL:
		return make_bool(false, pos);
	case TY_MATH_INT:
		return make_int_lit("0", pos);
	case TY_BV:
		return make_bv(0, 0, t.bv_width > 0 ? t.bv_width : 64, t.is_signed, pos);
	case TY_BIT_SET: {
		ExprPtr e = make_bv(0, 0, t.bv_width > 0 ? t.bv_width : 64, false, pos);
		e->type = t;
		return e;
	}
	case TY_FLOAT: {
		ExprPtr e = make_bv(0, 0, t.bv_width > 0 ? t.bv_width : 64, false, pos);
		e->type = t;
		return e;
	}
	case TY_ENUM: {
		int64_t v = 0;
		const EnumDef *def = prog ? prog->find_enum(t.name) : nullptr;
		if (def && !def->variants.empty()) {
			bool has_zero = false;
			for (size_t i = 0; i < def->variants.size(); i++) {
				if (def->variants[i].value == 0) {
					has_zero = true;
					break;
				}
			}
			v = has_zero ? 0 : def->variants[0].value;
		}
		return make_enum_lit(t, U128(0, (uint64_t)v), pos);
	}
	case TY_STRUCT: {
		std::vector<std::string> fnames;
		std::vector<ExprPtr> fvals;
		const StructDef *def = prog ? prog->find_struct(t.name) : nullptr;
		if (def) {
			for (size_t i = 0; i < def->fields.size(); i++) {
				fnames.push_back(def->fields[i].name);
				fvals.push_back(make_default_expr(prog, def->fields[i].type, pos, depth + 1));
			}
		}
		return make_struct_mk(t, fnames, fvals, pos);
	}
	case TY_UNION: {
		const UnionDef *def = prog ? prog->find_union(t.name) : nullptr;
		if (def && !def->variants.empty()) {
			return make_union_mk(t, 0, make_default_expr(prog, def->variants[0], pos, depth + 1), pos);
		}
		return make_unit_lit(pos);
	}
	case TY_SLICE:
	case TY_DYN_ARRAY:
	case TY_FIXED_ARRAY: {
		ExprPtr e = std::make_shared<Expr>();
		e->kind = EX_SLICE_MK;
		e->type = t;
		e->pos = pos;
		return e;
	}
	case TY_MAP:
		return make_map_mk(t, pos);
	case TY_UNIT:
	case TY_REF:
		return make_unit_lit(pos);
	}
	return make_unit_lit(pos);
}

static ExprPtr conjoin(const ExprPtr &a, const ExprPtr &b, const SourcePos &pos) {
	if (!a) return b;
	if (!b) return a;
	return make_binary(BOP_AND, a, b, Type::make_bool(), false, pos);
}

static ExprPtr subst_var(const ExprPtr &e, const std::string &var_name, const ExprPtr &repl) {
	if (!e) return nullptr;
	switch (e->kind) {
	case EX_BOOL_LIT:
	case EX_BV_LIT:
	case EX_INT_LIT:
	case EX_LEN_CONST:
	case EX_ANY:
		return e;
	case EX_VAR:
		if (e->name == var_name) {
			return repl;
		}
		return e;
	case EX_FORALL:
	case EX_EXISTS: {
		ExprPtr copy = std::make_shared<Expr>(*e);
		copy->args.clear();
		size_t body_idx = e->is_range_quant ? 2 : 0;
		for (size_t i = 0; i < e->args.size(); i++) {
			if (i == body_idx && e->binder == var_name) {
				copy->args.push_back(e->args[i]);
			} else {
				copy->args.push_back(subst_var(e->args[i], var_name, repl));
			}
		}
		if (!copy->triggers.empty() && e->binder != var_name) {
			for (size_t ti = 0; ti < copy->triggers.size(); ti++) {
				for (size_t tj = 0; tj < copy->triggers[ti].size(); tj++) {
					copy->triggers[ti][tj] = subst_var(copy->triggers[ti][tj], var_name, repl);
				}
			}
		}
		return copy;
	}
	default: {
		ExprPtr copy = std::make_shared<Expr>(*e);
		copy->args.clear();
		for (size_t i = 0; i < e->args.size(); i++) {
			copy->args.push_back(subst_var(e->args[i], var_name, repl));
		}
		return copy;
	}
	}
}

static ExprPtr subst_map_expr(const ExprPtr &e, const std::unordered_map<std::string, ExprPtr> &env) {
	if (!e || env.empty()) return e;
	switch (e->kind) {
	case EX_BOOL_LIT:
	case EX_BV_LIT:
	case EX_INT_LIT:
	case EX_LEN_CONST:
	case EX_ANY:
		return e;
	case EX_VAR: {
		std::unordered_map<std::string, ExprPtr>::const_iterator it = env.find(e->name);
		if (it != env.end()) {
			return it->second;
		}
		return e;
	}
	case EX_FORALL:
	case EX_EXISTS: {
		ExprPtr copy = std::make_shared<Expr>(*e);
		copy->args.clear();
		size_t body_idx = e->is_range_quant ? 2 : 0;
		for (size_t i = 0; i < e->args.size(); i++) {
			if (i == body_idx) {
				std::unordered_map<std::string, ExprPtr> sub_env = env;
				sub_env.erase(e->binder);
				copy->args.push_back(subst_map_expr(e->args[i], sub_env));
			} else {
				copy->args.push_back(subst_map_expr(e->args[i], env));
			}
		}
		if (!copy->triggers.empty()) {
			std::unordered_map<std::string, ExprPtr> sub_env = env;
			sub_env.erase(e->binder);
			for (size_t ti = 0; ti < copy->triggers.size(); ti++) {
				for (size_t tj = 0; tj < copy->triggers[ti].size(); tj++) {
					copy->triggers[ti][tj] = subst_map_expr(copy->triggers[ti][tj], sub_env);
				}
			}
		}
		return copy;
	}
	default: {
		ExprPtr copy = std::make_shared<Expr>(*e);
		copy->args.clear();
		for (size_t i = 0; i < e->args.size(); i++) {
			copy->args.push_back(subst_map_expr(e->args[i], env));
		}
		return copy;
	}
	}
}

static StmtPtr make_assign_stmt(const std::string &var, const Type &t, const ExprPtr &rhs, const SourcePos &pos) {
	StmtPtr s = std::make_shared<Stmt>();
	s->kind = ST_ASSIGN;
	s->pos = pos;
	s->target_var = var;
	s->target_type = t;
	s->expr = rhs;
	return s;
}

static StmtPtr make_havoc_stmt(const std::string &var, const Type &t, const SourcePos &pos) {
	StmtPtr s = std::make_shared<Stmt>();
	s->kind = ST_HAVOC;
	s->pos = pos;
	s->target_var = var;
	s->target_type = t;
	return s;
}

static StmtPtr make_assume_stmt(const ExprPtr &formula, const SourcePos &pos) {
	StmtPtr s = std::make_shared<Stmt>();
	s->kind = ST_ASSUME;
	s->pos = pos;
	s->expr = formula;
	return s;
}

static StmtPtr make_assert_stmt(
	ObligationKind kind,
	const std::string &proc_name,
	const std::string &label,
	const ExprPtr &formula,
	const SourcePos &pos
) {
	StmtPtr s = std::make_shared<Stmt>();
	s->kind = ST_ASSERT;
	s->pos = pos;
	s->expr = formula;
	s->obligation.kind = kind;
	s->obligation.pos = pos;
	s->obligation.label = label;
	s->obligation.proc_name = proc_name;
	s->obligation.formula = formula;
	return s;
}

static StmtPtr make_branch_stmt(
	const ExprPtr &cond,
	const std::vector<StmtPtr> &then_body,
	const std::vector<StmtPtr> &else_body,
	const SourcePos &pos
) {
	StmtPtr s = std::make_shared<Stmt>();
	s->kind = ST_BRANCH;
	s->pos = pos;
	s->expr = cond;
	s->body = then_body;
	s->else_body = else_body;
	return s;
}

static StmtPtr make_seq_stmt(const std::vector<StmtPtr> &body, const SourcePos &pos) {
	StmtPtr s = std::make_shared<Stmt>();
	s->kind = ST_SEQ;
	s->pos = pos;
	s->body = body;
	return s;
}

static void collect_modified_vars_rec(
	const std::vector<StmtPtr> &stmts,
	std::unordered_set<std::string> *seen,
	std::vector<std::string> *out
) {
	for (size_t i = 0; i < stmts.size(); i++) {
		const StmtPtr &s = stmts[i];
		if (!s) continue;
		switch (s->kind) {
		case ST_ASSIGN:
		case ST_HAVOC:
		case ST_SORT:
			if (!s->target_var.empty() && seen->insert(s->target_var).second) {
				out->push_back(s->target_var);
			}
			break;
		case ST_CALL:
			for (size_t k = 0; k < s->call_rets.size(); k++) {
				if (!s->call_rets[k].empty() && seen->insert(s->call_rets[k]).second) {
					out->push_back(s->call_rets[k]);
				}
			}
			for (size_t k = 0; k < s->modified_vars.size(); k++) {
				if (!s->modified_vars[k].empty() && seen->insert(s->modified_vars[k]).second) {
					out->push_back(s->modified_vars[k]);
				}
			}
			break;
		case ST_SEQ:
			collect_modified_vars_rec(s->body, seen, out);
			break;
		case ST_BRANCH:
		case ST_NONDET_BRANCH:
		case ST_OOM_CHECK:
			collect_modified_vars_rec(s->body, seen, out);
			collect_modified_vars_rec(s->else_body, seen, out);
			break;
		case ST_LOOP:
			for (size_t k = 0; k < s->modified_vars.size(); k++) {
				if (!s->modified_vars[k].empty() && seen->insert(s->modified_vars[k]).second) {
					out->push_back(s->modified_vars[k]);
				}
			}
			collect_modified_vars_rec(s->body, seen, out);
			collect_modified_vars_rec(s->else_body, seen, out);
			break;
		case ST_ASSUME:
		case ST_ASSERT:
		case ST_RETURN:
			break;
		}
	}
}

static bool stmts_only_asserts(const std::vector<StmtPtr> &stmts) {
	for (size_t i = 0; i < stmts.size(); i++) {
		const StmtPtr &s = stmts[i];
		if (!s) continue;
		if (s->kind == ST_ASSERT || s->kind == ST_ASSUME) continue;
		if (s->kind == ST_ASSIGN && s->target_var.rfind("_sc_", 0) == 0) continue;
		if (s->kind == ST_SEQ) {
			if (!stmts_only_asserts(s->body)) return false;
			continue;
		}
		if (s->kind == ST_BRANCH) {
			if (!stmts_only_asserts(s->body) || !stmts_only_asserts(s->else_body)) return false;
			continue;
		}
		return false;
	}
	return true;
}

static std::string extract_label_name(::Ast *label_node) {
	if (label_node == nullptr) return std::string();
	if (label_node->kind == ::Ast_Label && label_node->Label.name != nullptr &&
	    label_node->Label.name->kind == ::Ast_Ident) {
		return odin_str(label_node->Label.name->Ident.token.string);
	}
	if (label_node->kind == ::Ast_Ident) {
		return odin_str(label_node->Ident.token.string);
	}
	return std::string();
}

struct ControlScan {
	bool has_break;
	bool has_continue;
	bool has_fallthrough;
	ControlScan() : has_break(false), has_continue(false), has_fallthrough(false) {}
};

static void scan_control_rec(::Ast *node, const std::string &target_label, bool is_loop, bool inside_nested_loop, bool inside_nested_switch, ControlScan *out) {
	if (node == nullptr) return;
	switch (node->kind) {
	case ::Ast_BranchStmt: {
		std::string lbl = extract_label_name(node->BranchStmt.label);
		if (node->BranchStmt.token.kind == ::Token_break) {
			if (!lbl.empty()) {
				if (!target_label.empty() && lbl == target_label) {
					out->has_break = true;
				}
			} else if (!inside_nested_loop && !inside_nested_switch) {
				out->has_break = true;
			}
		} else if (node->BranchStmt.token.kind == ::Token_continue) {
			if (!lbl.empty()) {
				if (is_loop && !target_label.empty() && lbl == target_label) {
					out->has_continue = true;
				}
			} else if (is_loop && !inside_nested_loop) {
				out->has_continue = true;
			}
		} else if (node->BranchStmt.token.kind == ::Token_fallthrough) {
			if (!is_loop && !inside_nested_switch) {
				out->has_fallthrough = true;
			}
		}
		break;
	}
	case ::Ast_OrBranchExpr: {
		scan_control_rec(node->OrBranchExpr.expr, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		std::string lbl = extract_label_name(node->OrBranchExpr.label);
		if (node->OrBranchExpr.token.kind == ::Token_or_break) {
			if (!lbl.empty()) {
				if (!target_label.empty() && lbl == target_label) {
					out->has_break = true;
				}
			} else if (!inside_nested_loop && !inside_nested_switch) {
				out->has_break = true;
			}
		} else if (node->OrBranchExpr.token.kind == ::Token_or_continue) {
			if (!lbl.empty()) {
				if (is_loop && !target_label.empty() && lbl == target_label) {
					out->has_continue = true;
				}
			} else if (is_loop && !inside_nested_loop) {
				out->has_continue = true;
			}
		}
		break;
	}
	case ::Ast_ExprStmt:
		scan_control_rec(node->ExprStmt.expr, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_ValueDecl:
		for (isize i = 0; i < node->ValueDecl.values.count; i++) {
			scan_control_rec(node->ValueDecl.values[i], target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		}
		break;
	case ::Ast_AssignStmt:
		for (isize i = 0; i < node->AssignStmt.rhs.count; i++) {
			scan_control_rec(node->AssignStmt.rhs[i], target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		}
		break;
	case ::Ast_ParenExpr:
		scan_control_rec(node->ParenExpr.expr, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_CallExpr:
		for (isize i = 0; i < node->CallExpr.args.count; i++) {
			scan_control_rec(node->CallExpr.args[i], target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		}
		break;
	case ::Ast_BinaryExpr:
		scan_control_rec(node->BinaryExpr.left, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		scan_control_rec(node->BinaryExpr.right, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_UnaryExpr:
		scan_control_rec(node->UnaryExpr.expr, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_SelectorExpr:
		scan_control_rec(node->SelectorExpr.expr, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_IndexExpr:
		scan_control_rec(node->IndexExpr.expr, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		scan_control_rec(node->IndexExpr.index, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_OrElseExpr:
		scan_control_rec(node->OrElseExpr.x, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		scan_control_rec(node->OrElseExpr.y, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_OrReturnExpr:
		scan_control_rec(node->OrReturnExpr.expr, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_BlockStmt:
		for (isize i = 0; i < node->BlockStmt.stmts.count; i++) {
			scan_control_rec(node->BlockStmt.stmts[i], target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		}
		break;
	case ::Ast_IfStmt:
		scan_control_rec(node->IfStmt.init, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		scan_control_rec(node->IfStmt.cond, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		scan_control_rec(node->IfStmt.body, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		scan_control_rec(node->IfStmt.else_stmt, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		break;
	case ::Ast_WhenStmt:
		if (node->WhenStmt.is_cond_determined) {
			scan_control_rec(node->WhenStmt.determined_cond ? node->WhenStmt.body : node->WhenStmt.else_stmt, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		} else {
			scan_control_rec(node->WhenStmt.body, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
			scan_control_rec(node->WhenStmt.else_stmt, target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		}
		break;
	case ::Ast_SwitchStmt:
		scan_control_rec(node->SwitchStmt.body, target_label, is_loop, inside_nested_loop, true, out);
		break;
	case ::Ast_TypeSwitchStmt:
		scan_control_rec(node->TypeSwitchStmt.body, target_label, is_loop, inside_nested_loop, true, out);
		break;
	case ::Ast_CaseClause:
		for (isize i = 0; i < node->CaseClause.stmts.count; i++) {
			scan_control_rec(node->CaseClause.stmts[i], target_label, is_loop, inside_nested_loop, inside_nested_switch, out);
		}
		break;
	case ::Ast_ForStmt:
		scan_control_rec(node->ForStmt.body, target_label, is_loop, true, inside_nested_switch, out);
		break;
	case ::Ast_RangeStmt:
		scan_control_rec(node->RangeStmt.body, target_label, is_loop, true, inside_nested_switch, out);
		break;
	default:
		break;
	}
}

struct ControlTarget {
	std::string label;
	bool        is_loop;
	std::string break_flag;
	std::string cont_flag;
	std::string fallthrough_flag;
	bool        has_break;
	bool        has_cont;
	bool        has_fallthrough;
	size_t      defer_depth;
	ControlTarget() : is_loop(false), has_break(false), has_cont(false), has_fallthrough(false), defer_depth(0) {}
};

struct PtrPathStep {
	enum Kind {
		STEP_FIELD = 0,
		STEP_INDEX,
		STEP_MAP_KEY,
	};
	Kind        kind;
	std::string field_name;
	ExprPtr     index_expr;
	PtrPathStep() : kind(STEP_FIELD) {}
};

struct PtrArgTarget {
	std::string              root_var;
	std::vector<PtrPathStep> steps;
	bool                     is_exact;
	PtrArgTarget() : is_exact(true) {}
};

struct FuncCtx {
	Func *   fn;
	::Entity *proc_entity;
	bool     is_wrapping;
	bool     in_contract;
	std::unordered_map<std::string, Type>         local_vars;
	std::unordered_map<std::string, ::Type *>     local_odin_types;
	std::unordered_map<std::string, ExprPtr>      local_refinements;
	std::unordered_map<std::string, ExprPtr>      local_elem_refinements;
	std::unordered_map<std::string, ExprPtr>      local_key_refinements;
	std::unordered_map<std::string, ExprPtr>      local_const_bindings;
	std::unordered_map<std::string, PtrArgTarget> ptr_aliases;
	std::unordered_map<std::string, std::string>  raw_slice_views;
	std::unordered_set<std::string>               pointer_vars;
	std::vector<ControlTarget>                    control_stack;
	std::vector<std::vector<::Ast *>>             defer_scopes;
	bool                                          emitted_branch_flag;
	bool                                          in_defer;

	FuncCtx()
		: fn(nullptr), proc_entity(nullptr), is_wrapping(false),
		  in_contract(false),
		  emitted_branch_flag(false), in_defer(false) {}
};

struct LValueStep {
	enum Kind {
		STEP_FIELD = 0,
		STEP_INDEX,
		STEP_MAP_KEY,
	};
	Kind        kind;
	std::string field_name;
	ExprPtr     index_expr;
	Type        result_type;
	::Type *    result_odin_type;
	ExprPtr     base_before;
	SourcePos   pos;
	LValueStep() : kind(STEP_FIELD), result_odin_type(nullptr) {}
};

struct Lowerer {
	::Checker *               checker;
	::VerifyState *           vs;
	Program *                 prog;
	std::vector<std::string> *errors;

	std::unordered_map<::Type *, std::string>   named_type_names;
	std::unordered_map<::Entity *, std::string> proc_names;
	std::unordered_map<::Entity *, uint64_t>    proc_value_ids;
	std::unordered_map<::Type *, Type>          type_cache;
	std::unordered_set<std::string>             used_struct_names;
	std::unordered_set<std::string>             used_enum_names;
	std::unordered_set<std::string>             used_union_names;
	std::unordered_set<std::string>             used_func_names;

	std::unordered_set<::Entity *>              verified_proc_set;
	std::vector<::Entity *>                     verified_procs;
	std::unordered_set<::Entity *>              deferred_ext_set;
	std::vector<::Entity *>                     deferred_ext_procs;
	size_t                                      deferred_ext_flushed;
	std::unordered_map<size_t, ::Entity *>      func_idx_to_entity;

	uint32_t tmp_counter;
	uint32_t anon_counter;
	bool     suppress_errors;

	Lowerer(::Checker *c, ::VerifyState *v, Program *p, std::vector<std::string> *e)
		: checker(c), vs(v), prog(p), errors(e), deferred_ext_flushed(0), tmp_counter(0), anon_counter(0), suppress_errors(false) {}

	void report_error(const SourcePos &pos, const std::string &msg) {
		if (suppress_errors || errors == nullptr) return;
		char buf[128];
		if (!pos.file.empty() && pos.line > 0) {
			snprintf(buf, sizeof(buf), "%s(%d:%d): ", pos.file.c_str(), pos.line, pos.col);
			errors->push_back(std::string(buf) + msg);
		} else {
			errors->push_back(msg);
		}
	}

	std::string fresh_tmp(const std::string &prefix) {
		char buf[64];
		snprintf(buf, sizeof(buf), "_%s_%u", prefix.c_str(), tmp_counter++);
		return std::string(buf);
	}

	static uint64_t fnv1a_64(const std::string &s) {
		uint64_t h = 14695981039346656037ULL;
		for (size_t i = 0; i < s.size(); i++) {
			h ^= (uint64_t)(unsigned char)s[i];
			h *= 1099511628211ULL;
		}
		return h == 0 ? 1ULL : h;
	}

	std::string alloc_unique_name(const std::string &base, const std::string &pkg_name, std::unordered_set<std::string> *used) {
		std::string cand = base.empty() ? ("__anon_" + std::to_string(anon_counter++)) : base;
		if (!pkg_name.empty()) {
			cand = pkg_name + "." + cand;
		}
		if (used->count(cand) == 0) {
			used->insert(cand);
			return cand;
		}
		for (uint32_t i = 1; ; i++) {
			std::string numbered = cand + "_" + std::to_string(i);
			if (used->count(numbered) == 0) {
				used->insert(numbered);
				return numbered;
			}
		}
	}

	std::string get_entity_pkg_name(::Entity *e) {
		if (e != nullptr && e->pkg != nullptr && e->pkg->name.len > 0) {
			return odin_str(e->pkg->name);
		}
		return std::string();
	}

	std::string type_hash_suffix(::Type *t) {
		if (t == nullptr) return std::string();
		::gbString ts = ::type_to_string(t);
		uint64_t h = fnv1a_64(std::string(ts, (size_t)::gb_string_length(ts)));
		::gb_string_free(ts);
		char hbuf[24];
		snprintf(hbuf, sizeof(hbuf), "_%016llx", (unsigned long long)h);
		return std::string(hbuf);
	}

	std::string get_or_assign_proc_name(::Entity *e) {
		std::unordered_map<::Entity *, std::string>::const_iterator it = proc_names.find(e);
		if (it != proc_names.end()) {
			return it->second;
		}
		std::string base = e != nullptr ? odin_str(e->token.string) : std::string();
		if (e != nullptr && e->type != nullptr) {
			::Type *pt = ::base_type(e->type);
			if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.is_poly_specialized) {
				base += type_hash_suffix(e->type);
			}
		}
		std::string pkg = get_entity_pkg_name(e);
		std::string name = alloc_unique_name(base, pkg, &used_func_names);
		proc_names[e] = name;
		return name;
	}

	std::string get_qualified_proc_name(::Entity *e, const std::string &fallback) {
		std::string pkg = get_entity_pkg_name(e);
		std::string base = e != nullptr ? odin_str(e->token.string) : fallback;
		if (!pkg.empty() && !base.empty()) {
			return pkg + "." + base;
		}
		return fallback;
	}

	void register_external_callee(::Entity *e) {
		if (e == nullptr || e->kind != ::Entity_Procedure) return;
		if (verified_proc_set.count(e) > 0) return;
		if (deferred_ext_set.insert(e).second) {
			get_or_assign_proc_name(e);
			deferred_ext_procs.push_back(e);
		}
	}

	Type lower_type(::Type *t, const SourcePos &pos = SourcePos()) {
		if (t == nullptr || t->kind == ::Type_Invalid) {
			return Type::make_unit();
		}
		std::unordered_map<::Type *, Type>::const_iterator cit = type_cache.find(t);
		if (cit != type_cache.end()) {
			return cit->second;
		}

		switch (t->kind) {
		case ::Type_Basic: {
			Type res = lower_basic_type(t, pos);
			type_cache[t] = res;
			return res;
		}
		case ::Type_Named: {
			::Type *bt = ::base_type(t);
			if (bt == nullptr || bt->kind == ::Type_Invalid) {
				return Type::make_unit();
			}
			if (bt->kind == ::Type_Struct) {
				return register_struct(t, bt, pos);
			}
			if (bt->kind == ::Type_Enum) {
				return register_enum(t, bt, pos);
			}
			if (bt->kind == ::Type_Union) {
				return register_union(t, bt, pos);
			}
			if (bt->kind == ::Type_BitField) {
				return register_bit_field(t, bt, pos);
			}
			Type res = lower_type(bt, pos);
			if (t->Named.type_name != nullptr && t->Named.name.len > 0 && res.name.empty()) {
				std::string pkg = get_entity_pkg_name(t->Named.type_name);
				res.name = pkg.empty() ? odin_str(t->Named.name) : (pkg + "." + odin_str(t->Named.name));
			}
			type_cache[t] = res;
			return res;
		}
		case ::Type_Struct:
			return register_struct(nullptr, t, pos);
		case ::Type_Enum:
			return register_enum(nullptr, t, pos);
		case ::Type_Union:
			return register_union(nullptr, t, pos);
		case ::Type_Slice: {
			Type elem = lower_type(t->Slice.elem, pos);
			Type res = Type::make_slice(elem);
			type_cache[t] = res;
			return res;
		}
		case ::Type_DynamicArray: {
			Type elem = lower_type(t->DynamicArray.elem, pos);
			Type res = Type::make_dyn_array(elem);
			type_cache[t] = res;
			return res;
		}
		case ::Type_FixedCapacityDynamicArray: {
			Type elem = lower_type(t->FixedCapacityDynamicArray.elem, pos);
			Type res = Type::make_dyn_array(elem);
			type_cache[t] = res;
			return res;
		}
		case ::Type_Array: {
			Type elem = lower_type(t->Array.elem, pos);
			uint64_t len = t->Array.count > 0 ? (uint64_t)t->Array.count : 0;
			Type res = Type::make_fixed_array(elem, len);
			type_cache[t] = res;
			return res;
		}
		case ::Type_EnumeratedArray: {
			Type elem = lower_type(t->EnumeratedArray.elem, pos);
			uint64_t len = t->EnumeratedArray.count > 0 ? (uint64_t)t->EnumeratedArray.count : 0;
			Type res = Type::make_fixed_array(elem, len);
			type_cache[t] = res;
			return res;
		}
		case ::Type_BitSet: {
			int64_t sz = ::type_size_of(t);
			uint32_t bits = sz > 0 ? (uint32_t)(sz * 8) : 64;
			Type res = Type::make_bit_set(bits, (int64_t)t->BitSet.lower, (int64_t)t->BitSet.upper);
			type_cache[t] = res;
			return res;
		}
		case ::Type_Map: {
			Type kt = lower_type(t->Map.key, pos);
			Type vt = lower_type(t->Map.value, pos);
			Type res = Type::make_map(kt, vt);
			type_cache[t] = res;
			return res;
		}
		case ::Type_Pointer: {
			Type inner = lower_type(t->Pointer.elem, pos);
			Type res = Type::make_ref(inner);
			type_cache[t] = res;
			return res;
		}
		case ::Type_MultiPointer: {
			Type inner = lower_type(t->MultiPointer.elem, pos);
			Type res = Type::make_slice(inner);
			type_cache[t] = res;
			return res;
		}
		case ::Type_BitField:
			return register_bit_field(nullptr, t, pos);
		case ::Type_Proc: {
			Type res = Type::make_bv(target_ptr_bits(), false);
			type_cache[t] = res;
			return res;
		}
		default: {
			::gbString ts = ::type_to_string(t);
			report_error(pos, std::string("unsupported Odin type in verification lowering: ") + (ts ? ts : "<unknown>"));
			if (ts) ::gb_string_free(ts);
			return Type::make_unit();
		}
		}
	}

	Type lower_basic_type(::Type *t, const SourcePos &pos) {
		switch (t->Basic.kind) {
		case ::Basic_llvm_bool:
		case ::Basic_bool:
		case ::Basic_b8:
		case ::Basic_b16:
		case ::Basic_b32:
		case ::Basic_b64:
		case ::Basic_UntypedBool:
			return Type::make_bool();

		case ::Basic_i8:     return Type::make_bv(8, true);
		case ::Basic_u8:     return Type::make_bv(8, false);
		case ::Basic_i16:
		case ::Basic_i16le:
		case ::Basic_i16be:  return Type::make_bv(16, true);
		case ::Basic_u16:
		case ::Basic_u16le:
		case ::Basic_u16be:  return Type::make_bv(16, false);
		case ::Basic_i32:
		case ::Basic_i32le:
		case ::Basic_i32be:
		case ::Basic_rune:
		case ::Basic_UntypedRune:
			return Type::make_bv(32, true);
		case ::Basic_u32:
		case ::Basic_u32le:
		case ::Basic_u32be:  return Type::make_bv(32, false);
		case ::Basic_i64:
		case ::Basic_i64le:
		case ::Basic_i64be:  return Type::make_bv(64, true);
		case ::Basic_u64:
		case ::Basic_u64le:
		case ::Basic_u64be:  return Type::make_bv(64, false);
		case ::Basic_i128:
		case ::Basic_i128le:
		case ::Basic_i128be: return Type::make_bv(128, true);
		case ::Basic_u128:
		case ::Basic_u128le:
		case ::Basic_u128be: return Type::make_bv(128, false);

		case ::Basic_int:     return Type::make_bv(target_int_bits(), true);
		case ::Basic_uint:    return Type::make_bv(target_int_bits(), false);
		case ::Basic_uintptr: return Type::make_bv(target_ptr_bits(), false);
		case ::Basic_rawptr:
		case ::Basic_typeid:
		case ::Basic_any:
			return Type::make_bv(target_ptr_bits(), false);

		case ::Basic_f16:
		case ::Basic_f16le:
		case ::Basic_f16be:
			return Type::make_float(16);
		case ::Basic_f32:
		case ::Basic_f32le:
		case ::Basic_f32be:
			return Type::make_float(32);
		case ::Basic_f64:
		case ::Basic_f64le:
		case ::Basic_f64be:
		case ::Basic_UntypedFloat:
			return Type::make_float(64);

		case ::Basic_UntypedInteger:
			return Type::make_bv(target_int_bits(), true);

		case ::Basic_string:
		case ::Basic_cstring:
			return Type::make_slice(Type::make_bv(8, false));
		case ::Basic_string16:
		case ::Basic_cstring16:
			return Type::make_slice(Type::make_bv(16, false));

		case ::Basic_UntypedNil:
		case ::Basic_UntypedUninit:
			return Type::make_unit();

		default: {
			::gbString ts = ::type_to_string(t);
			report_error(pos, std::string("unsupported basic type in verification lowering: ") + (ts ? ts : "<unknown>"));
			if (ts) ::gb_string_free(ts);
			return Type::make_unit();
		}
		}
	}

	Type register_bit_field(::Type *named_t, ::Type *bf_t, const SourcePos &pos) {
		::Type *key = named_t != nullptr ? named_t : bf_t;
		std::unordered_map<::Type *, Type>::const_iterator cit = type_cache.find(key);
		if (cit != type_cache.end()) {
			return cit->second;
		}
		if (named_t == nullptr) {
			std::unordered_map<::Type *, Type>::const_iterator bit = type_cache.find(bf_t);
			if (bit != type_cache.end()) {
				return bit->second;
			}
		}
		std::string base_name;
		std::string pkg_name;
		if (named_t != nullptr && named_t->kind == ::Type_Named) {
			base_name = odin_str(named_t->Named.name);
			pkg_name = get_entity_pkg_name(named_t->Named.type_name);
		}
		std::string sname = alloc_unique_name(base_name, pkg_name, &used_struct_names);
		Type vir_t = Type::make_struct(sname);
		type_cache[key] = vir_t;
		if (named_t != nullptr) {
			type_cache[bf_t] = vir_t;
		}
		size_t idx = prog->structs.size();
		StructDef sdef;
		sdef.name = sname;
		sdef.binder = "it";
		prog->structs.push_back(sdef);
		prog->struct_index[sname] = idx;

		std::vector<FieldDef> fields;
		for (isize i = 0; i < bf_t->BitField.fields.count; i++) {
			::Entity *fe = bf_t->BitField.fields[i];
			if (fe == nullptr) continue;
			FieldDef fd;
			fd.name = odin_str(fe->token.string);
			fd.type = lower_type(fe->type, pos);
			fields.push_back(std::move(fd));
		}
		prog->structs[idx].fields = std::move(fields);
		return vir_t;
	}

	Type register_struct(::Type *named_t, ::Type *struct_t, const SourcePos &pos) {
		::Type *key = named_t != nullptr ? named_t : struct_t;
		std::unordered_map<::Type *, Type>::const_iterator cit = type_cache.find(key);
		if (cit != type_cache.end()) {
			return cit->second;
		}
		if (named_t == nullptr) {
			std::unordered_map<::Type *, Type>::const_iterator bit = type_cache.find(struct_t);
			if (bit != type_cache.end()) {
				return bit->second;
			}
		}

		std::string base_name;
		std::string pkg_name;
		if (named_t != nullptr && named_t->kind == ::Type_Named) {
			base_name = odin_str(named_t->Named.name);
			pkg_name = get_entity_pkg_name(named_t->Named.type_name);
		}
		if (struct_t != nullptr && struct_t->Struct.is_poly_specialized) {
			base_name += type_hash_suffix(named_t != nullptr ? named_t : struct_t);
		}
		std::string sname = alloc_unique_name(base_name, pkg_name, &used_struct_names);
		Type vir_t = Type::make_struct(sname);
		type_cache[key] = vir_t;
		if (named_t != nullptr) {
			type_cache[struct_t] = vir_t;
		}

		size_t idx = prog->structs.size();
		StructDef sdef;
		sdef.name = sname;
		sdef.binder = "it";
		prog->structs.push_back(sdef);
		prog->struct_index[sname] = idx;

		std::vector<::Ast *> field_type_asts;
		if (struct_t->Struct.node != nullptr && struct_t->Struct.node->kind == ::Ast_StructType) {
			for (isize i = 0; i < struct_t->Struct.node->StructType.fields.count; i++) {
				::Ast *af = struct_t->Struct.node->StructType.fields[i];
				if (af == nullptr || af->kind != ::Ast_Field) continue;
				isize n = af->Field.names.count > 0 ? af->Field.names.count : 1;
				for (isize k = 0; k < n; k++) {
					field_type_asts.push_back(af->Field.type);
				}
			}
		}

		std::vector<FieldDef> fields;
		FuncCtx struct_ctx;
		struct_ctx.in_contract = true;
		for (isize i = 0; i < struct_t->Struct.fields.count; i++) {
			::Entity *fe = struct_t->Struct.fields[i];
			if (fe == nullptr) continue;
			FieldDef fd;
			fd.name = odin_str(fe->token.string);
			fd.type = lower_type(fe->type, pos);
			fd.is_ghost = ::verify_is_ghost_entity(fe);
			::Ast *ft_ast = (size_t)i < field_type_asts.size() ? field_type_asts[(size_t)i] : nullptr;
			std::vector<ExprPtr> refs;
			extract_type_and_ast_refinements(fe->type, ft_ast, "it", fd.type, &refs, &struct_ctx);
			for (size_t r = 0; r < refs.size(); r++) {
				fd.refinement = conjoin(fd.refinement, refs[r], pos);
			}
			if (!fd.name.empty()) {
				struct_ctx.local_vars[fd.name] = fd.type;
				struct_ctx.local_odin_types[fd.name] = fe->type;
			}
			fields.push_back(std::move(fd));
		}
		prog->structs[idx].fields = std::move(fields);

		std::vector<::VerifyClauseList *> clause_lists;
		collect_unique_clause_lists(named_t, struct_t, named_t != nullptr ? named_t->Named.type_name : nullptr, struct_t->Struct.node, &clause_lists);

		std::string canonical_binder;
		std::vector<ExprPtr> invariants;
		for (size_t c = 0; c < clause_lists.size(); c++) {
			::VerifyClauseList *cl = clause_lists[c];
			for (isize i = 0; i < cl->items.count; i++) {
				const ::VerifyClause &item = cl->items[i];
				if (item.kind != ::VerifyClause_Refine && item.kind != ::VerifyClause_Inv) continue;
				if (item.expr == nullptr) continue;
				std::string bname = (item.binder.kind == ::Token_Ident && item.binder.string.len > 0)
					? odin_str(item.binder.string)
					: std::string("it");
				if (canonical_binder.empty()) {
					canonical_binder = bname;
				}
				FuncCtx ctx;
				ctx.in_contract = true;
				ctx.local_vars[bname] = vir_t;
				ctx.local_odin_types[bname] = named_t != nullptr ? named_t : struct_t;
				for (isize fi = 0; fi < struct_t->Struct.fields.count; fi++) {
					::Entity *fe = struct_t->Struct.fields[fi];
					if (fe == nullptr) continue;
					std::string fname = odin_str(fe->token.string);
					if (fname.empty() || fname == bname) continue;
					if ((size_t)fi < prog->structs[idx].fields.size()) {
						ctx.local_vars[fname] = prog->structs[idx].fields[(size_t)fi].type;
					}
					ctx.local_odin_types[fname] = fe->type;
				}
				std::vector<StmtPtr> dummy_stmts;
				ExprPtr inv_e = lower_expr(&ctx, item.expr, nullptr, &dummy_stmts);
				if (inv_e) {
					if (bname != canonical_binder) {
						inv_e = subst_var(inv_e, bname, make_var(canonical_binder, vir_t, inv_e->pos));
					}
					for (size_t fi = 0; fi < prog->structs[idx].fields.size(); fi++) {
						const FieldDef &fd = prog->structs[idx].fields[fi];
						if (fd.name.empty() || fd.name == canonical_binder) continue;
						ExprPtr fget = make_struct_get(make_var(canonical_binder, vir_t, inv_e->pos), fd.name, fd.type, inv_e->pos);
						inv_e = subst_var(inv_e, fd.name, fget);
					}
					invariants.push_back(inv_e);
				}
			}
		}
		if (!canonical_binder.empty()) {
			prog->structs[idx].binder = canonical_binder;
		}
		prog->structs[idx].invariants = std::move(invariants);
		return vir_t;
	}

	Type register_enum(::Type *named_t, ::Type *enum_t, const SourcePos &pos) {
		::Type *key = named_t != nullptr ? named_t : enum_t;
		std::unordered_map<::Type *, Type>::const_iterator cit = type_cache.find(key);
		if (cit != type_cache.end()) {
			return cit->second;
		}
		if (named_t == nullptr) {
			std::unordered_map<::Type *, Type>::const_iterator bit = type_cache.find(enum_t);
			if (bit != type_cache.end()) {
				return bit->second;
			}
		}

		std::string base_name;
		std::string pkg_name;
		if (named_t != nullptr && named_t->kind == ::Type_Named) {
			base_name = odin_str(named_t->Named.name);
			pkg_name = get_entity_pkg_name(named_t->Named.type_name);
		}
		std::string ename = alloc_unique_name(base_name, pkg_name, &used_enum_names);

		uint32_t width = target_int_bits();
		bool is_signed = true;
		if (enum_t->Enum.base_type != nullptr) {
			Type bt = lower_type(enum_t->Enum.base_type, pos);
			if (is_bv_like(bt)) {
				width = bv_width_of(bt);
				is_signed = bv_signed_of(bt);
			}
		}

		Type vir_t = Type::make_enum(ename, width, is_signed);
		type_cache[key] = vir_t;
		if (named_t != nullptr) {
			type_cache[enum_t] = vir_t;
		}

		EnumDef edef;
		edef.name = ename;
		edef.bv_width = width;
		edef.is_signed = is_signed;
		for (isize i = 0; i < enum_t->Enum.fields.count; i++) {
			::Entity *fe = enum_t->Enum.fields[i];
			if (fe == nullptr || fe->kind != ::Entity_Constant) continue;
			EnumVariant ev;
			ev.name = odin_str(fe->token.string);
			if (fe->Constant.value.kind == ::ExactValue_Integer) {
				ev.value = bigint_to_i64(&fe->Constant.value.value_integer);
			} else {
				ev.value = (int64_t)i;
			}
			edef.variants.push_back(std::move(ev));
		}

		size_t idx = prog->enums.size();
		prog->enums.push_back(std::move(edef));
		prog->enum_index[ename] = idx;
		return vir_t;
	}

	Type register_union(::Type *named_t, ::Type *union_t, const SourcePos &pos) {
		::Type *key = named_t != nullptr ? named_t : union_t;
		std::unordered_map<::Type *, Type>::const_iterator cit = type_cache.find(key);
		if (cit != type_cache.end()) {
			return cit->second;
		}
		if (named_t == nullptr) {
			std::unordered_map<::Type *, Type>::const_iterator bit = type_cache.find(union_t);
			if (bit != type_cache.end()) {
				return bit->second;
			}
		}

		std::string base_name;
		std::string pkg_name;
		if (named_t != nullptr && named_t->kind == ::Type_Named) {
			base_name = odin_str(named_t->Named.name);
			pkg_name = get_entity_pkg_name(named_t->Named.type_name);
		}
		if (union_t != nullptr && union_t->Union.is_poly_specialized) {
			base_name += type_hash_suffix(named_t != nullptr ? named_t : union_t);
		}
		std::string uname = alloc_unique_name(base_name, pkg_name, &used_union_names);
		Type vir_t = Type::make_union(uname);
		type_cache[key] = vir_t;
		if (named_t != nullptr) {
			type_cache[union_t] = vir_t;
		}

		size_t idx = prog->unions.size();
		UnionDef udef;
		udef.name = uname;
		prog->unions.push_back(udef);
		prog->union_index[uname] = idx;

		std::vector<Type> variants;
		std::vector<ExprPtr> variant_refs;
		if (union_t->Union.kind != ::UnionType_no_nil) {
			variants.push_back(Type::make_unit());
			variant_refs.push_back(nullptr);
		}
		for (isize i = 0; i < union_t->Union.variants.count; i++) {
			Type vt = lower_type(union_t->Union.variants[i], pos);
			variants.push_back(vt);
			::Ast *var_ast = (union_t->Union.node != nullptr && union_t->Union.node->kind == ::Ast_UnionType &&
			                  i < union_t->Union.node->UnionType.variants.count)
				? union_t->Union.node->UnionType.variants[i]
				: nullptr;
			std::vector<ExprPtr> refs;
			extract_type_and_ast_refinements(union_t->Union.variants[i], var_ast, "it", vt, &refs);
			ExprPtr vref;
			for (size_t r = 0; r < refs.size(); r++) {
				vref = conjoin(vref, refs[r], pos);
			}
			variant_refs.push_back(vref);
		}
		prog->unions[idx].variants = std::move(variants);
		prog->unions[idx].variant_refinements = std::move(variant_refs);
		return vir_t;
	}

	void collect_unique_clause_lists(
		::Type *t1,
		::Type *t2,
		::Entity *e,
		::Ast *node,
		std::vector<::VerifyClauseList *> *out
	) {
		std::unordered_set<::VerifyClauseList *> seen;
		auto add = [&](::VerifyClauseList *cl) {
			if (cl != nullptr && seen.insert(cl).second) {
				out->push_back(cl);
			}
		};
		for (::Type *cur = t1; cur != nullptr && cur->kind == ::Type_Named; cur = cur->Named.base) {
			add(::verify_get_type_clauses(cur));
			if (cur->Named.type_name != nullptr) {
				add(::verify_get_entity_clauses(cur->Named.type_name));
			}
			if (cur == cur->Named.base) break;
		}
		if (t2 != nullptr) add(::verify_get_type_clauses(t2));
		if (e != nullptr) add(::verify_get_entity_clauses(e));
		if (node != nullptr) {
			add(::verify_get_ast_clauses(node));
			if (node->kind == ::Ast_DistinctType) {
				add(::verify_get_ast_clauses(node->DistinctType.type));
			} else if (node->kind == ::Ast_HelperType) {
				add(::verify_get_ast_clauses(node->HelperType.type));
			}
		}
	}

	void extract_clause_list_refinements(
		::VerifyClauseList *cl,
		::Type *odin_t,
		const std::string &var_name,
		const Type &vir_t,
		std::vector<ExprPtr> *out,
		FuncCtx *enclosing_ctx = nullptr
	) {
		if (cl == nullptr) return;
		for (isize i = 0; i < cl->items.count; i++) {
			const ::VerifyClause &item = cl->items[i];
			if (item.kind != ::VerifyClause_Refine) continue;
			if (item.expr == nullptr) continue;
			std::string bname = (item.binder.kind == ::Token_Ident && item.binder.string.len > 0)
				? odin_str(item.binder.string)
				: std::string("it");
			FuncCtx ctx;
			if (enclosing_ctx != nullptr) {
				ctx = *enclosing_ctx;
			}
			ctx.in_contract = true;
			ctx.local_vars[bname] = vir_t;
			ctx.local_odin_types[bname] = odin_t;
			if (vir_t.kind == TY_REF) {
				ctx.local_vars[bname + "$is_nil"] = Type::make_bool();
			}
			std::vector<StmtPtr> dummy_stmts;
			ExprPtr pred = lower_expr(&ctx, item.expr, nullptr, &dummy_stmts);
			if (pred) {
				if (bname != var_name) {
					pred = subst_var(pred, bname, make_var(var_name, vir_t, pred->pos));
					if (vir_t.kind == TY_REF) {
						pred = subst_var(pred, bname + "$is_nil", make_var(var_name + "$is_nil", Type::make_bool(), pred->pos));
					}
				}
				out->push_back(pred);
			}
		}
	}

	void extract_container_elem_refinements(
		::Type *odin_t,
		::Ast *type_ast,
		const Type &vir_t,
		ExprPtr *out_elem_ref,
		ExprPtr *out_key_ref,
		FuncCtx *enclosing_ctx = nullptr
	) {
		if (type_ast == nullptr) return;
		::Ast *ut = ::unparen_expr(type_ast);
		if (ut == nullptr) return;
		::VerifyDepTypeInst *dep_inst = ::verify_get_ast_dep_type_inst(ut);
		if (dep_inst != nullptr && dep_inst->resolved_type_ast != nullptr) {
			ut = ::unparen_expr(dep_inst->resolved_type_ast);
			if (ut == nullptr) return;
		}
		::Type *bt = odin_t != nullptr ? ::base_type(odin_t) : nullptr;
		if (ut->kind == ::Ast_PointerType && ut->PointerType.type != nullptr && bt != nullptr && bt->kind == ::Type_Pointer) {
			extract_container_elem_refinements(bt->Pointer.elem, ut->PointerType.type, unwrap_ref(vir_t), out_elem_ref, out_key_ref, enclosing_ctx);
			return;
		}
		SourcePos pos = make_ast_pos(ut);
		if (ut->kind == ::Ast_ArrayType && ut->ArrayType.elem != nullptr && vir_t.elem) {
			::Type *elem_odin_t = (bt != nullptr && bt->kind == ::Type_Slice) ? bt->Slice.elem
				: ((bt != nullptr && bt->kind == ::Type_Array) ? bt->Array.elem : nullptr);
			std::vector<ExprPtr> elem_preds;
			extract_type_and_ast_refinements(elem_odin_t, ut->ArrayType.elem, "it", *vir_t.elem, &elem_preds, enclosing_ctx);
			for (size_t k = 0; k < elem_preds.size(); k++) {
				if (out_elem_ref) *out_elem_ref = conjoin(*out_elem_ref, elem_preds[k], pos);
			}
		} else if (ut->kind == ::Ast_DynamicArrayType && ut->DynamicArrayType.elem != nullptr && vir_t.elem) {
			::Type *elem_odin_t = (bt != nullptr && bt->kind == ::Type_DynamicArray) ? bt->DynamicArray.elem : nullptr;
			std::vector<ExprPtr> elem_preds;
			extract_type_and_ast_refinements(elem_odin_t, ut->DynamicArrayType.elem, "it", *vir_t.elem, &elem_preds, enclosing_ctx);
			for (size_t k = 0; k < elem_preds.size(); k++) {
				if (out_elem_ref) *out_elem_ref = conjoin(*out_elem_ref, elem_preds[k], pos);
			}
		} else if (ut->kind == ::Ast_MapType && bt != nullptr && bt->kind == ::Type_Map) {
			if (ut->MapType.value != nullptr && vir_t.elem) {
				std::vector<ExprPtr> val_preds;
				extract_type_and_ast_refinements(bt->Map.value, ut->MapType.value, "it", *vir_t.elem, &val_preds, enclosing_ctx);
				for (size_t k = 0; k < val_preds.size(); k++) {
					if (out_elem_ref) *out_elem_ref = conjoin(*out_elem_ref, val_preds[k], pos);
				}
			}
			if (ut->MapType.key != nullptr && vir_t.key) {
				std::vector<ExprPtr> key_preds;
				extract_type_and_ast_refinements(bt->Map.key, ut->MapType.key, "it", *vir_t.key, &key_preds, enclosing_ctx);
				for (size_t k = 0; k < key_preds.size(); k++) {
					if (out_key_ref) *out_key_ref = conjoin(*out_key_ref, key_preds[k], pos);
				}
			}
		}
	}

	void extract_type_and_ast_refinements(
		::Type *odin_t,
		::Ast *type_ast,
		const std::string &var_name,
		const Type &vir_t,
		std::vector<ExprPtr> *out,
		FuncCtx *enclosing_ctx = nullptr
	) {
		std::vector<::VerifyClauseList *> lists;
		::Entity *type_ent = nullptr;
		::VerifyDepTypeInst *dep_inst = nullptr;
		::Ast *eff_type_ast = type_ast;
		if (type_ast != nullptr) {
			::Ast *ut = ::unparen_expr(type_ast);
			if (ut != nullptr) {
				dep_inst = ::verify_get_ast_dep_type_inst(ut);
				if (dep_inst != nullptr && dep_inst->resolved_type_ast != nullptr) {
					eff_type_ast = dep_inst->resolved_type_ast;
				}
				type_ent = ::entity_of_node(ut);
				if (type_ent == nullptr && ut->kind == ::Ast_SelectorExpr && ut->SelectorExpr.selector != nullptr) {
					type_ent = ::entity_of_node(ut->SelectorExpr.selector);
				}
			}
		}
		if (dep_inst != nullptr && dep_inst->dep_type != nullptr) {
			::VerifyDepType *dt = dep_inst->dep_type;
			::VerifyClauseList *dcl = dep_inst->inst_clauses != nullptr ? dep_inst->inst_clauses : dt->clauses;
			if (dcl != nullptr) {
				std::vector<ExprPtr> arg_exprs;
				FuncCtx arg_ctx;
				if (enclosing_ctx != nullptr) {
					arg_ctx = *enclosing_ctx;
				}
				arg_ctx.in_contract = true;
				std::vector<StmtPtr> dummy_arg_stmts;
				for (isize ai = 0; ai < dep_inst->args.count && ai < dt->params.count; ai++) {
					if (dt->params[ai].is_type_param) {
						arg_exprs.push_back(nullptr);
					} else {
						ExprPtr ae = lower_expr(&arg_ctx, dep_inst->args[ai], nullptr, &dummy_arg_stmts);
						arg_exprs.push_back(ae);
					}
				}
				for (isize ci = 0; ci < dcl->items.count; ci++) {
					const ::VerifyClause &item = dcl->items[ci];
					if (item.kind != ::VerifyClause_Refine || item.expr == nullptr) continue;
					std::string bname = (item.binder.kind == ::Token_Ident && item.binder.string.len > 0)
						? odin_str(item.binder.string)
						: std::string("it");
					FuncCtx dctx;
					dctx.in_contract = true;
					dctx.local_vars[bname] = vir_t;
					dctx.local_odin_types[bname] = odin_t;
					if (vir_t.kind == TY_REF) {
						dctx.local_vars[bname + "$is_nil"] = Type::make_bool();
					}
					for (isize pi = 0; pi < dt->params.count; pi++) {
						if (dt->params[pi].is_type_param) continue;
						std::string dpn = odin_str(dt->params[pi].name.string);
						::Type *param_ot = (pi < dep_inst->arg_types.count && dep_inst->arg_types[pi] != nullptr)
							? dep_inst->arg_types[pi]
							: dt->params[pi].checked_type;
						Type dpt = param_ot != nullptr
							? lower_type(param_ot, make_pos(dt->params[pi].name.pos))
							: ((size_t)pi < arg_exprs.size() && arg_exprs[(size_t)pi] ? arg_exprs[(size_t)pi]->type : Type::make_bv(64, false));
						dctx.local_vars[dpn] = dpt;
						dctx.local_odin_types[dpn] = param_ot;
					}
					std::vector<StmtPtr> dummy_stmts;
					ExprPtr pred = lower_expr(&dctx, item.expr, nullptr, &dummy_stmts);
					if (pred) {
						if (bname != var_name) {
							pred = subst_var(pred, bname, make_var(var_name, vir_t, pred->pos));
							if (vir_t.kind == TY_REF) {
								pred = subst_var(pred, bname + "$is_nil", make_var(var_name + "$is_nil", Type::make_bool(), pred->pos));
							}
						}
						for (isize pi = 0; pi < dt->params.count && (size_t)pi < arg_exprs.size(); pi++) {
							if (dt->params[pi].is_type_param || !arg_exprs[(size_t)pi]) continue;
							std::string dpn = odin_str(dt->params[pi].name.string);
							pred = subst_var(pred, dpn, arg_exprs[(size_t)pi]);
						}
						out->push_back(pred);
					}
				}
			}
		}
		::Type *bt = odin_t != nullptr ? ::base_type(odin_t) : nullptr;
		if (bt == nullptr || bt->kind != ::Type_Struct) {
			collect_unique_clause_lists(odin_t, nullptr, type_ent, type_ast, &lists);
		} else if (type_ast != nullptr) {
			::VerifyClauseList *acl = ::verify_get_ast_clauses(type_ast);
			if (acl != nullptr) lists.push_back(acl);
			if (type_ent != nullptr) {
				::VerifyClauseList *ecl = ::verify_get_entity_clauses(type_ent);
				if (ecl != nullptr && ecl != acl) {
					bool already_on_struct = (::verify_get_type_clauses(bt) == ecl);
					if (!already_on_struct) lists.push_back(ecl);
				}
			}
		}
		for (size_t i = 0; i < lists.size(); i++) {
			extract_clause_list_refinements(lists[i], odin_t, var_name, vir_t, out, enclosing_ctx);
		}

		if (eff_type_ast != nullptr) {
			::Ast *ueff = ::unparen_expr(eff_type_ast);
			if (ueff != nullptr && (ueff->kind == ::Ast_ArrayType || ueff->kind == ::Ast_DynamicArrayType) && vir_t.elem) {
				::Ast *elem_ast = ueff->kind == ::Ast_ArrayType ? ueff->ArrayType.elem : ueff->DynamicArrayType.elem;
				if (elem_ast != nullptr) {
					SourcePos pos = make_ast_pos(ueff);
					::Type *elem_odin_t = (bt != nullptr && bt->kind == ::Type_Slice) ? bt->Slice.elem
						: ((bt != nullptr && bt->kind == ::Type_Array) ? bt->Array.elem
						: ((bt != nullptr && bt->kind == ::Type_DynamicArray) ? bt->DynamicArray.elem : nullptr));
					std::vector<ExprPtr> elem_preds;
					extract_type_and_ast_refinements(elem_odin_t, elem_ast, "__elem", *vir_t.elem, &elem_preds, enclosing_ctx);
					if (!elem_preds.empty()) {
						std::string idx_name = fresh_tmp("qi");
						ExprPtr idx_var = make_var(idx_name, Type::make_bv(64, true), pos);
						ExprPtr elem_access = make_slice_get(make_var(var_name, vir_t, pos), idx_var, *vir_t.elem, pos);
						for (size_t k = 0; k < elem_preds.size(); k++) {
							ExprPtr body = subst_var(elem_preds[k], "__elem", elem_access);
							ExprPtr q = std::make_shared<Expr>();
							q->kind = EX_FORALL;
							q->type = Type::make_bool();
							q->binder = idx_name;
							q->binder_type = Type::make_bv(64, true);
							q->is_range_quant = true;
							q->range_inclusive = false;
							q->pos = pos;
							q->args.push_back(make_bv(0, 0, 64, true, pos));
							if (vir_t.kind == TY_FIXED_ARRAY) {
								q->args.push_back(make_bv(0, vir_t.array_len, 64, true, pos));
							} else {
								q->args.push_back(make_slice_len(make_var(var_name, vir_t, pos), pos));
							}
							q->args.push_back(body);
							out->push_back(q);
						}
					}
				}
			} else if (ueff != nullptr && ueff->kind == ::Ast_MapType && bt != nullptr && bt->kind == ::Type_Map && vir_t.key && vir_t.elem) {
				SourcePos pos = make_ast_pos(ueff);
				if (ueff->MapType.value != nullptr) {
					std::vector<ExprPtr> val_preds;
					extract_type_and_ast_refinements(bt->Map.value, ueff->MapType.value, "__mval", *vir_t.elem, &val_preds, enclosing_ctx);
					if (!val_preds.empty()) {
						std::string kname = fresh_tmp("qk");
						ExprPtr kvar = make_var(kname, *vir_t.key, pos);
						ExprPtr mvar = make_var(var_name, vir_t, pos);
						ExprPtr has_k = make_map_has(mvar, kvar, pos);
						ExprPtr get_k = make_map_get(mvar, kvar, *vir_t.elem, pos);
						for (size_t k = 0; k < val_preds.size(); k++) {
							ExprPtr body = make_binary(BOP_IMPLIES, has_k, subst_var(val_preds[k], "__mval", get_k), Type::make_bool(), false, pos);
							ExprPtr q = std::make_shared<Expr>();
							q->kind = EX_FORALL;
							q->type = Type::make_bool();
							q->binder = kname;
							q->binder_type = *vir_t.key;
							q->is_range_quant = false;
							q->pos = pos;
							q->args.push_back(body);
							out->push_back(q);
						}
					}
				}
				if (ueff->MapType.key != nullptr) {
					std::vector<ExprPtr> key_preds;
					extract_type_and_ast_refinements(bt->Map.key, ueff->MapType.key, "__mkey", *vir_t.key, &key_preds, enclosing_ctx);
					if (!key_preds.empty()) {
						std::string kname = fresh_tmp("qk");
						ExprPtr kvar = make_var(kname, *vir_t.key, pos);
						ExprPtr mvar = make_var(var_name, vir_t, pos);
						ExprPtr has_k = make_map_has(mvar, kvar, pos);
						for (size_t k = 0; k < key_preds.size(); k++) {
							ExprPtr body = make_binary(BOP_IMPLIES, has_k, subst_var(key_preds[k], "__mkey", kvar), Type::make_bool(), false, pos);
							ExprPtr q = std::make_shared<Expr>();
							q->kind = EX_FORALL;
							q->type = Type::make_bool();
							q->binder = kname;
							q->binder_type = *vir_t.key;
							q->is_range_quant = false;
							q->pos = pos;
							q->args.push_back(body);
							out->push_back(q);
						}
					}
				}
			}
		}
	}

	ExprPtr try_wrap_into_union(const ExprPtr &e, const Type &src, const Type &dst, const SourcePos &pos, int depth = 0) {
		if (depth >= 4 || dst.kind != TY_UNION) return nullptr;
		const UnionDef *udef = prog->find_union(dst.name);
		if (!udef) return nullptr;
		for (size_t i = 0; i < udef->variants.size(); i++) {
			if (udef->variants[i].equals(src)) {
				return make_union_mk(dst, (int)i, e, pos);
			}
		}
		if (src.kind == TY_UNIT && !udef->variants.empty() && udef->variants[0].kind == TY_UNIT) {
			return make_union_mk(dst, 0, e, pos);
		}
		for (size_t i = 0; i < udef->variants.size(); i++) {
			if (udef->variants[i].kind == TY_UNION) {
				ExprPtr inner = try_wrap_into_union(e, src, udef->variants[i], pos, depth + 1);
				if (inner) {
					return make_union_mk(dst, (int)i, inner, pos);
				}
			}
		}
		return nullptr;
	}

	ExprPtr lower_proc_value(::Entity *e, const SourcePos &pos) {
		std::unordered_map<::Entity *, uint64_t>::const_iterator it = proc_value_ids.find(e);
		uint64_t tag = 0;
		if (it != proc_value_ids.end()) {
			tag = it->second;
		} else {
			tag = (uint64_t)proc_value_ids.size() + 1;
			proc_value_ids[e] = tag;
		}
		return make_bv(0, tag, target_ptr_bits(), false, pos);
	}

	std::string extract_raw_view_backing(FuncCtx *ctx, ::Ast *ast) {
		::Ast *u = ::unparen_expr(ast);
		if (u == nullptr) return "";
		if (u->kind == ::Ast_CallExpr && u->CallExpr.args.count >= 1) {
			::Ast *proc_u = ::unparen_expr(u->CallExpr.proc);
			if (proc_u != nullptr && proc_u->tav.mode == ::Addressing_Builtin) {
				::Entity *be = ::entity_of_node(proc_u);
				if (be != nullptr && be->kind == ::Entity_Builtin && be->Builtin.id == ::BuiltinProc_raw_data) {
					u = ::unparen_expr(u->CallExpr.args[0]);
				}
			}
		}
		while (u != nullptr) {
			u = ::unparen_expr(u);
			if (u == nullptr) break;
			if (u->kind == ::Ast_Ident) {
				std::string name = odin_str(u->Ident.token.string);
				if (ctx->local_vars.count(name) > 0) return name;
				return "";
			}
			if (u->kind == ::Ast_SliceExpr) {
				u = u->SliceExpr.expr;
			} else if (u->kind == ::Ast_DerefExpr) {
				u = u->DerefExpr.expr;
			} else if (u->kind == ::Ast_SelectorExpr) {
				u = u->SelectorExpr.expr;
			} else if (u->kind == ::Ast_IndexExpr) {
				u = u->IndexExpr.expr;
			} else if (u->kind == ::Ast_UnaryExpr && u->UnaryExpr.op.kind == ::Token_And) {
				u = u->UnaryExpr.expr;
			} else {
				break;
			}
		}
		return "";
	}

	ExprPtr try_lower_ptr_reinterpret_cast(
		FuncCtx *ctx,
		::Ast *src_ast,
		const ExprPtr &src_expr,
		::Type *dst_ot,
		const Type &dst,
		std::vector<StmtPtr> *stmts,
		const SourcePos &pos
	) {
		if (!src_expr || dst.kind != TY_REF) return nullptr;
		const Type &src_u = unwrap_ref(src_expr->type);
		const Type &dst_u = unwrap_ref(dst);
		if (src_u.equals(dst_u)) return nullptr;

		::Type *dst_bt = dst_ot != nullptr ? ::base_type(dst_ot) : nullptr;
		::Type *dst_elem_ot = (dst_bt != nullptr && dst_bt->kind == ::Type_Pointer) ? dst_bt->Pointer.elem : nullptr;

		if (src_u.kind == TY_SLICE || src_u.kind == TY_DYN_ARRAY || src_u.kind == TY_FIXED_ARRAY) {
			::Type *src_ot = src_ast != nullptr ? ::type_of_expr(src_ast) : nullptr;
			::Type *src_bt = src_ot != nullptr ? ::base_type(src_ot) : nullptr;
			::Type *src_elem_ot = nullptr;
			if (src_bt != nullptr) {
				if (src_bt->kind == ::Type_MultiPointer) src_elem_ot = src_bt->MultiPointer.elem;
				else if (src_bt->kind == ::Type_Slice) src_elem_ot = src_bt->Slice.elem;
				else if (src_bt->kind == ::Type_DynamicArray) src_elem_ot = src_bt->DynamicArray.elem;
				else if (src_bt->kind == ::Type_Array) src_elem_ot = src_bt->Array.elem;
			}
			i64 dst_size = dst_elem_ot != nullptr ? ::type_size_of(dst_elem_ot) : 0;
			i64 elem_size = src_elem_ot != nullptr ? ::type_size_of(src_elem_ot) : 1;
			ExprPtr slen = (src_u.kind == TY_FIXED_ARRAY)
				? make_bv(0, src_u.array_len, target_int_bits(), true, pos)
				: make_slice_len(src_expr, pos);
			if (dst_size > 0 && elem_size > 0 && !ctx->in_contract && stmts != nullptr) {
				i64 req_elems = (dst_size + elem_size - 1) / elem_size;
				ExprPtr need = make_bv(0, (uint64_t)req_elems, target_int_bits(), true, pos);
				ExprPtr cond = make_binary(BOP_SGE, slen, need, Type::make_bool(), false, pos);
				stmts->push_back(make_assert_stmt(
					OB_SLICE_BOUNDS,
					ctx->fn ? ctx->fn->name : "",
					"pointer cast from slice/raw_data requires buffer of at least " + std::to_string(dst_size) + " bytes",
					cond,
					pos
				));
			}
			if (stmts == nullptr || ctx->in_contract) {
				ExprPtr a = std::make_shared<Expr>();
				a->kind = EX_ANY;
				a->type = dst;
				a->pos = pos;
				return a;
			}
			std::string rv = fresh_tmp("ptr_cast");
			ctx->local_vars[rv] = dst;
			ctx->local_vars[rv + "$is_nil"] = Type::make_bool();
			stmts->push_back(make_havoc_stmt(rv, dst, pos));
			ExprPtr is_nil_e = (dst_size > 0 && elem_size > 0)
				? make_bool(false, pos)
				: make_binary(BOP_EQ, slen, make_bv(0, 0, target_int_bits(), true, pos), Type::make_bool(), false, pos);
			stmts->push_back(make_assign_stmt(rv + "$is_nil", Type::make_bool(), is_nil_e, pos));
			std::string backing = extract_raw_view_backing(ctx, src_ast);
			if (!backing.empty()) {
				ctx->raw_slice_views[rv] = backing;
			}
			return make_var(rv, dst, pos);
		}

		if (src_u.kind == TY_BV || src_expr->type.kind == TY_REF) {
			if (stmts == nullptr || ctx->in_contract) {
				ExprPtr a = std::make_shared<Expr>();
				a->kind = EX_ANY;
				a->type = dst;
				a->pos = pos;
				return a;
			}
			std::string rv = fresh_tmp("ptr_cast");
			ctx->local_vars[rv] = dst;
			ctx->local_vars[rv + "$is_nil"] = Type::make_bool();
			stmts->push_back(make_havoc_stmt(rv, dst, pos));
			ExprPtr is_nil_e;
			if (src_expr->type.kind == TY_REF) {
				if (src_expr->kind == EX_VAR && !src_expr->name.empty()) {
					std::string snil = src_expr->name + "$is_nil";
					if (ctx->local_vars.count(snil) == 0) {
						ctx->local_vars[snil] = Type::make_bool();
					}
					is_nil_e = make_var(snil, Type::make_bool(), pos);
				} else {
					is_nil_e = make_bool(false, pos);
				}
				if (src_expr->kind == EX_VAR && !src_expr->name.empty()) {
					std::unordered_map<std::string, std::string>::const_iterator vit = ctx->raw_slice_views.find(src_expr->name);
					if (vit != ctx->raw_slice_views.end()) {
						ctx->raw_slice_views[rv] = vit->second;
					} else if (ctx->local_vars.count(src_expr->name) > 0) {
						ctx->raw_slice_views[rv] = src_expr->name;
					}
				}
			} else {
				uint32_t sw = bv_width_of(src_u);
				is_nil_e = make_binary(BOP_EQ, src_expr, make_bv(0, 0, sw, src_u.is_signed, pos), Type::make_bool(), false, pos);
			}
			stmts->push_back(make_assign_stmt(rv + "$is_nil", Type::make_bool(), is_nil_e, pos));
			return make_var(rv, dst, pos);
		}

		return nullptr;
	}

	ExprPtr coerce_to_type(const ExprPtr &e, const Type &dst_in, const SourcePos &pos) {
		if (!e) return nullptr;
		const Type &src = unwrap_ref(e->type);
		const Type &dst = unwrap_ref(dst_in);
		if (src.equals(dst) || dst.kind == TY_UNIT) {
			return e;
		}
		if (dst.kind == TY_UNION) {
			ExprPtr wrapped = try_wrap_into_union(e, src, dst, pos);
			if (wrapped) {
				return wrapped;
			}
		}
		if (e->kind == EX_BV_LIT && is_bv_like(dst)) {
			uint32_t sw = bv_width_of(src);
			uint32_t dw = bv_width_of(dst);
			U128 v = e->bv_val;
			if (src.is_signed && sw < dw && sw > 0) {
				bool sign = (sw <= 64) ? (((v.lo >> (sw - 1)) & 1ULL) != 0) : (((v.hi >> (sw - 65)) & 1ULL) != 0);
				if (sign) {
					if (sw < 64) {
						v.lo |= ~mask64(sw);
						v.hi = ~uint64_t(0);
					} else if (sw == 64) {
						v.hi = ~uint64_t(0);
					} else if (sw < 128) {
						v.hi |= ~mask64(sw - 64);
					}
				}
			}
			v = u128_mask(v, dw);
			ExprPtr res = std::make_shared<Expr>(*e);
			res->type = dst;
			res->bv_val = v;
			return res;
		}
		if (e->kind == EX_BV_LIT && dst.kind == TY_MATH_INT) {
			return make_math_int(e, pos);
		}
		if (dst.kind == TY_BV && !is_bv_like(src) && src.kind != TY_BOOL && src.kind != TY_MATH_INT && src.kind != TY_FLOAT) {
			ExprPtr a = std::make_shared<Expr>();
			a->kind = EX_ANY;
			a->type = dst;
			a->pos = pos;
			return a;
		}
		return make_cast(e, dst, pos);
	}

	ExprPtr widen_index_to_bv64(const ExprPtr &idx, const SourcePos &pos) {
		if (!idx) return make_bv(0, 0, 64, true, pos);
		const Type &t = unwrap_ref(idx->type);
		if (t.kind == TY_BV && t.bv_width == 64) {
			return idx;
		}
		if (t.kind == TY_MATH_INT) {
			return make_cast(idx, Type::make_bv(64, true), pos);
		}
		if (is_bv_like(t)) {
			return coerce_to_type(idx, Type::make_bv(64, bv_signed_of(t)), pos);
		}
		return make_cast(idx, Type::make_bv(64, true), pos);
	}

	void emit_enum_valid_check(FuncCtx *ctx, const ExprPtr &val, const Type &src_in, const Type &dst_in, std::vector<StmtPtr> *stmts, const SourcePos &pos) {
		if (ctx->in_contract || !val || !stmts) return;
		const Type &dst = unwrap_ref(dst_in);
		const Type &src = unwrap_ref(src_in);
		if (dst.kind != TY_ENUM || src.equals(dst)) return;
		const EnumDef *edef = prog->find_enum(dst.name);
		if (!edef || edef->variants.empty()) return;
		ExprPtr disj;
		for (size_t i = 0; i < edef->variants.size(); i++) {
			ExprPtr vlit = make_enum_lit(dst, U128(0, (uint64_t)edef->variants[i].value), pos);
			ExprPtr eq = make_binary(BOP_EQ, val, vlit, Type::make_bool(), false, pos);
			disj = disj ? make_binary(BOP_OR, disj, eq, Type::make_bool(), false, pos) : eq;
		}
		if (disj) {
			stmts->push_back(make_assert_stmt(
				OB_ENUM_VALID,
				ctx->fn ? ctx->fn->name : "",
				"enum validity check for " + edef->name,
				disj,
				pos
			));
		}
	}

	static bool is_nil_ast_node(::Ast *a) {
		::Ast *u = ::unparen_expr(a);
		if (u == nullptr || u->kind != ::Ast_Ident) return false;
		::Entity *e = ::entity_of_node(u);
		if (e != nullptr && e->kind == ::Entity_Nil) return true;
		return odin_str(u->Ident.token.string) == "nil";
	}

	ExprPtr compute_ptr_is_nil_expr(FuncCtx *ctx, ::Ast *rhs_ast, const ExprPtr &rhs_expr, const SourcePos &pos) {
		if (is_nil_ast_node(rhs_ast)) {
			return make_bool(true, pos);
		}
		::Ast *u = ::unparen_expr(rhs_ast);
		if (u != nullptr && u->kind == ::Ast_UnaryExpr && u->UnaryExpr.op.kind == ::Token_And) {
			return make_bool(false, pos);
		}
		if (rhs_expr && rhs_expr->kind == EX_VAR && !rhs_expr->name.empty() && rhs_expr->type.kind == TY_REF) {
			std::string snil = rhs_expr->name + "$is_nil";
			if (ctx->local_vars.count(snil) == 0) {
				ctx->local_vars[snil] = Type::make_bool();
			}
			return make_var(snil, Type::make_bool(), pos);
		}
		return make_bool(false, pos);
	}

	void emit_union_variant_checks(FuncCtx *ctx, const ExprPtr &expr, std::vector<StmtPtr> *stmts, const SourcePos &pos) {
		if (ctx->in_contract || !expr || !stmts || expr->kind != EX_UNION_MK || expr->args.empty()) return;
		const Type &ut = unwrap_ref(expr->type);
		if (ut.kind != TY_UNION) return;
		const UnionDef *udef = prog->find_union(ut.name);
		if (!udef || expr->union_tag < 0 || (size_t)expr->union_tag >= udef->variants.size()) return;
		if ((size_t)expr->union_tag < udef->variant_refinements.size() && udef->variant_refinements[(size_t)expr->union_tag]) {
			emit_refinement_check(
				ctx,
				udef->variant_refinements[(size_t)expr->union_tag],
				"it",
				expr->args[0],
				"union variant refinement for " + udef->name,
				stmts,
				pos
			);
		}
		emit_union_variant_checks(ctx, expr->args[0], stmts, pos);
	}

	void emit_struct_inv_checks(FuncCtx *ctx, const ExprPtr &val, const Type &t_in, std::vector<StmtPtr> *stmts, const SourcePos &pos, int depth = 0) {
		if (ctx->in_contract || !val || !stmts || depth > 4) return;
		const Type &t = unwrap_ref(t_in);
		if (t.kind != TY_STRUCT) return;
		const StructDef *sdef = prog->find_struct(t.name);
		if (!sdef) return;
		for (size_t i = 0; i < sdef->invariants.size(); i++) {
			ExprPtr inst = subst_var(sdef->invariants[i], sdef->binder, val);
			stmts->push_back(make_assert_stmt(
				OB_STRUCT_INV,
				ctx->fn ? ctx->fn->name : "",
				"struct invariant for " + sdef->name,
				inst,
				pos
			));
		}
		for (size_t f = 0; f < sdef->fields.size(); f++) {
			const FieldDef &fd = sdef->fields[f];
			ExprPtr fval = make_struct_get(val, fd.name, fd.type, pos);
			if (fd.refinement) {
				ExprPtr inst = subst_var(fd.refinement, "it", fval);
				if (!fd.name.empty()) {
					inst = subst_var(inst, fd.name, fval);
				}
				for (size_t j = 0; j < f; j++) {
					const FieldDef &prev = sdef->fields[j];
					if (!prev.name.empty()) {
						inst = subst_var(inst, prev.name, make_struct_get(val, prev.name, prev.type, pos));
					}
				}
				stmts->push_back(make_assert_stmt(
					OB_TYPE_REFINE,
					ctx->fn ? ctx->fn->name : "",
					"field refinement for " + sdef->name + "." + fd.name,
					inst,
					pos
				));
			}
			if (unwrap_ref(fd.type).kind == TY_STRUCT) {
				emit_struct_inv_checks(ctx, fval, fd.type, stmts, pos, depth + 1);
			}
		}
	}

	void emit_refinement_check(
		FuncCtx *ctx,
		const ExprPtr &refinement,
		const std::string &binder_var,
		const ExprPtr &val,
		const std::string &label,
		std::vector<StmtPtr> *stmts,
		const SourcePos &pos
	) {
		if (ctx->in_contract || !refinement || !val || !stmts) return;
		ExprPtr inst = subst_var(refinement, binder_var, val);
		stmts->push_back(make_assert_stmt(
			OB_TYPE_REFINE,
			ctx->fn ? ctx->fn->name : "",
			label,
			inst,
			pos
		));
	}

	void emit_slice_bounds_check(FuncCtx *ctx, const ExprPtr &base, const ExprPtr &idx, std::vector<StmtPtr> *stmts, const SourcePos &pos) {
		if (ctx->in_contract || !base || !idx || !stmts) return;
		const Type &st = unwrap_ref(base->type);
		ExprPtr len_e = (st.kind == TY_FIXED_ARRAY)
			? make_bv(0, st.array_len, 64, true, pos)
			: make_slice_len(base, pos);
		const Type &it = unwrap_ref(idx->type);
		ExprPtr cond;
		if (it.kind == TY_MATH_INT) {
			ExprPtr zero = make_int_lit("0", pos);
			ExprPtr len_i = make_math_int(len_e, pos);
			cond = make_binary(
				BOP_AND,
				make_binary(BOP_INT_GE, idx, zero, Type::make_bool(), false, pos),
				make_binary(BOP_INT_LT, idx, len_i, Type::make_bool(), false, pos),
				Type::make_bool(),
				false,
				pos
			);
		} else {
			ExprPtr idx64 = widen_index_to_bv64(idx, pos);
			if (bv_signed_of(it)) {
				ExprPtr ge0 = make_binary(BOP_SGE, idx64, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos);
				ExprPtr ltlen = make_binary(BOP_SLT, idx64, len_e, Type::make_bool(), false, pos);
				cond = make_binary(BOP_AND, ge0, ltlen, Type::make_bool(), false, pos);
			} else {
				ExprPtr len_nonneg = make_binary(BOP_SGE, len_e, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos);
				ExprPtr ltlen = make_binary(BOP_ULT, idx64, len_e, Type::make_bool(), false, pos);
				cond = make_binary(BOP_AND, len_nonneg, ltlen, Type::make_bool(), false, pos);
			}
		}
		stmts->push_back(make_assert_stmt(
			OB_SLICE_BOUNDS,
			ctx->fn ? ctx->fn->name : "",
			"slice index in bounds",
			cond,
			pos
		));
	}

	void emit_shift_bounds_check(FuncCtx *ctx, const ExprPtr &lhs, const ExprPtr &rhs, std::vector<StmtPtr> *stmts, const SourcePos &pos) {
		if (ctx->in_contract || ctx->is_wrapping || !lhs || !rhs || !stmts) return;
		const Type &lt = unwrap_ref(lhs->type);
		const Type &rt = unwrap_ref(rhs->type);
		if (!is_bv_like(lt)) return;
		uint32_t lw = bv_width_of(lt);
		ExprPtr cond;
		if (rt.kind == TY_MATH_INT) {
			ExprPtr ge0 = make_binary(BOP_INT_GE, rhs, make_int_lit("0", pos), Type::make_bool(), false, pos);
			ExprPtr ltw = make_binary(BOP_INT_LT, rhs, make_int_lit(std::to_string(lw), pos), Type::make_bool(), false, pos);
			cond = make_binary(BOP_AND, ge0, ltw, Type::make_bool(), false, pos);
		} else {
			uint32_t rw = bv_width_of(rt);
			bool rs = bv_signed_of(rt);
			uint32_t cw = rw < 32 ? 32 : rw;
			ExprPtr r_cmp = coerce_to_type(rhs, Type::make_bv(cw, rs), pos);
			ExprPtr w_lit = make_bv(0, lw, cw, rs, pos);
			if (rs) {
				ExprPtr ge0 = make_binary(BOP_SGE, r_cmp, make_bv(0, 0, cw, true, pos), Type::make_bool(), false, pos);
				ExprPtr ltw = make_binary(BOP_SLT, r_cmp, w_lit, Type::make_bool(), false, pos);
				cond = make_binary(BOP_AND, ge0, ltw, Type::make_bool(), false, pos);
			} else {
				cond = make_binary(BOP_ULT, r_cmp, w_lit, Type::make_bool(), false, pos);
			}
		}
		stmts->push_back(make_assert_stmt(
			OB_SHIFT_BOUNDS,
			ctx->fn ? ctx->fn->name : "",
			"shift amount within bit width",
			cond,
			pos
		));
	}

	ExprPtr lower_const_exact(const ::ExactValue &val, ::Type *odin_t, const Type *expected_t, const SourcePos &pos, FuncCtx *ctx, std::vector<StmtPtr> *stmts) {
		switch (val.kind) {
		case ::ExactValue_Bool:
			return make_bool(val.value_bool, pos);
		case ::ExactValue_Integer: {
			Type target;
			bool have_target = false;
			if (odin_t != nullptr && odin_t->kind != ::Type_Invalid) {
				::Type *bt = ::base_type(odin_t);
				bool is_untyped = (bt != nullptr && bt->kind == ::Type_Basic && (bt->Basic.flags & ::BasicFlag_Untyped) != 0);
				if (!is_untyped) {
					target = lower_type(odin_t, pos);
					have_target = true;
				}
			}
			if (!have_target && expected_t != nullptr) {
				const Type &et = unwrap_ref(*expected_t);
				if (et.kind == TY_MATH_INT || is_bv_like(et)) {
					target = et;
					have_target = true;
				}
			}
			if (!have_target) {
				target = Type::make_bv(target_int_bits(), true);
			}
			const Type &ut = unwrap_ref(target);
			if (ut.kind == TY_MATH_INT) {
				return make_int_lit(bigint_to_dec(&val.value_integer), pos);
			}
			uint32_t w = bv_width_of(ut);
			U128 u = bigint_to_u128(&val.value_integer, w);
			if (ut.kind == TY_ENUM) {
				return make_enum_lit(ut, u, pos);
			}
			if (ut.kind == TY_BIT_SET) {
				ExprPtr e = make_bv(u.hi, u.lo, w, false, pos);
				e->type = ut;
				return e;
			}
			ExprPtr e = make_bv(u.hi, u.lo, w, ut.is_signed, pos);
			e->type = ut;
			return e;
		}
		case ::ExactValue_Float: {
			uint32_t fw = 64;
			if (odin_t != nullptr && odin_t->kind != ::Type_Invalid) {
				Type ft = lower_type(odin_t, pos);
				if (ft.kind == TY_FLOAT && ft.bv_width > 0) fw = ft.bv_width;
			} else if (expected_t != nullptr && unwrap_ref(*expected_t).kind == TY_FLOAT && unwrap_ref(*expected_t).bv_width > 0) {
				fw = unwrap_ref(*expected_t).bv_width;
			}
			uint64_t bits = 0;
			if (fw == 32) {
				float fv = (float)val.value_float;
				uint32_t u32 = 0;
				memcpy(&u32, &fv, sizeof(u32));
				bits = u32;
			} else {
				double dv = val.value_float;
				memcpy(&bits, &dv, sizeof(bits));
			}
			ExprPtr e = make_bv(0, bits, fw, false, pos);
			e->type = Type::make_float(fw);
			return e;
		}
		case ::ExactValue_Typeid: {
			uint64_t tag = 1;
			if (val.value_typeid != nullptr) {
				::gbString ts = ::type_to_string(val.value_typeid);
				tag = fnv1a_64(std::string(ts));
				::gb_string_free(ts);
			}
			return make_bv(0, tag, target_ptr_bits(), false, pos);
		}
		case ::ExactValue_Pointer:
			return make_bv(0, (uint64_t)val.value_pointer, target_ptr_bits(), false, pos);
		case ::ExactValue_Compound:
			if (val.value_compound != nullptr) {
				Type ct = odin_t != nullptr ? lower_type(odin_t, pos) : (expected_t ? *expected_t : Type::make_unit());
				return lower_compound_lit(ctx, val.value_compound, odin_t, &ct, stmts);
			}
			break;
		case ::ExactValue_String: {
			Type st = Type::make_slice(Type::make_bv(8, false));
			ExprPtr e = std::make_shared<Expr>();
			e->kind = EX_SLICE_MK;
			e->type = st;
			e->pos = pos;
			if (val.value_string.len <= 256) {
				for (isize i = 0; i < val.value_string.len; i++) {
					e->args.push_back(make_bv(0, (uint64_t)val.value_string.text[i], 8, false, pos));
				}
			} else {
				e->bool_val = true;
				e->args.push_back(make_bv(0, (uint64_t)val.value_string.len, 64, true, pos));
			}
			return e;
		}
		default:
			break;
		}
		return nullptr;
	}

	ExprPtr lower_verify_expr(FuncCtx *ctx, ::Ast *node, ::VerifyExprNode *vn, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_pos(vn->token.pos);
		switch (vn->kind) {
		case ::VerifyExpr_Implies: {
			ExprPtr l = lower_expr(ctx, vn->arg0, nullptr, stmts);
			ExprPtr r = lower_expr(ctx, vn->arg1, nullptr, stmts);
			return make_binary(BOP_IMPLIES, l, r, Type::make_bool(), false, pos);
		}
		case ::VerifyExpr_Old: {
			ExprPtr inner = lower_expr(ctx, vn->arg0, expected_t, stmts);
			return make_old(inner, pos);
		}
		case ::VerifyExpr_Int: {
			ExprPtr inner = lower_expr(ctx, vn->arg0, nullptr, stmts);
			return make_math_int(inner, pos);
		}
		case ::VerifyExpr_Forall:
		case ::VerifyExpr_Exists: {
			bool is_forall = (vn->kind == ::VerifyExpr_Forall);
			std::string bname = odin_str(vn->binder.string);
			ExprPtr q = std::make_shared<Expr>();
			q->kind = is_forall ? EX_FORALL : EX_EXISTS;
			q->type = Type::make_bool();
			q->binder = bname;
			q->is_range_quant = vn->is_range_quant;
			q->range_inclusive = vn->range_inclusive;
			q->pos = pos;

			bool prev_contract = ctx->in_contract;
			ctx->in_contract = true;
			bool had_prev = ctx->local_vars.count(bname) > 0;
			Type prev_t = had_prev ? ctx->local_vars[bname] : Type();
			::Type *prev_ot = ctx->local_odin_types.count(bname) > 0 ? ctx->local_odin_types[bname] : nullptr;

			if (vn->is_range_quant) {
				ExprPtr lo = lower_expr(ctx, vn->range_lo, nullptr, stmts);
				ExprPtr hi = lower_expr(ctx, vn->range_hi, nullptr, stmts);
				Type bt = Type::make_bv(target_int_bits(), true);
				::Type *lo_ot = ::type_of_expr(vn->range_lo);
				::Type *hi_ot = ::type_of_expr(vn->range_hi);
				if (lo && lo->type.kind == TY_MATH_INT) {
					bt = Type::make_math_int();
				} else if (hi && hi->type.kind == TY_MATH_INT) {
					bt = Type::make_math_int();
				} else if (lo_ot != nullptr && lo_ot->kind != ::Type_Invalid &&
				           !(::base_type(lo_ot)->kind == ::Type_Basic && (::base_type(lo_ot)->Basic.flags & ::BasicFlag_Untyped))) {
					bt = lower_type(lo_ot, pos);
				} else if (hi_ot != nullptr && hi_ot->kind != ::Type_Invalid &&
				           !(::base_type(hi_ot)->kind == ::Type_Basic && (::base_type(hi_ot)->Basic.flags & ::BasicFlag_Untyped))) {
					bt = lower_type(hi_ot, pos);
				}
				lo = coerce_to_type(lo, bt, pos);
				hi = coerce_to_type(hi, bt, pos);
				q->binder_type = bt;
				ctx->local_vars[bname] = bt;
				ctx->local_odin_types[bname] = nullptr;
				ExprPtr body = lower_expr(ctx, vn->arg0, nullptr, stmts);
				q->args.push_back(lo);
				q->args.push_back(hi);
				q->args.push_back(body);
			} else {
				::Type *ot = ::type_of_expr(vn->type_expr);
				Type bt = lower_type(ot, pos);
				q->binder_type = bt;
				ctx->local_vars[bname] = bt;
				ctx->local_odin_types[bname] = ot;
				ExprPtr body = lower_expr(ctx, vn->arg0, nullptr, stmts);

				std::vector<ExprPtr> refs;
				extract_type_and_ast_refinements(ot, vn->type_expr, bname, bt, &refs);
				const Type &ubt = unwrap_ref(bt);
				if (ubt.kind == TY_STRUCT) {
					const StructDef *sdef = prog->find_struct(ubt.name);
					if (sdef) {
						ExprPtr bvar = make_var(bname, bt, pos);
						for (size_t i = 0; i < sdef->invariants.size(); i++) {
							refs.push_back(subst_var(sdef->invariants[i], sdef->binder, bvar));
						}
					}
				}
				if (!refs.empty()) {
					ExprPtr guard = refs[0];
					for (size_t i = 1; i < refs.size(); i++) {
						guard = conjoin(guard, refs[i], pos);
					}
					if (is_forall) {
						body = make_binary(BOP_IMPLIES, guard, body, Type::make_bool(), false, pos);
					} else {
						body = make_binary(BOP_AND, guard, body, Type::make_bool(), false, pos);
					}
				}
				q->args.push_back(body);
			}

			if (vn->triggers.count > 0) {
				for (isize ti = 0; ti < vn->triggers.count; ti++) {
					std::vector<ExprPtr> grp;
					for (isize tj = 0; tj < vn->triggers[ti].count; tj++) {
						ExprPtr te = lower_expr(ctx, vn->triggers[ti][tj], nullptr, stmts);
						if (te) grp.push_back(te);
					}
					if (!grp.empty()) {
						q->triggers.push_back(std::move(grp));
					}
				}
			}

			if (had_prev) {
				ctx->local_vars[bname] = prev_t;
				ctx->local_odin_types[bname] = prev_ot;
			} else {
				ctx->local_vars.erase(bname);
				ctx->local_odin_types.erase(bname);
			}
			ctx->in_contract = prev_contract;
			return q;
		}
		case ::VerifyExpr_Any: {
			::Type *ot = vn->type_expr != nullptr ? ::type_of_expr(vn->type_expr) : ::type_of_expr(node);
			Type t = lower_type(ot, pos);
			ExprPtr e = std::make_shared<Expr>();
			e->kind = EX_ANY;
			e->type = t;
			e->pos = pos;
			if (vn->max_len_expr != nullptr) {
				::TypeAndValue mtav = ::type_and_value_of_expr(vn->max_len_expr);
				if (mtav.value.kind == ::ExactValue_Integer) {
					U128 ml = bigint_to_u128(&mtav.value.value_integer, 64);
					e->max_len = ml.lo;
				}
			}
			return e;
		}
		case ::VerifyExpr_Ghost:
			return lower_expr(ctx, vn->arg0, expected_t, stmts);
		case ::VerifyExpr_Assert:
		case ::VerifyExpr_Assume:
		case ::VerifyExpr_Reveal:
			report_error(pos, "#assert/#assume/#reveal cannot be used as a value expression");
			return make_bool(true, pos);
		case ::VerifyExpr_None:
			break;
		}
		return make_unit_lit(pos);
	}

	ExprPtr lower_expr(FuncCtx *ctx, ::Ast *node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		if (node == nullptr) {
			return make_unit_lit(SourcePos());
		}
		SourcePos pos = make_ast_pos(node);

		::VerifyExprNode *vn = ::verify_get_ast_expr(node);
		if (vn != nullptr) {
			return lower_verify_expr(ctx, node, vn, expected_t, stmts);
		}

		if (node->kind == ::Ast_ParenExpr) {
			return lower_expr(ctx, node->ParenExpr.expr, expected_t, stmts);
		}

		if (node->kind == ::Ast_TernaryWhenExpr) {
			::TypeAndValue ctav = ::type_and_value_of_expr(node->TernaryWhenExpr.cond);
			if (ctav.value.kind == ::ExactValue_Bool) {
				return lower_expr(ctx, ctav.value.value_bool ? node->TernaryWhenExpr.x : node->TernaryWhenExpr.y, expected_t, stmts);
			}
		}

		if (node->kind != ::Ast_CompoundLit) {
			::TypeAndValue tav = ::type_and_value_of_expr(node);
			if (tav.mode == ::Addressing_Constant && tav.value.kind != ::ExactValue_Invalid) {
				ExprPtr ce = lower_const_exact(tav.value, tav.type, expected_t, pos, ctx, stmts);
				if (ce) return ce;
			}
		}

		switch (node->kind) {
		case ::Ast_Ident:
			return lower_ident(ctx, node, expected_t, stmts);
		case ::Ast_Implicit: {
			if (node->Implicit.kind == ::Token_context) {
				::Type *ot = ::type_of_expr(node);
				Type ct = (ot != nullptr && ot->kind != ::Type_Invalid) ? lower_type(ot, pos) : Type::make_unit();
				std::string cname = "__odin_context";
				if (ctx->local_vars.count(cname) == 0) {
					ctx->local_vars[cname] = ct;
				}
				return make_var(cname, ct, pos);
			}
			return make_unit_lit(pos);
		}
		case ::Ast_Uninit: {
			Type ut = expected_t ? *expected_t : lower_type(::type_of_expr(node), pos);
			if (ut.kind == TY_UNIT) return make_unit_lit(pos);
			ExprPtr a = std::make_shared<Expr>();
			a->kind = EX_ANY;
			a->type = ut;
			a->pos = pos;
			return a;
		}
		case ::Ast_ProcLit: {
			char lbuf[64];
			snprintf(lbuf, sizeof(lbuf), ":%d:%d", pos.line, pos.col);
			uint64_t tag = fnv1a_64("proclit:" + pos.file + std::string(lbuf));
			return make_bv(0, tag, target_ptr_bits(), false, pos);
		}
		case ::Ast_OrReturnExpr:
			return lower_or_return_expr(ctx, node, expected_t, stmts);
		case ::Ast_OrElseExpr:
			return lower_or_else_expr(ctx, node, expected_t, stmts);
		case ::Ast_OrBranchExpr:
			return lower_or_branch_expr(ctx, node, expected_t, stmts);
		case ::Ast_BasicLit:
			return lower_basic_lit_fallback(node, expected_t, pos);
		case ::Ast_ImplicitSelectorExpr:
			return lower_implicit_selector(node, expected_t, pos);
		case ::Ast_SelectorExpr:
			return lower_selector_expr(ctx, node, expected_t, stmts);
		case ::Ast_DerefExpr: {
			ExprPtr inner = lower_expr(ctx, node->DerefExpr.expr, nullptr, stmts);
			if (inner && inner->type.kind == TY_REF && inner->type.elem) {
				ExprPtr copy = std::make_shared<Expr>(*inner);
				copy->type = *inner->type.elem;
				return copy;
			}
			return inner;
		}
		case ::Ast_UnaryExpr:
			return lower_unary_expr(ctx, node, expected_t, stmts);
		case ::Ast_BinaryExpr:
			return lower_binary_expr(ctx, node, expected_t, stmts);
		case ::Ast_TernaryIfExpr:
			return lower_ternary_if(ctx, node, expected_t, stmts);
		case ::Ast_TypeCast: {
			::Type *dst_ot = ::type_of_expr(node);
			Type dst = lower_type(dst_ot, pos);
			ExprPtr inner = lower_expr(ctx, node->TypeCast.expr, &dst, stmts);
			Type src_t = inner ? inner->type : Type::make_unit();
			bool is_transmute = (node->TypeCast.token.kind == ::Token_transmute);
			if (is_transmute) {
				const Type &usrc = unwrap_ref(src_t);
				const Type &udst = unwrap_ref(dst);
				if (usrc.equals(udst)) return inner;
				if ((is_bv_like(usrc) || usrc.kind == TY_FLOAT) && (is_bv_like(udst) || udst.kind == TY_FLOAT)) {
					ExprPtr c = make_cast(inner, udst, pos);
					c->wrapping = true;
					emit_enum_valid_check(ctx, c, src_t, dst, stmts, pos);
					return c;
				}
				ExprPtr a = std::make_shared<Expr>();
				a->kind = EX_ANY;
				a->type = udst;
				a->pos = pos;
				return a;
			}
			ExprPtr ptr_res = try_lower_ptr_reinterpret_cast(ctx, node->TypeCast.expr, inner, dst_ot, dst, stmts, pos);
			if (ptr_res) return ptr_res;
			ExprPtr res = coerce_to_type(inner, dst, pos);
			emit_enum_valid_check(ctx, res, src_t, dst, stmts, pos);
			return res;
		}
		case ::Ast_AutoCast: {
			::Type *dst_ot = ::type_of_expr(node);
			Type dst = lower_type(dst_ot, pos);
			ExprPtr inner = lower_expr(ctx, node->AutoCast.expr, &dst, stmts);
			Type src_t = inner ? inner->type : Type::make_unit();
			ExprPtr ptr_res = try_lower_ptr_reinterpret_cast(ctx, node->AutoCast.expr, inner, dst_ot, dst, stmts, pos);
			if (ptr_res) return ptr_res;
			ExprPtr res = coerce_to_type(inner, dst, pos);
			emit_enum_valid_check(ctx, res, src_t, dst, stmts, pos);
			return res;
		}
		case ::Ast_CallExpr:
			return lower_call_expr(ctx, node, expected_t, stmts);
		case ::Ast_CompoundLit: {
			::Type *ot = ::type_of_expr(node);
			return lower_compound_lit(ctx, node, ot, expected_t, stmts);
		}
		case ::Ast_IndexExpr:
			return lower_index_expr(ctx, node, stmts);
		case ::Ast_SliceExpr:
			return lower_slice_expr(ctx, node, stmts);
		case ::Ast_TypeAssertion:
			return lower_type_assertion(ctx, node, stmts);
		default:
			report_error(pos, std::string("unsupported expression kind in verification lowering: ") + odin_str(::ast_strings[node->kind]));
			return make_unit_lit(pos);
		}
	}

	ExprPtr build_ptr_alias_read(FuncCtx *ctx, const PtrArgTarget &tgt, const SourcePos &pos) {
		if (tgt.root_var.empty() || !tgt.is_exact) return nullptr;
		std::unordered_map<std::string, Type>::const_iterator rit = ctx->local_vars.find(tgt.root_var);
		if (rit == ctx->local_vars.end()) return nullptr;
		ExprPtr cur = make_var(tgt.root_var, unwrap_ref(rit->second), pos);
		for (size_t i = 0; i < tgt.steps.size(); i++) {
			const PtrPathStep &st = tgt.steps[i];
			const Type &bt = unwrap_ref(cur->type);
			if (st.kind == PtrPathStep::STEP_FIELD) {
				Type ft = Type::make_unit();
				if (bt.kind == TY_STRUCT) {
					const StructDef *sdef = prog->find_struct(bt.name);
					if (sdef) {
						for (size_t f = 0; f < sdef->fields.size(); f++) {
							if (sdef->fields[f].name == st.field_name) {
								ft = sdef->fields[f].type;
								break;
							}
						}
					}
				}
				if (ft.kind == TY_UNIT) return nullptr;
				cur = make_struct_get(cur, st.field_name, ft, pos);
			} else if (st.kind == PtrPathStep::STEP_INDEX && st.index_expr) {
				if (!bt.elem) return nullptr;
				cur = make_slice_get(cur, st.index_expr, *bt.elem, pos);
			} else if (st.kind == PtrPathStep::STEP_MAP_KEY && st.index_expr) {
				if (!bt.elem) return nullptr;
				cur = make_map_get(cur, st.index_expr, *bt.elem, pos);
			} else {
				return nullptr;
			}
		}
		return cur;
	}

	ExprPtr lower_ident(FuncCtx *ctx, ::Ast *node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		std::string name = odin_str(node->Ident.token.string);

		std::unordered_map<std::string, ExprPtr>::const_iterator cit = ctx->local_const_bindings.find(name);
		if (cit != ctx->local_const_bindings.end()) {
			return cit->second;
		}

		std::unordered_map<std::string, PtrArgTarget>::const_iterator ait = ctx->ptr_aliases.find(name);
		if (ait != ctx->ptr_aliases.end() && !ait->second.root_var.empty()) {
			if (!ait->second.is_exact) {
				report_error(pos, "cannot read through conservatively merged pointer alias '" + name + "'");
				return make_unit_lit(pos);
			}
			ExprPtr aliased = build_ptr_alias_read(ctx, ait->second, pos);
			if (aliased) {
				return aliased;
			}
		}

		std::unordered_map<std::string, Type>::const_iterator lit = ctx->local_vars.find(name);
		if (lit != ctx->local_vars.end()) {
			return make_var(name, lit->second, pos);
		}

		::Entity *e = ::entity_of_node(node);
		if (e == nullptr) {
			if (name == "nil") {
				return expected_t ? make_default_expr(prog, *expected_t, pos) : make_unit_lit(pos);
			}
			if (name == "true") return make_bool(true, pos);
			if (name == "false") return make_bool(false, pos);
			report_error(pos, "unresolved identifier in verification lowering: " + name);
			return make_unit_lit(pos);
		}

		if (e->kind == ::Entity_Nil) {
			Type nt = Type::make_unit();
			if (expected_t != nullptr) {
				nt = *expected_t;
			} else {
				::Type *ot = ::type_of_expr(node);
				if (ot != nullptr && ot->kind != ::Type_Invalid) {
					nt = lower_type(ot, pos);
				}
			}
			if (nt.kind == TY_UNIT) return make_unit_lit(pos);
			if (nt.kind == TY_REF && stmts != nullptr && !ctx->in_contract) {
				std::string nv = fresh_tmp("nil_ptr");
				ctx->local_vars[nv] = nt;
				ctx->local_vars[nv + "$is_nil"] = Type::make_bool();
				stmts->push_back(make_assign_stmt(nv, nt, make_default_expr(prog, nt, pos), pos));
				stmts->push_back(make_assign_stmt(nv + "$is_nil", Type::make_bool(), make_bool(true, pos), pos));
				return make_var(nv, nt, pos);
			}
			return make_default_expr(prog, nt, pos);
		}

		if (e->kind == ::Entity_Constant) {
			ExprPtr ce = lower_const_exact(e->Constant.value, e->type, expected_t, pos, ctx, stmts);
			if (ce) return ce;
			if (e->decl_info != nullptr && e->decl_info->init_expr != nullptr) {
				return lower_expr(ctx, e->decl_info->init_expr, expected_t, stmts);
			}
		}

		if (e->kind == ::Entity_Variable) {
			Type vt = lower_type(e->type, pos);
			return make_var(name, vt, pos);
		}

		if (e->kind == ::Entity_Procedure || e->kind == ::Entity_ProcGroup) {
			return lower_proc_value(e, pos);
		}

		report_error(pos, "unsupported identifier entity in verification lowering: " + name);
		return make_unit_lit(pos);
	}

	ExprPtr lower_basic_lit_fallback(::Ast *node, const Type *expected_t, const SourcePos &pos) {
		::Token tok = node->BasicLit.token;
		if (tok.kind == ::Token_Integer) {
			::ExactValue ev = ::exact_value_integer_from_string(tok.string);
			if (ev.kind == ::ExactValue_Integer) {
				Type t = expected_t ? *expected_t : Type::make_bv(target_int_bits(), true);
				if (t.kind == TY_MATH_INT) {
					return make_int_lit(bigint_to_dec(&ev.value_integer), pos);
				}
				uint32_t w = bv_width_of(t);
				U128 u = bigint_to_u128(&ev.value_integer, w);
				return make_bv(u.hi, u.lo, w, t.is_signed, pos);
			}
		}
		if (tok.kind == ::Token_Float) {
			std::string s = odin_str(tok.string);
			double dv = strtod(s.c_str(), nullptr);
			uint32_t fw = (expected_t && unwrap_ref(*expected_t).kind == TY_FLOAT && unwrap_ref(*expected_t).bv_width > 0)
				? unwrap_ref(*expected_t).bv_width : 64;
			uint64_t bits = 0;
			if (fw == 32) {
				float fv = (float)dv;
				uint32_t u32 = 0;
				memcpy(&u32, &fv, sizeof(u32));
				bits = u32;
			} else {
				memcpy(&bits, &dv, sizeof(bits));
			}
			ExprPtr e = make_bv(0, bits, fw, false, pos);
			e->type = Type::make_float(fw);
			return e;
		}
		report_error(pos, "unsupported literal in verification lowering: " + odin_str(tok.string));
		return make_unit_lit(pos);
	}

	ExprPtr lower_implicit_selector(::Ast *node, const Type *expected_t, const SourcePos &pos) {
		std::string vname;
		if (node->ImplicitSelectorExpr.selector != nullptr &&
		    node->ImplicitSelectorExpr.selector->kind == ::Ast_Ident) {
			vname = odin_str(node->ImplicitSelectorExpr.selector->Ident.token.string);
		}
		::Type *ot = ::type_of_expr(node);
		Type et = (ot != nullptr && ot->kind != ::Type_Invalid)
			? lower_type(ot, pos)
			: (expected_t ? *expected_t : Type::make_unit());
		const Type &uet = unwrap_ref(et);
		if (uet.kind == TY_ENUM) {
			const EnumDef *edef = prog->find_enum(uet.name);
			if (edef) {
				for (size_t i = 0; i < edef->variants.size(); i++) {
					if (edef->variants[i].name == vname) {
						return make_enum_lit(uet, U128(0, (uint64_t)edef->variants[i].value), pos);
					}
				}
			}
		}
		report_error(pos, "could not resolve implicit enum selector '." + vname + "'");
		return make_unit_lit(pos);
	}

	ExprPtr lower_selector_expr(FuncCtx *ctx, ::Ast *node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		::Ast *lhs = node->SelectorExpr.expr;
		::Ast *sel = node->SelectorExpr.selector;
		std::string field_name = (sel != nullptr && sel->kind == ::Ast_Ident)
			? odin_str(sel->Ident.token.string)
			: std::string();

		::Entity *lhs_ent = ::entity_of_node(lhs);
		if (lhs_ent != nullptr && lhs_ent->kind == ::Entity_ImportName) {
			::Entity *sel_ent = ::entity_of_node(node);
			if (sel_ent == nullptr && sel != nullptr) {
				sel_ent = ::entity_of_node(sel);
			}
			if (sel_ent != nullptr) {
				if (sel_ent->kind == ::Entity_Constant) {
					ExprPtr ce = lower_const_exact(sel_ent->Constant.value, sel_ent->type, expected_t, pos, ctx, stmts);
					if (ce) return ce;
					if (sel_ent->decl_info != nullptr && sel_ent->decl_info->init_expr != nullptr) {
						return lower_expr(ctx, sel_ent->decl_info->init_expr, expected_t, stmts);
					}
				}
				if (sel_ent->kind == ::Entity_Variable) {
					std::string qname = get_entity_pkg_name(sel_ent) + "." + odin_str(sel_ent->token.string);
					return make_var(qname, lower_type(sel_ent->type, pos), pos);
				}
				if (sel_ent->kind == ::Entity_Procedure || sel_ent->kind == ::Entity_ProcGroup) {
					return lower_proc_value(sel_ent, pos);
				}
			}
			report_error(pos, "unresolved imported selector: " + field_name);
			return make_unit_lit(pos);
		}

		if (lhs != nullptr && lhs->tav.mode == ::Addressing_Type) {
			Type lt = lower_type(lhs->tav.type, pos);
			if (lt.kind == TY_ENUM) {
				const EnumDef *edef = prog->find_enum(lt.name);
				if (edef) {
					for (size_t i = 0; i < edef->variants.size(); i++) {
						if (edef->variants[i].name == field_name) {
							return make_enum_lit(lt, U128(0, (uint64_t)edef->variants[i].value), pos);
						}
					}
				}
			}
		}

		ExprPtr base = lower_expr(ctx, lhs, nullptr, stmts);
		if (!base) return make_unit_lit(pos);
		const Type &bt = unwrap_ref(base->type);
		if (bt.kind == TY_STRUCT) {
			const StructDef *sdef = prog->find_struct(bt.name);
			if (sdef) {
				for (size_t i = 0; i < sdef->fields.size(); i++) {
					if (sdef->fields[i].name == field_name) {
						return make_struct_get(base, field_name, sdef->fields[i].type, pos);
					}
				}
			}
			::Type *base_ot = ::type_of_expr(lhs);
			if (base_ot != nullptr) {
				::Type *deref_ot = ::base_type(base_ot);
				if (deref_ot != nullptr && deref_ot->kind == ::Type_Pointer) {
					deref_ot = ::base_type(deref_ot->Pointer.elem);
				}
				if (deref_ot != nullptr && deref_ot->kind == ::Type_Struct && sel != nullptr && sel->kind == ::Ast_Ident) {
					::InternedString iname = ::string_interner_insert(sel->Ident.token.string);
					::Selection fsel = ::lookup_field(deref_ot, iname, false);
					if (fsel.entity != nullptr && fsel.index.count > 0) {
						ExprPtr cur = base;
						::Type *cur_ot = deref_ot;
						for (isize k = 0; k < fsel.index.count; k++) {
							::Type *cst = ::base_type(cur_ot);
							if (cst != nullptr && cst->kind == ::Type_Pointer) {
								cst = ::base_type(cst->Pointer.elem);
							}
							if (cst == nullptr || cst->kind != ::Type_Struct) break;
							i32 fidx = fsel.index[k];
							if (fidx < 0 || fidx >= cst->Struct.fields.count) break;
							::Entity *fe = cst->Struct.fields[fidx];
							std::string fn = odin_str(fe->token.string);
							Type ft = lower_type(fe->type, pos);
							cur = make_struct_get(cur, fn, ft, pos);
							cur_ot = fe->type;
						}
						return cur;
					}
				}
			}
		}

		Type ft = lower_type(::type_of_expr(node), pos);
		return make_struct_get(base, field_name, ft, pos);
	}

	ExprPtr lower_unary_expr(FuncCtx *ctx, ::Ast *node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		::TokenKind op = node->UnaryExpr.op.kind;
		::Ast *arg = node->UnaryExpr.expr;

		if (op == ::Token_Add) {
			return lower_expr(ctx, arg, expected_t, stmts);
		}
		if (op == ::Token_Not) {
			ExprPtr a = lower_expr(ctx, arg, nullptr, stmts);
			return make_unary(UOP_NOT, a, Type::make_bool(), pos);
		}
		if (op == ::Token_Xor) {
			::Type *ot = ::type_of_expr(node);
			Type rt = (ot != nullptr && ot->kind != ::Type_Invalid &&
			           !(::base_type(ot)->kind == ::Type_Basic && (::base_type(ot)->Basic.flags & ::BasicFlag_Untyped)))
				? lower_type(ot, pos)
				: (expected_t ? *expected_t : Type::make_unit());
			const Type *hint = rt.kind != TY_UNIT ? &rt : expected_t;
			ExprPtr a = lower_expr(ctx, arg, hint, stmts);
			return make_unary(UOP_BV_NOT, a, a->type, pos);
		}
		if (op == ::Token_Sub) {
			::Type *ot = ::type_of_expr(node);
			Type rt = (ot != nullptr && ot->kind != ::Type_Invalid &&
			           !(::base_type(ot)->kind == ::Type_Basic && (::base_type(ot)->Basic.flags & ::BasicFlag_Untyped)))
				? lower_type(ot, pos)
				: (expected_t ? *expected_t : Type::make_unit());
			const Type *hint = rt.kind != TY_UNIT ? &rt : expected_t;
			ExprPtr a = lower_expr(ctx, arg, hint, stmts);
			const Type &at = unwrap_ref(a->type);
			if (at.kind == TY_MATH_INT) {
				return make_unary(UOP_NEG, a, Type::make_math_int(), pos);
			}
			if (!ctx->in_contract && !ctx->is_wrapping && is_bv_like(at)) {
				stmts->push_back(make_assert_stmt(
					OB_OVERFLOW,
					ctx->fn ? ctx->fn->name : "",
					"unary negation overflow check",
					make_no_overflow(OVF_NEG, a, nullptr, bv_signed_of(at), pos),
					pos
				));
			}
			return make_unary(UOP_NEG, a, a->type, pos);
		}
		if (op == ::Token_And) {
			ExprPtr inner = lower_expr(ctx, arg, nullptr, stmts);
			return inner;
		}
		report_error(pos, "unsupported unary operator in verification lowering: " + odin_str(node->UnaryExpr.op.string));
		return make_unit_lit(pos);
	}

	ExprPtr lower_binary_op(
		FuncCtx *ctx,
		::TokenKind op,
		ExprPtr l,
		ExprPtr r,
		const Type &res_hint,
		std::vector<StmtPtr> *stmts,
		const SourcePos &pos
	) {
		const Type &lt = unwrap_ref(l->type);
		const Type &rt = unwrap_ref(r->type);

		if (op == ::Token_CmpAnd) {
			return make_binary(BOP_AND, l, r, Type::make_bool(), false, pos);
		}
		if (op == ::Token_CmpOr) {
			return make_binary(BOP_OR, l, r, Type::make_bool(), false, pos);
		}
		if (op == ::Token_in) {
			if (rt.kind == TY_MAP && rt.key) {
				ExprPtr kc = coerce_to_type(l, *rt.key, pos);
				return make_map_has(r, kc, pos);
			}
			return make_bitset_in(l, r, pos);
		}
		if (op == ::Token_not_in) {
			if (rt.kind == TY_MAP && rt.key) {
				ExprPtr kc = coerce_to_type(l, *rt.key, pos);
				return make_unary(UOP_NOT, make_map_has(r, kc, pos), Type::make_bool(), pos);
			}
			return make_unary(UOP_NOT, make_bitset_in(l, r, pos), Type::make_bool(), pos);
		}

		if (lt.kind == TY_BIT_SET || rt.kind == TY_BIT_SET) {
			Type bt = lt.kind == TY_BIT_SET ? lt : rt;
			l = coerce_to_type(l, bt, pos);
			r = coerce_to_type(r, bt, pos);
			switch (op) {
			case ::Token_Add:
			case ::Token_Or:     return make_binary(BOP_BIT_OR, l, r, bt, true, pos);
			case ::Token_Sub:
			case ::Token_AndNot: return make_binary(BOP_BIT_AND_NOT, l, r, bt, true, pos);
			case ::Token_And:    return make_binary(BOP_BIT_AND, l, r, bt, true, pos);
			case ::Token_Xor:    return make_binary(BOP_BIT_XOR, l, r, bt, true, pos);
			case ::Token_CmpEq:  return make_binary(BOP_EQ, l, r, Type::make_bool(), false, pos);
			case ::Token_NotEq:  return make_binary(BOP_NE, l, r, Type::make_bool(), false, pos);
			case ::Token_LtEq: {
				ExprPtr diff = make_binary(BOP_BIT_AND_NOT, l, r, bt, true, pos);
				return make_binary(BOP_EQ, diff, make_bv(0, 0, bt.bv_width, false, pos), Type::make_bool(), false, pos);
			}
			case ::Token_Lt: {
				ExprPtr diff = make_binary(BOP_BIT_AND_NOT, l, r, bt, true, pos);
				ExprPtr sub = make_binary(BOP_EQ, diff, make_bv(0, 0, bt.bv_width, false, pos), Type::make_bool(), false, pos);
				ExprPtr neq = make_binary(BOP_NE, l, r, Type::make_bool(), false, pos);
				return make_binary(BOP_AND, sub, neq, Type::make_bool(), false, pos);
			}
			case ::Token_GtEq: {
				ExprPtr diff = make_binary(BOP_BIT_AND_NOT, r, l, bt, true, pos);
				return make_binary(BOP_EQ, diff, make_bv(0, 0, bt.bv_width, false, pos), Type::make_bool(), false, pos);
			}
			case ::Token_Gt: {
				ExprPtr diff = make_binary(BOP_BIT_AND_NOT, r, l, bt, true, pos);
				ExprPtr sub = make_binary(BOP_EQ, diff, make_bv(0, 0, bt.bv_width, false, pos), Type::make_bool(), false, pos);
				ExprPtr neq = make_binary(BOP_NE, l, r, Type::make_bool(), false, pos);
				return make_binary(BOP_AND, sub, neq, Type::make_bool(), false, pos);
			}
			default:
				break;
			}
		}

		if (lt.kind == TY_FLOAT || rt.kind == TY_FLOAT) {
			Type ft = lt.kind == TY_FLOAT ? lt : rt;
			switch (op) {
			case ::Token_Add:   return make_binary(BOP_ADD, l, r, ft, true, pos);
			case ::Token_Sub:   return make_binary(BOP_SUB, l, r, ft, true, pos);
			case ::Token_Mul:   return make_binary(BOP_MUL, l, r, ft, true, pos);
			case ::Token_Quo:   return make_binary(BOP_UDIV, l, r, ft, true, pos);
			case ::Token_CmpEq: return make_binary(BOP_EQ, l, r, Type::make_bool(), true, pos);
			case ::Token_NotEq: return make_binary(BOP_NE, l, r, Type::make_bool(), true, pos);
			case ::Token_Lt:    return make_binary(BOP_ULT, l, r, Type::make_bool(), false, pos);
			case ::Token_LtEq:  return make_binary(BOP_ULE, l, r, Type::make_bool(), false, pos);
			case ::Token_Gt:    return make_binary(BOP_UGT, l, r, Type::make_bool(), false, pos);
			case ::Token_GtEq:  return make_binary(BOP_UGE, l, r, Type::make_bool(), false, pos);
			default: break;
			}
		}

		if (lt.kind == TY_MATH_INT || rt.kind == TY_MATH_INT) {
			if (lt.kind != TY_MATH_INT) l = make_math_int(l, pos);
			if (rt.kind != TY_MATH_INT) r = make_math_int(r, pos);
			switch (op) {
			case ::Token_Add:   return make_binary(BOP_INT_ADD, l, r, Type::make_math_int(), false, pos);
			case ::Token_Sub:   return make_binary(BOP_INT_SUB, l, r, Type::make_math_int(), false, pos);
			case ::Token_Mul:   return make_binary(BOP_INT_MUL, l, r, Type::make_math_int(), false, pos);
			case ::Token_Quo:
				if (!ctx->in_contract) {
					stmts->push_back(make_assert_stmt(
						OB_DIV_ZERO,
						ctx->fn ? ctx->fn->name : "",
						"division by zero check",
						make_binary(BOP_NE, r, make_int_lit("0", pos), Type::make_bool(), false, pos),
						pos
					));
				}
				return make_binary(BOP_INT_DIV, l, r, Type::make_math_int(), false, pos);
			case ::Token_Mod:
			case ::Token_ModMod:
				if (!ctx->in_contract) {
					stmts->push_back(make_assert_stmt(
						OB_DIV_ZERO,
						ctx->fn ? ctx->fn->name : "",
						"modulo by zero check",
						make_binary(BOP_NE, r, make_int_lit("0", pos), Type::make_bool(), false, pos),
						pos
					));
				}
				return make_binary(BOP_INT_MOD, l, r, Type::make_math_int(), false, pos);
			case ::Token_CmpEq: return make_binary(BOP_EQ, l, r, Type::make_bool(), false, pos);
			case ::Token_NotEq: return make_binary(BOP_NE, l, r, Type::make_bool(), false, pos);
			case ::Token_Lt:    return make_binary(BOP_INT_LT, l, r, Type::make_bool(), false, pos);
			case ::Token_LtEq:  return make_binary(BOP_INT_LE, l, r, Type::make_bool(), false, pos);
			case ::Token_Gt:    return make_binary(BOP_INT_GT, l, r, Type::make_bool(), false, pos);
			case ::Token_GtEq:  return make_binary(BOP_INT_GE, l, r, Type::make_bool(), false, pos);
			default:
				report_error(pos, "unsupported operator on #int values");
				return make_int_lit("0", pos);
			}
		}

		if (op == ::Token_Shl || op == ::Token_Shr) {
			emit_shift_bounds_check(ctx, l, r, stmts, pos);
			Type out_t = (res_hint.kind != TY_UNIT && is_bv_like(res_hint)) ? res_hint : lt;
			BinaryOp bop = (op == ::Token_Shl) ? BOP_SHL : (bv_signed_of(lt) ? BOP_ASHR : BOP_LSHR);
			return make_binary(bop, l, r, out_t, ctx->is_wrapping, pos);
		}

		if (op == ::Token_CmpEq || op == ::Token_NotEq) {
			if (is_bv_like(lt) && is_bv_like(rt) && bv_width_of(lt) != bv_width_of(rt)) {
				uint32_t mw = bv_width_of(lt) > bv_width_of(rt) ? bv_width_of(lt) : bv_width_of(rt);
				Type ct = Type::make_bv(mw, bv_signed_of(lt) && bv_signed_of(rt));
				l = coerce_to_type(l, ct, pos);
				r = coerce_to_type(r, ct, pos);
			}
			return make_binary(op == ::Token_CmpEq ? BOP_EQ : BOP_NE, l, r, Type::make_bool(), false, pos);
		}

		Type op_t = (res_hint.kind != TY_UNIT && is_bv_like(res_hint)) ? res_hint : lt;
		if (is_bv_like(lt) && is_bv_like(rt)) {
			uint32_t lw = bv_width_of(lt);
			uint32_t rw = bv_width_of(rt);
			if (lw != rw) {
				uint32_t mw = lw > rw ? lw : rw;
				bool s = bv_signed_of(lt);
				Type common = Type::make_bv(mw, s);
				l = coerce_to_type(l, common, pos);
				r = coerce_to_type(r, common, pos);
				if (op != ::Token_Lt && op != ::Token_LtEq && op != ::Token_Gt && op != ::Token_GtEq &&
				    (res_hint.kind == TY_UNIT || !is_bv_like(res_hint))) {
					op_t = common;
				}
			}
		}

		bool is_signed = bv_signed_of(l->type);
		uint32_t w = bv_width_of(l->type);

		switch (op) {
		case ::Token_Add:
			if (!ctx->in_contract && !ctx->is_wrapping && is_bv_like(l->type)) {
				stmts->push_back(make_assert_stmt(
					OB_OVERFLOW,
					ctx->fn ? ctx->fn->name : "",
					"addition overflow check",
					make_no_overflow(OVF_ADD, l, r, is_signed, pos),
					pos
				));
			}
			return make_binary(BOP_ADD, l, r, op_t, ctx->is_wrapping, pos);
		case ::Token_Sub:
			if (!ctx->in_contract && !ctx->is_wrapping && is_bv_like(l->type)) {
				stmts->push_back(make_assert_stmt(
					is_signed ? OB_OVERFLOW : OB_UNDERFLOW,
					ctx->fn ? ctx->fn->name : "",
					is_signed ? "subtraction overflow check" : "subtraction underflow check",
					make_no_overflow(OVF_SUB, l, r, is_signed, pos),
					pos
				));
			}
			return make_binary(BOP_SUB, l, r, op_t, ctx->is_wrapping, pos);
		case ::Token_Mul:
			if (!ctx->in_contract && !ctx->is_wrapping && is_bv_like(l->type)) {
				stmts->push_back(make_assert_stmt(
					OB_OVERFLOW,
					ctx->fn ? ctx->fn->name : "",
					"multiplication overflow check",
					make_no_overflow(OVF_MUL, l, r, is_signed, pos),
					pos
				));
			}
			return make_binary(BOP_MUL, l, r, op_t, ctx->is_wrapping, pos);
		case ::Token_Quo:
			if (!ctx->in_contract && is_bv_like(l->type)) {
				stmts->push_back(make_assert_stmt(
					OB_DIV_ZERO,
					ctx->fn ? ctx->fn->name : "",
					"division by zero check",
					make_binary(BOP_NE, r, make_bv(0, 0, w, is_signed, pos), Type::make_bool(), false, pos),
					pos
				));
				if (is_signed && !ctx->is_wrapping) {
					stmts->push_back(make_assert_stmt(
						OB_OVERFLOW,
						ctx->fn ? ctx->fn->name : "",
						"signed division overflow check",
						make_no_overflow(OVF_SDIV, l, r, true, pos),
						pos
					));
				}
			}
			return make_binary(is_signed ? BOP_SDIV : BOP_UDIV, l, r, op_t, ctx->is_wrapping, pos);
		case ::Token_Mod:
		case ::Token_ModMod:
			if (!ctx->in_contract && is_bv_like(l->type)) {
				stmts->push_back(make_assert_stmt(
					OB_DIV_ZERO,
					ctx->fn ? ctx->fn->name : "",
					"remainder by zero check",
					make_binary(BOP_NE, r, make_bv(0, 0, w, is_signed, pos), Type::make_bool(), false, pos),
					pos
				));
				if (is_signed && !ctx->is_wrapping) {
					stmts->push_back(make_assert_stmt(
						OB_OVERFLOW,
						ctx->fn ? ctx->fn->name : "",
						"signed remainder overflow check",
						make_no_overflow(OVF_SDIV, l, r, true, pos),
						pos
					));
				}
			}
			if (op == ::Token_ModMod && is_signed && is_bv_like(l->type)) {
				ExprPtr rem = make_binary(BOP_SREM, l, r, op_t, ctx->is_wrapping, pos);
				ExprPtr zero = make_bv(0, 0, w, true, pos);
				ExprPtr rem_nz = make_binary(BOP_NE, rem, zero, Type::make_bool(), false, pos);
				ExprPtr rem_neg = make_binary(BOP_SLT, rem, zero, Type::make_bool(), false, pos);
				ExprPtr r_neg = make_binary(BOP_SLT, r, zero, Type::make_bool(), false, pos);
				ExprPtr diff_sign = make_binary(BOP_NE, rem_neg, r_neg, Type::make_bool(), false, pos);
				ExprPtr need_adj = make_binary(BOP_AND, rem_nz, diff_sign, Type::make_bool(), false, pos);
				ExprPtr adj = make_binary(BOP_ADD, rem, r, op_t, true, pos);
				return make_ite(need_adj, adj, rem, pos);
			}
			return make_binary(is_signed ? BOP_SREM : BOP_UREM, l, r, op_t, ctx->is_wrapping, pos);
		case ::Token_And:
			return make_binary(BOP_BIT_AND, l, r, op_t, true, pos);
		case ::Token_Or:
			return make_binary(BOP_BIT_OR, l, r, op_t, true, pos);
		case ::Token_Xor:
			return make_binary(BOP_BIT_XOR, l, r, op_t, true, pos);
		case ::Token_AndNot:
			return make_binary(BOP_BIT_AND_NOT, l, r, op_t, true, pos);
		case ::Token_Lt:
			return make_binary(is_signed ? BOP_SLT : BOP_ULT, l, r, Type::make_bool(), false, pos);
		case ::Token_LtEq:
			return make_binary(is_signed ? BOP_SLE : BOP_ULE, l, r, Type::make_bool(), false, pos);
		case ::Token_Gt:
			return make_binary(is_signed ? BOP_SGT : BOP_UGT, l, r, Type::make_bool(), false, pos);
		case ::Token_GtEq:
			return make_binary(is_signed ? BOP_SGE : BOP_UGE, l, r, Type::make_bool(), false, pos);
		default:
			report_error(pos, "unsupported binary operator in verification lowering");
			return make_unit_lit(pos);
		}
	}

	ExprPtr lower_binary_expr(FuncCtx *ctx, ::Ast *node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		::TokenKind op = node->BinaryExpr.op.kind;
		::Ast *lhs_ast = node->BinaryExpr.left;
		::Ast *rhs_ast = node->BinaryExpr.right;

		if (op == ::Token_CmpEq || op == ::Token_NotEq) {
			auto is_nil_expr = [](::Ast *a) -> bool {
				::Ast *u = ::unparen_expr(a);
				if (u == nullptr || u->kind != ::Ast_Ident) return false;
				::Entity *e = ::entity_of_node(u);
				if (e != nullptr && e->kind == ::Entity_Nil) return true;
				return odin_str(u->Ident.token.string) == "nil";
			};
			bool l_nil = is_nil_expr(lhs_ast);
			bool r_nil = is_nil_expr(rhs_ast);
			if (l_nil != r_nil) {
				::Ast *val_ast = l_nil ? rhs_ast : lhs_ast;
				::Type *vot = ::type_of_expr(val_ast);
				::Type *vbt = vot != nullptr ? ::base_type(vot) : nullptr;
				if (vbt != nullptr && vbt->kind == ::Type_Pointer) {
					::Ast *uval = ::unparen_expr(val_ast);
					if (uval != nullptr && uval->kind == ::Ast_UnaryExpr && uval->UnaryExpr.op.kind == ::Token_And) {
						::Ast *addr_inner = ::unparen_expr(uval->UnaryExpr.expr);
						if (addr_inner != nullptr && addr_inner->kind == ::Ast_IndexExpr) {
							ExprPtr mbase = lower_expr(ctx, addr_inner->IndexExpr.expr, nullptr, stmts);
							const Type &mbt = unwrap_ref(mbase->type);
							if (mbt.kind == TY_MAP) {
								ExprPtr mkey = lower_expr(ctx, addr_inner->IndexExpr.index, mbt.key ? mbt.key.get() : nullptr, stmts);
								if (mbt.key) mkey = coerce_to_type(mkey, *mbt.key, pos);
								ExprPtr has_k = make_map_has(mbase, mkey, pos);
								return op == ::Token_NotEq ? has_k : make_unary(UOP_NOT, has_k, Type::make_bool(), pos);
							}
						}
						(void)lower_expr(ctx, val_ast, nullptr, stmts);
						return make_bool(op == ::Token_NotEq, pos);
					}
					if (uval != nullptr && uval->kind == ::Ast_Ident) {
						std::string pname = odin_str(uval->Ident.token.string);
						std::string nil_name = pname + "$is_nil";
						if (ctx->local_vars.count(nil_name) > 0) {
							ExprPtr nv = make_var(nil_name, Type::make_bool(), pos);
							return op == ::Token_CmpEq ? nv : make_unary(UOP_NOT, nv, Type::make_bool(), pos);
						}
					}
					ExprPtr pv = lower_expr(ctx, val_ast, nullptr, stmts);
					if (pv->kind == EX_VAR && !pv->name.empty()) {
						std::string nil_name = pv->name + "$is_nil";
						if (ctx->local_vars.count(nil_name) == 0) {
							ctx->local_vars[nil_name] = Type::make_bool();
						}
						ExprPtr nv = make_var(nil_name, Type::make_bool(), pos);
						return op == ::Token_CmpEq ? nv : make_unary(UOP_NOT, nv, Type::make_bool(), pos);
					}
					ExprPtr a = std::make_shared<Expr>();
					a->kind = EX_ANY;
					a->type = Type::make_bool();
					a->pos = pos;
					return a;
				}
				if (vbt != nullptr && vbt->kind == ::Type_Union) {
					ExprPtr u = lower_expr(ctx, val_ast, nullptr, stmts);
					const Type &ut = unwrap_ref(u->type);
					if (ut.kind == TY_UNION) {
						const UnionDef *ud = prog->find_union(ut.name);
						if (ud && !ud->variants.empty() && ud->variants[0].kind == TY_UNIT) {
							ExprPtr tag_e = make_union_tag(u, pos);
							return make_binary(op == ::Token_CmpEq ? BOP_EQ : BOP_NE, tag_e, make_bv(0, 0, 32, false, pos), Type::make_bool(), false, pos);
						}
					}
				}
			}
		}

		if ((op == ::Token_CmpAnd || op == ::Token_CmpOr) && !ctx->in_contract && stmts != nullptr) {
			ExprPtr l = lower_expr(ctx, lhs_ast, nullptr, stmts);
			std::vector<StmtPtr> rhs_stmts;
			ExprPtr r = lower_expr(ctx, rhs_ast, nullptr, &rhs_stmts);
			if (rhs_stmts.empty()) {
				return make_binary(op == ::Token_CmpAnd ? BOP_AND : BOP_OR, l, r, Type::make_bool(), false, pos);
			}
			std::string sc_var = fresh_tmp("sc");
			ctx->local_vars[sc_var] = Type::make_bool();
			if (op == ::Token_CmpAnd) {
				std::vector<StmtPtr> then_b = std::move(rhs_stmts);
				then_b.push_back(make_assign_stmt(sc_var, Type::make_bool(), r, pos));
				std::vector<StmtPtr> else_b;
				else_b.push_back(make_assign_stmt(sc_var, Type::make_bool(), make_bool(false, pos), pos));
				stmts->push_back(make_branch_stmt(l, then_b, else_b, pos));
			} else {
				std::vector<StmtPtr> then_b;
				then_b.push_back(make_assign_stmt(sc_var, Type::make_bool(), make_bool(true, pos), pos));
				std::vector<StmtPtr> else_b = std::move(rhs_stmts);
				else_b.push_back(make_assign_stmt(sc_var, Type::make_bool(), r, pos));
				stmts->push_back(make_branch_stmt(l, then_b, else_b, pos));
			}
			return make_var(sc_var, Type::make_bool(), pos);
		}

		::Type *res_ot = ::type_of_expr(node);
		Type res_t = Type::make_unit();
		if (res_ot != nullptr && res_ot->kind != ::Type_Invalid) {
			::Type *bt = ::base_type(res_ot);
			bool untyped = (bt != nullptr && bt->kind == ::Type_Basic && (bt->Basic.flags & ::BasicFlag_Untyped) != 0);
			if (!untyped) {
				res_t = lower_type(res_ot, pos);
			}
		}
		if (res_t.kind == TY_UNIT && expected_t != nullptr) {
			res_t = *expected_t;
		}

		::Type *lot = ::type_of_expr(lhs_ast);
		::Type *rot = ::type_of_expr(rhs_ast);
		Type l_hint = Type::make_unit();
		Type r_hint = Type::make_unit();
		if (op != ::Token_CmpEq && op != ::Token_NotEq && op != ::Token_Lt && op != ::Token_LtEq &&
		    op != ::Token_Gt && op != ::Token_GtEq && op != ::Token_CmpAnd && op != ::Token_CmpOr &&
		    op != ::Token_in && op != ::Token_not_in && op != ::Token_Shl && op != ::Token_Shr) {
			l_hint = res_t;
			r_hint = res_t;
		} else if (op == ::Token_Shl || op == ::Token_Shr) {
			l_hint = res_t;
		} else if (op == ::Token_CmpEq || op == ::Token_NotEq || op == ::Token_Lt || op == ::Token_LtEq ||
		           op == ::Token_Gt || op == ::Token_GtEq) {
			bool l_typed = lot != nullptr && lot->kind != ::Type_Invalid &&
				!(::base_type(lot)->kind == ::Type_Basic && (::base_type(lot)->Basic.flags & ::BasicFlag_Untyped));
			bool r_typed = rot != nullptr && rot->kind != ::Type_Invalid &&
				!(::base_type(rot)->kind == ::Type_Basic && (::base_type(rot)->Basic.flags & ::BasicFlag_Untyped));
			if (l_typed && !r_typed) {
				r_hint = lower_type(lot, pos);
			} else if (r_typed && !l_typed) {
				l_hint = lower_type(rot, pos);
			}
		}

		ExprPtr l = lower_expr(ctx, lhs_ast, l_hint.kind != TY_UNIT ? &l_hint : nullptr, stmts);
		if (r_hint.kind == TY_UNIT && l && (op == ::Token_CmpEq || op == ::Token_NotEq || op == ::Token_Lt || op == ::Token_LtEq || op == ::Token_Gt || op == ::Token_GtEq)) {
			r_hint = l->type;
		}
		ExprPtr r = lower_expr(ctx, rhs_ast, r_hint.kind != TY_UNIT ? &r_hint : nullptr, stmts);
		return lower_binary_op(ctx, op, l, r, res_t, stmts, pos);
	}

	ExprPtr lower_ternary_if(FuncCtx *ctx, ::Ast *node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		ExprPtr cond = lower_expr(ctx, node->TernaryIfExpr.cond, nullptr, stmts);
		::Type *ot = ::type_of_expr(node);
		Type rt = (ot != nullptr && ot->kind != ::Type_Invalid)
			? lower_type(ot, pos)
			: (expected_t ? *expected_t : Type::make_unit());
		const Type *hint = rt.kind != TY_UNIT ? &rt : expected_t;

		if (ctx->in_contract || stmts == nullptr) {
			ExprPtr tv = lower_expr(ctx, node->TernaryIfExpr.x, hint, stmts);
			ExprPtr fv = lower_expr(ctx, node->TernaryIfExpr.y, hint, stmts);
			return make_ite(cond, tv, fv, pos);
		}

		std::vector<StmtPtr> t_stmts;
		std::vector<StmtPtr> f_stmts;
		ExprPtr tv = lower_expr(ctx, node->TernaryIfExpr.x, hint, &t_stmts);
		ExprPtr fv = lower_expr(ctx, node->TernaryIfExpr.y, hint, &f_stmts);
		if (t_stmts.empty() && f_stmts.empty()) {
			return make_ite(cond, tv, fv, pos);
		}
		Type out_t = rt.kind != TY_UNIT ? rt : (tv ? tv->type : Type::make_unit());
		std::string tmp = fresh_tmp("ite");
		ctx->local_vars[tmp] = out_t;
		t_stmts.push_back(make_assign_stmt(tmp, out_t, tv, pos));
		f_stmts.push_back(make_assign_stmt(tmp, out_t, fv, pos));
		stmts->push_back(make_branch_stmt(cond, t_stmts, f_stmts, pos));
		return make_var(tmp, out_t, pos);
	}

	std::string extract_var_from_ptr_arg(::Ast *arg) {
		::Ast *u = ::unparen_expr(arg);
		if (u == nullptr) return std::string();
		if (u->kind == ::Ast_UnaryExpr && u->UnaryExpr.op.kind == ::Token_And) {
			u = ::unparen_expr(u->UnaryExpr.expr);
		}
		if (u != nullptr && u->kind == ::Ast_Ident) {
			return odin_str(u->Ident.token.string);
		}
		if (u != nullptr && u->kind == ::Ast_SliceExpr) {
			return extract_var_from_ptr_arg(u->SliceExpr.expr);
		}
		return std::string();
	}

	bool try_lower_stdlib_call(
		FuncCtx *ctx,
		::Ast *call_node,
		const std::vector<std::string> &ret_targets,
		ExprPtr *single_ret_out,
		std::vector<StmtPtr> *stmts
	) {
		SourcePos pos = make_ast_pos(call_node);
		::Ast *proc_ast = ::unparen_expr(call_node->CallExpr.proc);
		::Entity *callee_ent = ::entity_of_node(proc_ast);

		std::string ast_name;
		std::string pkg_alias;
		if (proc_ast->kind == ::Ast_Ident) {
			ast_name = odin_str(proc_ast->Ident.token.string);
		} else if (proc_ast->kind == ::Ast_SelectorExpr) {
			if (proc_ast->SelectorExpr.selector != nullptr && proc_ast->SelectorExpr.selector->kind == ::Ast_Ident) {
				ast_name = odin_str(proc_ast->SelectorExpr.selector->Ident.token.string);
			}
			if (proc_ast->SelectorExpr.expr != nullptr && proc_ast->SelectorExpr.expr->kind == ::Ast_Ident) {
				pkg_alias = odin_str(proc_ast->SelectorExpr.expr->Ident.token.string);
			}
		}
		std::string ent_name = callee_ent != nullptr ? odin_str(callee_ent->token.string) : std::string();
		std::string ent_pkg = get_entity_pkg_name(callee_ent);

		bool is_runtime_or_builtin = (ent_pkg == "runtime" || ent_pkg == "builtin" || ent_pkg == "base" || ent_pkg.empty());
		if (is_runtime_or_builtin &&
		    (ast_name == "append" || ent_name == "append_elem" || ent_name == "append_elems" ||
		     ent_name == "append_elem_string" || ent_name == "append_string" ||
		     ast_name == "append_nothing" || ent_name == "append_nothing" || ent_name == "append_nothing_dynamic_array")) {
			if (call_node->CallExpr.args.count < 1) return false;
			bool is_spread = (call_node->CallExpr.ellipsis.kind != ::Token_Invalid);
			bool is_str_append = (ent_name == "append_elem_string" || ent_name == "append_string");
			::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
			bool had_addr_of = false;
			if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
				target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
				had_addr_of = true;
			}
			std::string root_var;
			Type root_type;
			std::vector<LValueStep> lv_steps;
			ExprPtr dyn_e;
			if (target_arg == nullptr || !decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &dyn_e, stmts, !had_addr_of)) {
				report_error(pos, "append target must be a variable, field, or pointer parameter");
				return true;
			}
			const Type &udyn = unwrap_ref(dyn_e->type);
			Type elem_t = udyn.elem ? *udyn.elem : Type::make_bv(64, false);

			std::vector<::Ast *> elem_asts;
			for (isize ai = 1; ai < call_node->CallExpr.args.count; ai++) {
				::Ast *a = call_node->CallExpr.args[ai];
				if (a->kind == ::Ast_FieldValue) {
					::Ast *fn_ast = ::unparen_expr(a->FieldValue.field);
					if (fn_ast != nullptr && fn_ast->kind == ::Ast_Ident && odin_str(fn_ast->Ident.token.string) == "loc") {
						continue;
					}
					report_error(pos, "unsupported named argument in append call in verification lowering");
					return true;
				}
				elem_asts.push_back(a);
			}

			if (!is_str_append && !is_spread) {
				for (size_t vi = 0; vi < elem_asts.size(); vi++) {
					::Type *aot = ::type_of_expr(elem_asts[vi]);
					if (aot != nullptr) {
						::Type *abt = ::base_type(aot);
						if (abt != nullptr && abt->kind == ::Type_Basic &&
						    (abt->Basic.kind == ::Basic_string || abt->Basic.kind == ::Basic_UntypedString) &&
						    elem_t.kind == TY_BV && elem_t.bv_width == 8) {
							is_str_append = true;
							break;
						}
					}
				}
			}

			Type err_t = Type::make_bv(8, false);
			::Type *call_ot = ::type_of_expr(call_node);
			if (call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 2) {
				err_t = lower_type(call_ot->Tuple.variables[1]->type, pos);
			}

			if (is_spread || is_str_append) {
				ExprPtr total_add = make_bv(0, 0, 64, true, pos);
				ExprPtr old_len = make_slice_len(dyn_e, pos);
				ExprPtr no_len_ovf = make_bool(true, pos);
				for (size_t vi = 0; vi < elem_asts.size(); vi++) {
					ExprPtr se = lower_expr(ctx, elem_asts[vi], nullptr, stmts);
					const Type &set = unwrap_ref(se->type);
					ExprPtr slen = (set.kind == TY_SLICE || set.kind == TY_DYN_ARRAY || set.kind == TY_FIXED_ARRAY)
						? ((set.kind == TY_FIXED_ARRAY) ? make_bv(0, set.array_len, 64, true, pos) : make_slice_len(se, pos))
						: make_bv(0, 1, 64, true, pos);
					ExprPtr max_rem = make_binary(BOP_SUB, make_bv(0, (uint64_t)INT64_MAX, 64, true, pos), total_add, Type::make_bv(64, true), true, pos);
					no_len_ovf = conjoin(no_len_ovf, make_binary(BOP_SLE, slen, max_rem, Type::make_bool(), false, pos), pos);
					total_add = make_binary(BOP_ADD, total_add, slen, Type::make_bv(64, true), true, pos);
				}
				ExprPtr max_old = make_binary(BOP_SUB, make_bv(0, (uint64_t)INT64_MAX, 64, true, pos), total_add, Type::make_bv(64, true), true, pos);
				no_len_ovf = conjoin(no_len_ovf, make_binary(BOP_SLE, old_len, max_old, Type::make_bool(), false, pos), pos);
				ExprPtr new_len = make_binary(BOP_ADD, old_len, total_add, Type::make_bv(64, true), true, pos);

				std::string nv = fresh_tmp("app_sp");
				ctx->local_vars[nv] = udyn;
				ExprPtr nv_e = make_var(nv, udyn, pos);

				auto emit_spread_ok = [&](std::vector<StmtPtr> *dst) {
					dst->push_back(make_assume_stmt(no_len_ovf, pos));
					dst->push_back(make_havoc_stmt(nv, udyn, pos));
					dst->push_back(make_assume_stmt(make_binary(BOP_EQ, make_slice_len(nv_e, pos), new_len, Type::make_bool(), false, pos), pos));
					dst->push_back(make_assume_stmt(make_binary(BOP_SGE, make_slice_cap(nv_e, pos), new_len, Type::make_bool(), false, pos), pos));
					std::string qname = fresh_tmp("qi");
					ExprPtr q = std::make_shared<Expr>();
					q->kind = EX_FORALL;
					q->type = Type::make_bool();
					q->binder = qname;
					q->binder_type = Type::make_bv(64, true);
					q->is_range_quant = true;
					q->range_inclusive = false;
					q->pos = pos;
					ExprPtr qvar = make_var(qname, Type::make_bv(64, true), pos);
					q->args.push_back(make_bv(0, 0, 64, true, pos));
					q->args.push_back(old_len);
					q->args.push_back(make_binary(BOP_EQ, make_slice_get(nv_e, qvar, elem_t, pos), make_slice_get(dyn_e, qvar, elem_t, pos), Type::make_bool(), false, pos));
					dst->push_back(make_assume_stmt(q, pos));
					commit_lvalue_assign(ctx, root_var, root_type, lv_steps, nv_e, dst, pos);
					ExprPtr ret_n = coerce_to_type(total_add, Type::make_bv(target_int_bits(), true), pos);
					if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
						dst->push_back(make_assign_stmt(ret_targets[0], Type::make_bv(target_int_bits(), true), ret_n, pos));
					}
					if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
						dst->push_back(make_assign_stmt(ret_targets[1], err_t, make_default_expr(prog, err_t, pos), pos));
					}
				};

				bool wants_err = (ret_targets.size() >= 2 && !ret_targets[1].empty());
				bool do_oom = (ctx->fn != nullptr && ctx->fn->check_oom) || wants_err;
				if (stmts != nullptr) {
					if (do_oom) {
						std::vector<StmtPtr> ok_b;
						emit_spread_ok(&ok_b);
						std::vector<StmtPtr> oom_b;
						if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
							oom_b.push_back(make_assign_stmt(ret_targets[0], Type::make_bv(target_int_bits(), true), make_bv(0, 0, target_int_bits(), true, pos), pos));
						}
						if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
							ExprPtr oom_val = (err_t.kind == TY_ENUM) ? make_enum_lit(err_t, U128(0, 1), pos) : make_bv(0, 1, bv_width_of(err_t), false, pos);
							oom_b.push_back(make_assign_stmt(ret_targets[1], err_t, oom_val, pos));
						}
						StmtPtr oom_s = std::make_shared<Stmt>();
						oom_s->kind = ST_OOM_CHECK;
						oom_s->pos = pos;
						oom_s->body = std::move(ok_b);
						oom_s->else_body = std::move(oom_b);
						stmts->push_back(oom_s);
					} else {
						emit_spread_ok(stmts);
					}
				}
				if (single_ret_out) {
					*single_ret_out = coerce_to_type(total_add, Type::make_bv(target_int_bits(), true), pos);
				}
				return true;
			}

			bool is_append_nothing = (ast_name == "append_nothing" || ent_name == "append_nothing" || ent_name == "append_nothing_dynamic_array");
			std::vector<ExprPtr> vals;
			if (is_append_nothing) {
				if (!elem_asts.empty()) {
					report_error(pos, "append_nothing does not accept element arguments in verification lowering");
					return true;
				}
				vals.push_back(make_default_expr(prog, elem_t, pos));
			} else {
				for (size_t vi = 0; vi < elem_asts.size(); vi++) {
					ExprPtr ev = coerce_to_type(lower_expr(ctx, elem_asts[vi], &elem_t, stmts), elem_t, pos);
					emit_union_variant_checks(ctx, ev, stmts, pos);
					vals.push_back(ev);
				}
			}
			if (lv_steps.empty()) {
				std::unordered_map<std::string, ExprPtr>::const_iterator erit = ctx->local_elem_refinements.find(root_var);
				if (erit != ctx->local_elem_refinements.end() && erit->second) {
					for (size_t vi = 0; vi < vals.size(); vi++) {
						emit_refinement_check(ctx, erit->second, "it", vals[vi], "element refinement on append to " + root_var, stmts, pos);
					}
				}
			}

			if (vals.empty()) {
				if (stmts != nullptr) {
					if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
						stmts->push_back(make_assign_stmt(ret_targets[0], Type::make_bv(target_int_bits(), true), make_bv(0, 0, target_int_bits(), true, pos), pos));
					}
					if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
						stmts->push_back(make_assign_stmt(ret_targets[1], err_t, make_default_expr(prog, err_t, pos), pos));
					}
				}
				if (single_ret_out) {
					*single_ret_out = make_bv(0, 0, target_int_bits(), true, pos);
				}
				return true;
			}

			uint64_t append_count = (uint64_t)vals.size();
			ExprPtr old_len = make_slice_len(dyn_e, pos);
			ExprPtr max_ok_len = make_bv(0, (uint64_t)INT64_MAX - append_count, 64, true, pos);
			ExprPtr no_len_ovf = make_binary(BOP_SLE, old_len, max_ok_len, Type::make_bool(), false, pos);
			ExprPtr new_len = make_binary(BOP_ADD, old_len, make_bv(0, append_count, 64, true, pos), Type::make_bv(64, true), true, pos);
			ExprPtr updated = make_slice_sub(dyn_e, make_bv(0, 0, 64, true, pos), new_len, udyn, pos);
			for (size_t vi = 0; vi < vals.size(); vi++) {
				ExprPtr idx_e = (vi == 0)
					? old_len
					: make_binary(BOP_ADD, old_len, make_bv(0, (uint64_t)vi, 64, true, pos), Type::make_bv(64, true), true, pos);
				updated = make_slice_set(updated, idx_e, vals[vi], pos);
			}

			bool wants_err = (ret_targets.size() >= 2 && !ret_targets[1].empty());
			bool do_oom = (ctx->fn != nullptr && ctx->fn->check_oom) || wants_err;

			if (do_oom && stmts != nullptr) {
				std::vector<StmtPtr> ok_b;
				ok_b.push_back(make_assume_stmt(no_len_ovf, pos));
				commit_lvalue_assign(ctx, root_var, root_type, lv_steps, updated, &ok_b, pos);
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					ok_b.push_back(make_assign_stmt(ret_targets[0], Type::make_bv(target_int_bits(), true), make_bv(0, append_count, target_int_bits(), true, pos), pos));
				}
				if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
					ok_b.push_back(make_assign_stmt(ret_targets[1], err_t, make_default_expr(prog, err_t, pos), pos));
				}

				std::vector<StmtPtr> oom_b;
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					oom_b.push_back(make_assign_stmt(ret_targets[0], Type::make_bv(target_int_bits(), true), make_bv(0, 0, target_int_bits(), true, pos), pos));
				}
				if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
					ExprPtr oom_val = (err_t.kind == TY_ENUM) ? make_enum_lit(err_t, U128(0, 1), pos) : make_bv(0, 1, bv_width_of(err_t), false, pos);
					oom_b.push_back(make_assign_stmt(ret_targets[1], err_t, oom_val, pos));
				}

				StmtPtr oom_s = std::make_shared<Stmt>();
				oom_s->kind = ST_OOM_CHECK;
				oom_s->pos = pos;
				oom_s->body = std::move(ok_b);
				oom_s->else_body = std::move(oom_b);
				stmts->push_back(oom_s);
			} else if (stmts != nullptr) {
				stmts->push_back(make_assume_stmt(no_len_ovf, pos));
				commit_lvalue_assign(ctx, root_var, root_type, lv_steps, updated, stmts, pos);
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					stmts->push_back(make_assign_stmt(ret_targets[0], Type::make_bv(target_int_bits(), true), make_bv(0, append_count, target_int_bits(), true, pos), pos));
				}
			}
			if (single_ret_out) {
				*single_ret_out = make_bv(0, append_count, target_int_bits(), true, pos);
			}
			return true;
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "resize" || ent_name == "resize_dynamic_array")) {
			if (call_node->CallExpr.args.count < 2) return false;
			::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
			bool had_addr_of = false;
			if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
				target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
				had_addr_of = true;
			}
			std::string root_var;
			Type root_type;
			std::vector<LValueStep> lv_steps;
			ExprPtr dyn_e;
			if (target_arg == nullptr || !decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &dyn_e, stmts, !had_addr_of)) {
				report_error(pos, "resize target must be a variable, field, or pointer parameter");
				return true;
			}
			const Type &udyn = unwrap_ref(dyn_e->type);
			ExprPtr new_len = widen_index_to_bv64(lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts), pos);
			if (!ctx->in_contract && stmts != nullptr) {
				stmts->push_back(make_assert_stmt(
					OB_SLICE_BOUNDS,
					ctx->fn ? ctx->fn->name : "",
					"resize length non-negative",
					make_binary(BOP_SGE, new_len, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos),
					pos
				));
			}
			ExprPtr resized = make_slice_sub(dyn_e, make_bv(0, 0, 64, true, pos), new_len, udyn, pos);

			bool wants_err = (ret_targets.size() >= 1 && !ret_targets[0].empty());
			bool do_oom = (ctx->fn != nullptr && ctx->fn->check_oom) || wants_err;
			Type err_t = Type::make_bv(8, false);
			::Type *call_ot = ::type_of_expr(call_node);
			if (call_ot != nullptr && call_ot->kind != ::Type_Invalid) {
				err_t = lower_type(call_ot, pos);
			}

			if (do_oom && stmts != nullptr) {
				std::vector<StmtPtr> ok_b;
				commit_lvalue_assign(ctx, root_var, root_type, lv_steps, resized, &ok_b, pos);
				if (wants_err) {
					ok_b.push_back(make_assign_stmt(ret_targets[0], err_t, make_default_expr(prog, err_t, pos), pos));
				}
				std::vector<StmtPtr> oom_b;
				if (wants_err) {
					ExprPtr oom_val = (err_t.kind == TY_ENUM) ? make_enum_lit(err_t, U128(0, 1), pos) : make_bv(0, 1, bv_width_of(err_t), false, pos);
					oom_b.push_back(make_assign_stmt(ret_targets[0], err_t, oom_val, pos));
				}
				StmtPtr oom_s = std::make_shared<Stmt>();
				oom_s->kind = ST_OOM_CHECK;
				oom_s->pos = pos;
				oom_s->body = std::move(ok_b);
				oom_s->else_body = std::move(oom_b);
				stmts->push_back(oom_s);
			} else if (stmts != nullptr) {
				commit_lvalue_assign(ctx, root_var, root_type, lv_steps, resized, stmts, pos);
			}
			if (single_ret_out) {
				*single_ret_out = make_default_expr(prog, err_t, pos);
			}
			return true;
		}

		if (is_runtime_or_builtin && (ast_name == "clear" || ent_name == "clear_dynamic_array" || ent_name == "clear_map")) {
			if (call_node->CallExpr.args.count >= 1 && stmts != nullptr) {
				::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
				bool had_addr_of = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr_of = true;
				}
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> lv_steps;
				ExprPtr dyn_e;
				if (target_arg != nullptr && decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &dyn_e, stmts, !had_addr_of)) {
					const Type &udyn = unwrap_ref(dyn_e->type);
					ExprPtr cleared = (udyn.kind == TY_MAP)
						? make_map_mk(udyn, pos)
						: make_slice_sub(dyn_e, make_bv(0, 0, 64, true, pos), make_bv(0, 0, 64, true, pos), udyn, pos);
					commit_lvalue_assign(ctx, root_var, root_type, lv_steps, cleared, stmts, pos);
					if (single_ret_out) *single_ret_out = make_unit_lit(pos);
					return true;
				}
			}
		}

		if (is_runtime_or_builtin && (ast_name == "delete_key" || ent_name == "delete_key")) {
			if (call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
				::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
				bool had_addr_of = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr_of = true;
				}
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> lv_steps;
				ExprPtr map_e;
				if (target_arg != nullptr && decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &map_e, stmts, !had_addr_of)) {
					const Type &um = unwrap_ref(map_e->type);
					if (um.kind == TY_MAP && um.key) {
						ExprPtr ke = coerce_to_type(lower_expr(ctx, call_node->CallExpr.args[1], um.key.get(), stmts), *um.key, pos);
						ExprPtr updated = make_map_del(map_e, ke, pos);
						commit_lvalue_assign(ctx, root_var, root_type, lv_steps, updated, stmts, pos);
						if (single_ret_out) *single_ret_out = make_unit_lit(pos);
						return true;
					}
				}
			}
		}

		if (is_runtime_or_builtin && (ast_name == "make" || ent_name == "make_map" || ent_name == "make_map_cap" ||
		    ent_name == "make_slice" || ent_name == "make_dynamic_array" || ent_name == "make_dynamic_array_len" ||
		    ent_name == "make_dynamic_array_len_cap")) {
			if (call_node->CallExpr.args.count >= 1) {
				::Type *call_ot = ::type_of_expr(call_node);
				::Type *first_t = call_ot;
				if (call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 1) {
					first_t = call_ot->Tuple.variables[0]->type;
				}
				::Type *bt = first_t != nullptr ? ::base_type(first_t) : nullptr;
				if (bt != nullptr && bt->kind == ::Type_Map) {
					Type mt = lower_type(first_t, pos);
					ExprPtr mk = make_map_mk(mt, pos);
					if (stmts != nullptr && ret_targets.size() >= 1 && !ret_targets[0].empty()) {
						stmts->push_back(make_assign_stmt(ret_targets[0], mt, mk, pos));
					}
					if (stmts != nullptr && ret_targets.size() >= 2 && !ret_targets[1].empty() &&
					    call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 2) {
						Type err_t = lower_type(call_ot->Tuple.variables[1]->type, pos);
						stmts->push_back(make_assign_stmt(ret_targets[1], err_t, make_default_expr(prog, err_t, pos), pos));
					}
					if (single_ret_out) *single_ret_out = mk;
					return true;
				}
				if (bt != nullptr && (bt->kind == ::Type_Slice || bt->kind == ::Type_DynamicArray)) {
					Type st = lower_type(first_t, pos);
					ExprPtr req_len;
					bool has_len_arg = false;
					if (call_node->CallExpr.args.count >= 2) {
						::Ast *a1 = call_node->CallExpr.args[1];
						if (a1 != nullptr && a1->kind != ::Ast_FieldValue) {
							::Type *a1t = ::type_of_expr(a1);
							::Type *a1bt = a1t != nullptr ? ::base_type(a1t) : nullptr;
							if (a1bt != nullptr && a1bt->kind == ::Type_Basic && (a1bt->Basic.flags & ::BasicFlag_Integer)) {
								req_len = widen_index_to_bv64(lower_expr(ctx, a1, nullptr, stmts), pos);
								has_len_arg = true;
							}
						}
					}
					if (!has_len_arg) {
						req_len = make_bv(0, 0, 64, true, pos);
					}
					if (!ctx->in_contract && stmts != nullptr && has_len_arg) {
						stmts->push_back(make_assert_stmt(
							OB_SLICE_BOUNDS,
							ctx->fn ? ctx->fn->name : "",
							"make length non-negative",
							make_binary(BOP_SGE, req_len, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos),
							pos
						));
					}
					std::string mk_var = (ret_targets.size() >= 1 && !ret_targets[0].empty()) ? ret_targets[0] : fresh_tmp("make");
					if (ctx->local_vars.count(mk_var) == 0) ctx->local_vars[mk_var] = st;
					bool wants_err = (ret_targets.size() >= 2 && !ret_targets[1].empty());
					bool do_oom = (ctx->fn != nullptr && ctx->fn->check_oom) || wants_err;
					Type err_t = Type::make_bv(8, false);
					if (call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 2) {
						err_t = lower_type(call_ot->Tuple.variables[1]->type, pos);
					}
					ExprPtr zero_slice = std::make_shared<Expr>();
					zero_slice->kind = EX_SLICE_MK;
					zero_slice->type = st;
					zero_slice->bool_val = true;
					zero_slice->args.push_back(req_len);
					zero_slice->pos = pos;
					if (stmts != nullptr) {
						if (do_oom) {
							std::vector<StmtPtr> ok_b;
							ok_b.push_back(make_assign_stmt(mk_var, st, zero_slice, pos));
							if (wants_err) ok_b.push_back(make_assign_stmt(ret_targets[1], err_t, make_default_expr(prog, err_t, pos), pos));
							std::vector<StmtPtr> oom_b;
							oom_b.push_back(make_assign_stmt(mk_var, st, make_default_expr(prog, st, pos), pos));
							if (wants_err) {
								ExprPtr oom_val = (err_t.kind == TY_ENUM) ? make_enum_lit(err_t, U128(0, 1), pos) : make_bv(0, 1, bv_width_of(err_t), false, pos);
								oom_b.push_back(make_assign_stmt(ret_targets[1], err_t, oom_val, pos));
							}
							StmtPtr oom_s = std::make_shared<Stmt>();
							oom_s->kind = ST_OOM_CHECK;
							oom_s->pos = pos;
							oom_s->body = std::move(ok_b);
							oom_s->else_body = std::move(oom_b);
							stmts->push_back(oom_s);
						} else {
							stmts->push_back(make_assign_stmt(mk_var, st, zero_slice, pos));
						}
					}
					if (single_ret_out) *single_ret_out = make_var(mk_var, st, pos);
					return true;
				}
			}
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "delete" || ast_name == "free" ||
		     ent_name == "delete_slice" || ent_name == "delete_dynamic_array" ||
		     ent_name == "delete_map" || ent_name == "delete_string" || ent_name == "delete_cstring" ||
		     ent_name == "free")) {
			::Type *call_ot = ::type_of_expr(call_node);
			Type err_t = (call_ot != nullptr && call_ot->kind != ::Type_Invalid) ? lower_type(call_ot, pos) : Type::make_unit();
			if (stmts != nullptr && ret_targets.size() >= 1 && !ret_targets[0].empty() && err_t.kind != TY_UNIT) {
				stmts->push_back(make_assign_stmt(ret_targets[0], err_t, make_default_expr(prog, err_t, pos), pos));
			}
			if (single_ret_out) *single_ret_out = (err_t.kind != TY_UNIT) ? make_default_expr(prog, err_t, pos) : make_unit_lit(pos);
			return true;
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "reserve" || ent_name == "reserve_dynamic_array" || ent_name == "reserve_map")) {
			if (call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
				ExprPtr cap_e = widen_index_to_bv64(lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts), pos);
				if (!ctx->in_contract) {
					stmts->push_back(make_assert_stmt(
						OB_SLICE_BOUNDS,
						ctx->fn ? ctx->fn->name : "",
						"reserve capacity non-negative",
						make_binary(BOP_SGE, cap_e, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos),
						pos
					));
				}
			}
			::Type *call_ot = ::type_of_expr(call_node);
			Type err_t = (call_ot != nullptr && call_ot->kind != ::Type_Invalid) ? lower_type(call_ot, pos) : Type::make_unit();
			bool wants_err = (ret_targets.size() >= 1 && !ret_targets[0].empty() && err_t.kind != TY_UNIT);
			if (wants_err && stmts != nullptr) {
				std::vector<StmtPtr> ok_b;
				ok_b.push_back(make_assign_stmt(ret_targets[0], err_t, make_default_expr(prog, err_t, pos), pos));
				std::vector<StmtPtr> oom_b;
				ExprPtr oom_val = (err_t.kind == TY_ENUM) ? make_enum_lit(err_t, U128(0, 1), pos) : make_bv(0, 1, bv_width_of(err_t), false, pos);
				oom_b.push_back(make_assign_stmt(ret_targets[0], err_t, oom_val, pos));
				StmtPtr oom_s = std::make_shared<Stmt>();
				oom_s->kind = ST_OOM_CHECK;
				oom_s->pos = pos;
				oom_s->body = std::move(ok_b);
				oom_s->else_body = std::move(oom_b);
				stmts->push_back(oom_s);
			}
			if (single_ret_out) *single_ret_out = (err_t.kind != TY_UNIT) ? make_default_expr(prog, err_t, pos) : make_unit_lit(pos);
			return true;
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "shrink" || ent_name == "shrink_dynamic_array")) {
			if (call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
				::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
				bool had_addr_of = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr_of = true;
				}
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> lv_steps;
				ExprPtr dyn_e;
				if (target_arg != nullptr && decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &dyn_e, stmts, !had_addr_of)) {
					const Type &udyn = unwrap_ref(dyn_e->type);
					ExprPtr new_len = widen_index_to_bv64(lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts), pos);
					if (!ctx->in_contract) {
						ExprPtr zero = make_bv(0, 0, 64, true, pos);
						ExprPtr old_len = make_slice_len(dyn_e, pos);
						stmts->push_back(make_assert_stmt(
							OB_SLICE_BOUNDS,
							ctx->fn ? ctx->fn->name : "",
							"shrink length in bounds",
							conjoin(make_binary(BOP_SGE, new_len, zero, Type::make_bool(), false, pos),
							        make_binary(BOP_SLE, new_len, old_len, Type::make_bool(), false, pos), pos),
							pos
						));
					}
					ExprPtr shrunk = make_slice_sub(dyn_e, make_bv(0, 0, 64, true, pos), new_len, udyn, pos);
					commit_lvalue_assign(ctx, root_var, root_type, lv_steps, shrunk, stmts, pos);
				}
			}
			if (single_ret_out) *single_ret_out = make_unit_lit(pos);
			return true;
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "pop" || ast_name == "pop_safe" || ent_name == "pop" || ent_name == "pop_safe")) {
			bool is_safe = (ast_name == "pop_safe" || ent_name == "pop_safe");
			if (call_node->CallExpr.args.count >= 1 && stmts != nullptr) {
				::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
				bool had_addr_of = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr_of = true;
				}
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> lv_steps;
				ExprPtr dyn_e;
				if (target_arg != nullptr && decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &dyn_e, stmts, !had_addr_of)) {
					const Type &udyn = unwrap_ref(dyn_e->type);
					Type elem_t = udyn.elem ? *udyn.elem : Type::make_bv(64, false);
					ExprPtr old_len = make_slice_len(dyn_e, pos);
					ExprPtr zero = make_bv(0, 0, 64, true, pos);
					ExprPtr one = make_bv(0, 1, 64, true, pos);
					ExprPtr last_idx = make_binary(BOP_SUB, old_len, one, Type::make_bv(64, true), true, pos);
					ExprPtr popped = make_slice_get(dyn_e, last_idx, elem_t, pos);
					ExprPtr shrunk = make_slice_sub(dyn_e, zero, last_idx, udyn, pos);
					if (is_safe) {
						ExprPtr has_elem = make_binary(BOP_SGT, old_len, zero, Type::make_bool(), false, pos);
						std::string vname = (ret_targets.size() >= 1 && !ret_targets[0].empty()) ? ret_targets[0] : fresh_tmp("pop");
						if (ctx->local_vars.count(vname) == 0) ctx->local_vars[vname] = elem_t;
						std::vector<StmtPtr> then_b;
						then_b.push_back(make_assign_stmt(vname, elem_t, popped, pos));
						commit_lvalue_assign(ctx, root_var, root_type, lv_steps, shrunk, &then_b, pos);
						if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
							then_b.push_back(make_assign_stmt(ret_targets[1], Type::make_bool(), make_bool(true, pos), pos));
						}
						std::vector<StmtPtr> else_b;
						else_b.push_back(make_assign_stmt(vname, elem_t, make_default_expr(prog, elem_t, pos), pos));
						if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
							else_b.push_back(make_assign_stmt(ret_targets[1], Type::make_bool(), make_bool(false, pos), pos));
						}
						stmts->push_back(make_branch_stmt(has_elem, then_b, else_b, pos));
						if (single_ret_out) *single_ret_out = make_var(vname, elem_t, pos);
						return true;
					} else {
						if (!ctx->in_contract) {
							stmts->push_back(make_assert_stmt(
								OB_SLICE_BOUNDS,
								ctx->fn ? ctx->fn->name : "",
								"pop from non-empty dynamic array",
								make_binary(BOP_SGT, old_len, zero, Type::make_bool(), false, pos),
								pos
							));
						}
						std::string vname = (ret_targets.size() >= 1 && !ret_targets[0].empty()) ? ret_targets[0] : fresh_tmp("pop");
						if (ctx->local_vars.count(vname) == 0) ctx->local_vars[vname] = elem_t;
						stmts->push_back(make_assign_stmt(vname, elem_t, popped, pos));
						commit_lvalue_assign(ctx, root_var, root_type, lv_steps, shrunk, stmts, pos);
						if (single_ret_out) *single_ret_out = make_var(vname, elem_t, pos);
						return true;
					}
				}
			}
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "ordered_remove" || ast_name == "unordered_remove" ||
		     ent_name == "ordered_remove" || ent_name == "unordered_remove")) {
			if (call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
				::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
				bool had_addr_of = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr_of = true;
				}
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> lv_steps;
				ExprPtr dyn_e;
				if (target_arg != nullptr && decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &dyn_e, stmts, !had_addr_of)) {
					const Type &udyn = unwrap_ref(dyn_e->type);
					ExprPtr idx_e = widen_index_to_bv64(lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts), pos);
					ExprPtr old_len = make_slice_len(dyn_e, pos);
					ExprPtr zero = make_bv(0, 0, 64, true, pos);
					if (!ctx->in_contract) {
						stmts->push_back(make_assert_stmt(
							OB_SLICE_BOUNDS,
							ctx->fn ? ctx->fn->name : "",
							"remove index in bounds",
							conjoin(make_binary(BOP_SGE, idx_e, zero, Type::make_bool(), false, pos),
							        make_binary(BOP_SLT, idx_e, old_len, Type::make_bool(), false, pos), pos),
							pos
						));
					}
					std::string nv = fresh_tmp("rem");
					ctx->local_vars[nv] = udyn;
					stmts->push_back(make_havoc_stmt(nv, udyn, pos));
					ExprPtr new_len = make_binary(BOP_SUB, old_len, make_bv(0, 1, 64, true, pos), Type::make_bv(64, true), true, pos);
					stmts->push_back(make_assume_stmt(make_binary(BOP_EQ, make_slice_len(make_var(nv, udyn, pos), pos), new_len, Type::make_bool(), false, pos), pos));
					commit_lvalue_assign(ctx, root_var, root_type, lv_steps, make_var(nv, udyn, pos), stmts, pos);
				}
			}
			if (single_ret_out) *single_ret_out = make_unit_lit(pos);
			return true;
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "inject_at" || ent_name == "inject_at_elem" || ent_name == "inject_at_elems")) {
			if (call_node->CallExpr.args.count >= 3 && stmts != nullptr) {
				::Ast *target_arg = ::unparen_expr(call_node->CallExpr.args[0]);
				bool had_addr_of = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr_of = true;
				}
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> lv_steps;
				ExprPtr dyn_e;
				if (target_arg != nullptr && decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &dyn_e, stmts, !had_addr_of)) {
					const Type &udyn = unwrap_ref(dyn_e->type);
					ExprPtr idx_e = widen_index_to_bv64(lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts), pos);
					(void)lower_expr(ctx, call_node->CallExpr.args[2], udyn.elem ? udyn.elem.get() : nullptr, stmts);
					ExprPtr old_len = make_slice_len(dyn_e, pos);
					ExprPtr zero = make_bv(0, 0, 64, true, pos);
					if (!ctx->in_contract) {
						stmts->push_back(make_assert_stmt(
							OB_SLICE_BOUNDS,
							ctx->fn ? ctx->fn->name : "",
							"inject_at index in bounds",
							conjoin(make_binary(BOP_SGE, idx_e, zero, Type::make_bool(), false, pos),
							        make_binary(BOP_SLE, idx_e, old_len, Type::make_bool(), false, pos), pos),
							pos
						));
					}
					std::string nv = fresh_tmp("inj");
					ctx->local_vars[nv] = udyn;
					stmts->push_back(make_havoc_stmt(nv, udyn, pos));
					ExprPtr new_len = make_binary(BOP_ADD, old_len, make_bv(0, 1, 64, true, pos), Type::make_bv(64, true), true, pos);
					stmts->push_back(make_assume_stmt(make_binary(BOP_EQ, make_slice_len(make_var(nv, udyn, pos), pos), new_len, Type::make_bool(), false, pos), pos));
					commit_lvalue_assign(ctx, root_var, root_type, lv_steps, make_var(nv, udyn, pos), stmts, pos);
				}
			}
			::Type *call_ot = ::type_of_expr(call_node);
			Type ret_t = (call_ot != nullptr && call_ot->kind != ::Type_Invalid) ? lower_type(call_ot, pos) : Type::make_bool();
			if (stmts != nullptr && ret_targets.size() >= 1 && !ret_targets[0].empty()) {
				stmts->push_back(make_assign_stmt(ret_targets[0], ret_t, make_default_expr(prog, ret_t, pos), pos));
			}
			if (single_ret_out) *single_ret_out = make_default_expr(prog, ret_t, pos);
			return true;
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "copy" || ent_name == "copy_slice" || ent_name == "copy_from_string")) {
			if (call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
				::Ast *dst_arg = ::unparen_expr(call_node->CallExpr.args[0]);
				ExprPtr dst_e = lower_expr(ctx, dst_arg, nullptr, stmts);
				ExprPtr src_e = lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts);
				ExprPtr dlen = make_slice_len(dst_e, pos);
				ExprPtr slen = make_slice_len(src_e, pos);
				ExprPtr n_e = make_ite(make_binary(BOP_SLT, dlen, slen, Type::make_bool(), false, pos), dlen, slen, pos);
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> lv_steps;
				ExprPtr lv_read;
				bool prev_sup = suppress_errors;
				suppress_errors = true;
				bool can_lv = decompose_lvalue(ctx, dst_arg, &root_var, &root_type, &lv_steps, &lv_read, stmts, false);
				suppress_errors = prev_sup;
				if (can_lv) {
					const Type &udst = unwrap_ref(lv_read->type);
					std::string nv = fresh_tmp("copy_dst");
					ctx->local_vars[nv] = udst;
					stmts->push_back(make_havoc_stmt(nv, udst, pos));
					stmts->push_back(make_assume_stmt(make_binary(BOP_EQ, make_slice_len(make_var(nv, udst, pos), pos), dlen, Type::make_bool(), false, pos), pos));
					commit_lvalue_assign(ctx, root_var, root_type, lv_steps, make_var(nv, udst, pos), stmts, pos);
				}
				Type ret_t = Type::make_bv(target_int_bits(), true);
				ExprPtr n_ret = coerce_to_type(n_e, ret_t, pos);
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					stmts->push_back(make_assign_stmt(ret_targets[0], ret_t, n_ret, pos));
				}
				if (single_ret_out) *single_ret_out = n_ret;
				return true;
			}
		}

		if ((ent_pkg == "strings" || pkg_alias == "strings") &&
		    (ast_name == "has_prefix" || ast_name == "has_suffix" || ent_name == "has_prefix" || ent_name == "has_suffix")) {
			if (call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
				ExprPtr s_e = lower_expr(ctx, call_node->CallExpr.args[0], nullptr, stmts);
				ExprPtr p_e = lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts);
				std::string rv = (ret_targets.size() >= 1 && !ret_targets[0].empty()) ? ret_targets[0] : fresh_tmp("str_p");
				ctx->local_vars[rv] = Type::make_bool();
				stmts->push_back(make_havoc_stmt(rv, Type::make_bool(), pos));
				ExprPtr rv_e = make_var(rv, Type::make_bool(), pos);
				ExprPtr len_ok = make_binary(BOP_SGE, make_slice_len(s_e, pos), make_slice_len(p_e, pos), Type::make_bool(), false, pos);
				stmts->push_back(make_assume_stmt(make_binary(BOP_IMPLIES, rv_e, len_ok, Type::make_bool(), false, pos), pos));
				if (single_ret_out) *single_ret_out = rv_e;
				return true;
			}
		}

		if ((ent_pkg == "strings" || pkg_alias == "strings") &&
		    (ast_name == "index_byte" || ast_name == "last_index_byte" || ast_name == "index" ||
		     ent_name == "index_byte" || ent_name == "last_index_byte" || ent_name == "index")) {
			if (call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
				ExprPtr s_e = lower_expr(ctx, call_node->CallExpr.args[0], nullptr, stmts);
				(void)lower_expr(ctx, call_node->CallExpr.args[1], nullptr, stmts);
				Type it = Type::make_bv(target_int_bits(), true);
				std::string rv = (ret_targets.size() >= 1 && !ret_targets[0].empty()) ? ret_targets[0] : fresh_tmp("str_i");
				ctx->local_vars[rv] = it;
				stmts->push_back(make_havoc_stmt(rv, it, pos));
				ExprPtr rv_e = make_var(rv, it, pos);
				ExprPtr lo_ok = make_binary(BOP_SGE, rv_e, make_bv(0, (uint64_t)-1LL, target_int_bits(), true, pos), Type::make_bool(), false, pos);
				ExprPtr hi_ok = make_binary(BOP_SLT, widen_index_to_bv64(rv_e, pos), make_slice_len(s_e, pos), Type::make_bool(), false, pos);
				stmts->push_back(make_assume_stmt(conjoin(lo_ok, hi_ok, pos), pos));
				if (single_ret_out) *single_ret_out = rv_e;
				return true;
			}
		}

		if (is_runtime_or_builtin && (ast_name == "new" || ent_name == "new")) {
			::Type *call_ot = ::type_of_expr(call_node);
			::Type *first_t = call_ot;
			if (call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 1) {
				first_t = call_ot->Tuple.variables[0]->type;
			}
			Type pt = (first_t != nullptr && first_t->kind != ::Type_Invalid) ? lower_type(first_t, pos) : Type::make_unit();
			ExprPtr def_v = make_default_expr(prog, unwrap_ref(pt), pos);
			if (stmts != nullptr && ret_targets.size() >= 1 && !ret_targets[0].empty()) {
				stmts->push_back(make_assign_stmt(ret_targets[0], pt, def_v, pos));
			}
			if (stmts != nullptr && ret_targets.size() >= 2 && !ret_targets[1].empty() &&
			    call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 2) {
				Type err_t = lower_type(call_ot->Tuple.variables[1]->type, pos);
				stmts->push_back(make_assign_stmt(ret_targets[1], err_t, make_default_expr(prog, err_t, pos), pos));
			}
			if (single_ret_out) *single_ret_out = def_v;
			return true;
		}

		if ((ent_pkg == "log" || pkg_alias == "log" || is_runtime_or_builtin) &&
		    (ast_name == "assert" || ast_name == "assertf" || ast_name == "ensure" ||
		     ent_name == "assert" || ent_name == "assertf" || ent_name == "ensure")) {
			if (call_node->CallExpr.args.count >= 1 && stmts != nullptr) {
				ExprPtr cond = lower_expr(ctx, call_node->CallExpr.args[0], nullptr, stmts);
				stmts->push_back(make_assert_stmt(
					OB_ASSERT,
					ctx->fn ? ctx->fn->name : "",
					"assertion " + ast_name,
					cond,
					pos
				));
				stmts->push_back(make_assume_stmt(cond, pos));
				if (single_ret_out) *single_ret_out = make_unit_lit(pos);
				return true;
			}
		}

		if ((ent_pkg == "log" || pkg_alias == "log" || is_runtime_or_builtin) &&
		    (ast_name == "panic" || ast_name == "panicf" || ent_name == "panic" || ent_name == "panicf")) {
			if (stmts != nullptr) {
				stmts->push_back(make_assert_stmt(
					OB_ASSERT,
					ctx->fn ? ctx->fn->name : "",
					"unreachable panic",
					make_bool(false, pos),
					pos
				));
				stmts->push_back(make_assume_stmt(make_bool(false, pos), pos));
				if (single_ret_out) *single_ret_out = make_unit_lit(pos);
				return true;
			}
		}

		if ((ent_pkg == "intrinsics" || pkg_alias == "intrinsics") &&
		    (ast_name == "overflow_add" || ast_name == "overflow_sub" || ast_name == "overflow_mul" ||
		     ent_name == "overflow_add" || ent_name == "overflow_sub" || ent_name == "overflow_mul") &&
		    call_node->CallExpr.args.count >= 2 && stmts != nullptr) {
			ExprPtr lhs_e = lower_expr(ctx, call_node->CallExpr.args[0], nullptr, stmts);
			Type lt = unwrap_ref(lhs_e->type);
			ExprPtr rhs_e = coerce_to_type(lower_expr(ctx, call_node->CallExpr.args[1], &lt, stmts), lt, pos);
			bool is_signed = bv_signed_of(lt);
			BinaryOp bop = BOP_ADD;
			OverflowOp okind = OVF_ADD;
			if (ast_name == "overflow_sub" || ent_name == "overflow_sub") {
				bop = BOP_SUB;
				okind = OVF_SUB;
			} else if (ast_name == "overflow_mul" || ent_name == "overflow_mul") {
				bop = BOP_MUL;
				okind = OVF_MUL;
			}
			ExprPtr res_e = make_binary(bop, lhs_e, rhs_e, lt, true, pos);
			ExprPtr ovf_e = make_unary(UOP_NOT, make_no_overflow(okind, lhs_e, rhs_e, is_signed, pos), Type::make_bool(), pos);
			if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
				stmts->push_back(make_assign_stmt(ret_targets[0], lt, res_e, pos));
			}
			if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
				stmts->push_back(make_assign_stmt(ret_targets[1], Type::make_bool(), ovf_e, pos));
			}
			if (single_ret_out) *single_ret_out = res_e;
			return true;
		}

		if ((ent_pkg == "fmt" || pkg_alias == "fmt") &&
		    (ast_name == "tprintf" || ent_name == "tprintf") &&
		    call_node->CallExpr.args.count >= 1 && stmts != nullptr) {
			bool non_empty_fmt = false;
			::Ast *fmt_arg = ::unparen_expr(call_node->CallExpr.args[0]);
			if (fmt_arg != nullptr && fmt_arg->tav.value().kind == ::ExactValue_String) {
				::String fs = fmt_arg->tav.value().value_string;
				for (isize fi = 0; fi < fs.len && fs.text != nullptr; fi++) {
					u8 ch = fs.text[fi];
					if (ch != '%') {
						non_empty_fmt = true;
						break;
					}
					fi++;
					if (fi < fs.len && fs.text[fi] == '%') {
						non_empty_fmt = true;
						break;
					}
					while (fi < fs.len && (fs.text[fi] == '-' || fs.text[fi] == '+' || fs.text[fi] == '#' || fs.text[fi] == '0' || fs.text[fi] == '.' || (fs.text[fi] >= '0' && fs.text[fi] <= '9'))) {
						fi++;
					}
				}
			}
			for (isize ai = 0; ai < call_node->CallExpr.args.count; ai++) {
				::Ast *a = call_node->CallExpr.args[ai];
				if (a->kind == ::Ast_FieldValue) a = a->FieldValue.value;
				if (a != nullptr && a->tav.mode != ::Addressing_Type) {
					(void)lower_expr(ctx, a, nullptr, stmts);
				}
			}
			Type str_t = Type::make_slice(Type::make_bv(8, false));
			std::string rv = fresh_tmp("tprintf");
			ctx->local_vars[rv] = str_t;
			stmts->push_back(make_havoc_stmt(rv, str_t, pos));
			if (non_empty_fmt) {
				stmts->push_back(make_assume_stmt(
					make_binary(BOP_SGE, make_slice_len(make_var(rv, str_t, pos), pos), make_bv(0, 1, 64, true, pos), Type::make_bool(), false, pos),
					pos
				));
			}
			ExprPtr res_e = make_var(rv, str_t, pos);
			if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
				stmts->push_back(make_assign_stmt(ret_targets[0], str_t, res_e, pos));
			}
			if (single_ret_out) *single_ret_out = res_e;
			return true;
		}

		if ((ent_pkg == "slice" || pkg_alias == "slice") &&
		    (ast_name == "clone" || ent_name == "clone") &&
		    call_node->CallExpr.args.count >= 1 && stmts != nullptr) {
			ExprPtr src_e = lower_expr(ctx, call_node->CallExpr.args[0], nullptr, stmts);
			for (isize ai = 1; ai < call_node->CallExpr.args.count; ai++) {
				::Ast *a = call_node->CallExpr.args[ai];
				if (a->kind == ::Ast_FieldValue) a = a->FieldValue.value;
				if (a != nullptr && a->tav.mode != ::Addressing_Type) {
					(void)lower_expr(ctx, a, nullptr, stmts);
				}
			}
			Type slice_t = unwrap_ref(src_e->type);
			if (slice_t.kind == TY_DYN_ARRAY && slice_t.elem) {
				slice_t = Type::make_slice(*slice_t.elem);
			}
			ExprPtr slen = make_slice_len(src_e, pos);
			Type err_t = Type::make_bv(8, false);
			::Type *call_ot = ::type_of_expr(call_node);
			if (call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 2) {
				err_t = lower_type(call_ot->Tuple.variables[1]->type, pos);
			}
			bool wants_err = (ret_targets.size() >= 2 && !ret_targets[1].empty());
			bool do_oom = (ctx->fn != nullptr && ctx->fn->check_oom) || wants_err;
			std::string rv = fresh_tmp("sclone");
			ctx->local_vars[rv] = slice_t;
			if (do_oom) {
				std::vector<StmtPtr> ok_b;
				ok_b.push_back(make_havoc_stmt(rv, slice_t, pos));
				ok_b.push_back(make_assume_stmt(make_binary(BOP_EQ, make_slice_len(make_var(rv, slice_t, pos), pos), slen, Type::make_bool(), false, pos), pos));
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					ok_b.push_back(make_assign_stmt(ret_targets[0], slice_t, make_var(rv, slice_t, pos), pos));
				}
				if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
					ok_b.push_back(make_assign_stmt(ret_targets[1], err_t, make_default_expr(prog, err_t, pos), pos));
				}
				std::vector<StmtPtr> oom_b;
				oom_b.push_back(make_assign_stmt(rv, slice_t, make_default_expr(prog, slice_t, pos), pos));
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					oom_b.push_back(make_assign_stmt(ret_targets[0], slice_t, make_default_expr(prog, slice_t, pos), pos));
				}
				if (ret_targets.size() >= 2 && !ret_targets[1].empty()) {
					ExprPtr oom_val = (err_t.kind == TY_ENUM) ? make_enum_lit(err_t, U128(0, 1), pos) : make_bv(0, 1, bv_width_of(err_t), false, pos);
					oom_b.push_back(make_assign_stmt(ret_targets[1], err_t, oom_val, pos));
				}
				StmtPtr oom_s = std::make_shared<Stmt>();
				oom_s->kind = ST_OOM_CHECK;
				oom_s->pos = pos;
				oom_s->body = std::move(ok_b);
				oom_s->else_body = std::move(oom_b);
				stmts->push_back(oom_s);
			} else {
				stmts->push_back(make_havoc_stmt(rv, slice_t, pos));
				stmts->push_back(make_assume_stmt(make_binary(BOP_EQ, make_slice_len(make_var(rv, slice_t, pos), pos), slen, Type::make_bool(), false, pos), pos));
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					stmts->push_back(make_assign_stmt(ret_targets[0], slice_t, make_var(rv, slice_t, pos), pos));
				}
			}
			if (single_ret_out) *single_ret_out = make_var(rv, slice_t, pos);
			return true;
		}

		if (is_runtime_or_builtin &&
		    (ast_name == "map_insert" || ent_name == "map_insert") &&
		    call_node->CallExpr.args.count >= 3 && stmts != nullptr) {
			::Ast *raw_arg0 = ::unparen_expr(call_node->CallExpr.args[0]);
			bool had_addr_of = (raw_arg0 != nullptr && raw_arg0->kind == ::Ast_UnaryExpr && raw_arg0->UnaryExpr.op.kind == ::Token_And);
			::Ast *target_arg = had_addr_of ? ::unparen_expr(raw_arg0->UnaryExpr.expr) : raw_arg0;
			std::string root_var;
			Type root_type;
			std::vector<LValueStep> lv_steps;
			ExprPtr map_e;
			if (target_arg != nullptr && decompose_lvalue(ctx, target_arg, &root_var, &root_type, &lv_steps, &map_e, stmts, !had_addr_of)) {
				const Type &mt = unwrap_ref(map_e->type);
				ExprPtr key_e = lower_expr(ctx, call_node->CallExpr.args[1], mt.key ? mt.key.get() : nullptr, stmts);
				if (mt.key) key_e = coerce_to_type(key_e, *mt.key, pos);
				ExprPtr val_e = lower_expr(ctx, call_node->CallExpr.args[2], mt.elem ? mt.elem.get() : nullptr, stmts);
				if (mt.elem) val_e = coerce_to_type(val_e, *mt.elem, pos);
				Type ret_t = mt.elem ? Type::make_ref(*mt.elem) : Type::make_ref(val_e->type);
				std::string rv = fresh_tmp("mapins");
				ctx->local_vars[rv] = ret_t;
				ctx->local_vars[rv + "$is_nil"] = Type::make_bool();
				std::vector<StmtPtr> ok_b;
				if (mt.kind == TY_MAP) {
					ExprPtr updated = make_map_set(map_e, key_e, val_e, pos);
					commit_lvalue_assign(ctx, root_var, root_type, lv_steps, updated, &ok_b, pos);
				}
				ok_b.push_back(make_assign_stmt(rv, ret_t, coerce_to_type(val_e, ret_t, pos), pos));
				ok_b.push_back(make_assign_stmt(rv + "$is_nil", Type::make_bool(), make_bool(false, pos), pos));
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					ok_b.push_back(make_assign_stmt(ret_targets[0], ret_t, make_var(rv, ret_t, pos), pos));
				}
				std::vector<StmtPtr> oom_b;
				oom_b.push_back(make_assign_stmt(rv, ret_t, make_default_expr(prog, ret_t, pos), pos));
				oom_b.push_back(make_assign_stmt(rv + "$is_nil", Type::make_bool(), make_bool(true, pos), pos));
				if (ret_targets.size() >= 1 && !ret_targets[0].empty()) {
					oom_b.push_back(make_assign_stmt(ret_targets[0], ret_t, make_var(rv, ret_t, pos), pos));
				}
				StmtPtr oom_s = std::make_shared<Stmt>();
				oom_s->kind = ST_OOM_CHECK;
				oom_s->pos = pos;
				oom_s->body = std::move(ok_b);
				oom_s->else_body = std::move(oom_b);
				stmts->push_back(oom_s);
				if (single_ret_out) *single_ret_out = make_var(rv, ret_t, pos);
				return true;
			}
		}

		if ((ent_pkg == "slice" || pkg_alias == "slice") &&
		    (ast_name == "sort_by" || ast_name == "sort" || ast_name == "sort_by_cmp" ||
		     ent_name == "sort_by" || ent_name == "sort" || ent_name == "sort_by_cmp")) {
			if (call_node->CallExpr.args.count >= 1 && stmts != nullptr) {
				::Ast *arg0 = ::unparen_expr(call_node->CallExpr.args[0]);
				bool is_partial_slice = (arg0 != nullptr && arg0->kind == ::Ast_SliceExpr &&
				                         (arg0->SliceExpr.low != nullptr || arg0->SliceExpr.high != nullptr));
				std::string target_var = extract_var_from_ptr_arg(arg0);
				if (!target_var.empty() && ctx->local_vars.count(target_var) > 0) {
					Type st = unwrap_ref(ctx->local_vars[target_var]);
					ExprPtr sort_lo;
					ExprPtr sort_hi;
					if (is_partial_slice) {
						ExprPtr base_e = make_var(target_var, st, pos);
						ExprPtr len_e = make_slice_len(base_e, pos);
						sort_lo = arg0->SliceExpr.low != nullptr
							? widen_index_to_bv64(lower_expr(ctx, arg0->SliceExpr.low, nullptr, stmts), pos)
							: make_bv(0, 0, 64, true, pos);
						sort_hi = arg0->SliceExpr.high != nullptr
							? widen_index_to_bv64(lower_expr(ctx, arg0->SliceExpr.high, nullptr, stmts), pos)
							: len_e;
						if (!ctx->in_contract) {
							ExprPtr zero = make_bv(0, 0, 64, true, pos);
							ExprPtr c1 = make_binary(BOP_SGE, sort_lo, zero, Type::make_bool(), false, pos);
							ExprPtr c2 = make_binary(BOP_SLE, sort_lo, sort_hi, Type::make_bool(), false, pos);
							ExprPtr c3 = make_binary(BOP_SLE, sort_hi, len_e, Type::make_bool(), false, pos);
							stmts->push_back(make_assert_stmt(
								OB_SLICE_BOUNDS,
								ctx->fn ? ctx->fn->name : "",
								"sort slice range in bounds",
								conjoin(conjoin(c1, c2, pos), c3, pos),
								pos
							));
						}
					}
					bool recognized_sort = (ast_name == "sort" || ent_name == "sort");
					std::string sort_field;
					bool sort_desc = false;
					if (!recognized_sort && call_node->CallExpr.args.count >= 2) {
						::Ast *cmp = ::unparen_expr(call_node->CallExpr.args[1]);
						if (cmp != nullptr && cmp->kind == ::Ast_ProcLit &&
						    cmp->ProcLit.type != nullptr && cmp->ProcLit.type->kind == ::Ast_ProcType &&
						    cmp->ProcLit.type->ProcType.params != nullptr &&
						    cmp->ProcLit.body != nullptr && cmp->ProcLit.body->kind == ::Ast_BlockStmt &&
						    cmp->ProcLit.body->BlockStmt.stmts.count == 1) {
							std::vector<std::string> pnames;
							for (isize fi = 0; fi < cmp->ProcLit.type->ProcType.params->FieldList.list.count; fi++) {
								::Ast *fld = cmp->ProcLit.type->ProcType.params->FieldList.list[fi];
								if (fld != nullptr && fld->kind == ::Ast_Field) {
									for (isize ni = 0; ni < fld->Field.names.count; ni++) {
										::Ast *nm = fld->Field.names[ni];
										if (nm != nullptr && nm->kind == ::Ast_Ident) {
											pnames.push_back(odin_str(nm->Ident.token.string));
										}
									}
								}
							}
							::Ast *only_st = cmp->ProcLit.body->BlockStmt.stmts[0];
							if (pnames.size() == 2 && only_st != nullptr && only_st->kind == ::Ast_ReturnStmt &&
							    only_st->ReturnStmt.results.count == 1) {
								::Ast *ret_e = ::unparen_expr(only_st->ReturnStmt.results[0]);
								if (ret_e != nullptr && ret_e->kind == ::Ast_BinaryExpr &&
								    (ret_e->BinaryExpr.op.kind == ::Token_Lt || ret_e->BinaryExpr.op.kind == ::Token_Gt)) {
									::Ast *lhs = ::unparen_expr(ret_e->BinaryExpr.left);
									::Ast *rhs = ::unparen_expr(ret_e->BinaryExpr.right);
									if (lhs != nullptr && rhs != nullptr &&
									    lhs->kind == ::Ast_SelectorExpr && rhs->kind == ::Ast_SelectorExpr &&
									    lhs->SelectorExpr.expr != nullptr && rhs->SelectorExpr.expr != nullptr &&
									    lhs->SelectorExpr.selector != nullptr && rhs->SelectorExpr.selector != nullptr) {
										::Ast *le = ::unparen_expr(lhs->SelectorExpr.expr);
										::Ast *re = ::unparen_expr(rhs->SelectorExpr.expr);
										if (le != nullptr && re != nullptr && le->kind == ::Ast_Ident && re->kind == ::Ast_Ident &&
										    lhs->SelectorExpr.selector->kind == ::Ast_Ident && rhs->SelectorExpr.selector->kind == ::Ast_Ident) {
											std::string lf = odin_str(lhs->SelectorExpr.selector->Ident.token.string);
											std::string rf = odin_str(rhs->SelectorExpr.selector->Ident.token.string);
											std::string ln = odin_str(le->Ident.token.string);
											std::string rn = odin_str(re->Ident.token.string);
											if (lf == rf && ln == pnames[0] && rn == pnames[1]) {
												recognized_sort = true;
												sort_field = lf;
												sort_desc = (ret_e->BinaryExpr.op.kind == ::Token_Gt);
											} else if (lf == rf && ln == pnames[1] && rn == pnames[0]) {
												recognized_sort = true;
												sort_field = lf;
												sort_desc = (ret_e->BinaryExpr.op.kind == ::Token_Lt);
											}
										}
									} else if (lhs != nullptr && rhs != nullptr &&
									           lhs->kind == ::Ast_Ident && rhs->kind == ::Ast_Ident) {
										std::string ln = odin_str(lhs->Ident.token.string);
										std::string rn = odin_str(rhs->Ident.token.string);
										if (ln == pnames[0] && rn == pnames[1]) {
											recognized_sort = true;
											sort_desc = (ret_e->BinaryExpr.op.kind == ::Token_Gt);
										} else if (ln == pnames[1] && rn == pnames[0]) {
											recognized_sort = true;
											sort_desc = (ret_e->BinaryExpr.op.kind == ::Token_Lt);
										}
									}
								}
							}
						}
					}
					if (recognized_sort) {
						StmtPtr ss = std::make_shared<Stmt>();
						ss->kind = ST_SORT;
						ss->pos = pos;
						ss->target_var = target_var;
						ss->target_type = st;
						ss->sort_field = sort_field;
						ss->sort_descending = sort_desc;
						ss->sort_lo = sort_lo;
						ss->sort_hi = sort_hi;
						stmts->push_back(ss);
					} else {
						std::string len_tmp = fresh_tmp("sort_len");
						ctx->local_vars[len_tmp] = Type::make_bv(64, true);
						stmts->push_back(make_assign_stmt(len_tmp, Type::make_bv(64, true), make_slice_len(make_var(target_var, st, pos), pos), pos));
						stmts->push_back(make_havoc_stmt(target_var, st, pos));
						stmts->push_back(make_assume_stmt(
							make_binary(BOP_EQ, make_slice_len(make_var(target_var, st, pos), pos), make_var(len_tmp, Type::make_bv(64, true), pos), Type::make_bool(), false, pos),
							pos
						));
					}
					if (single_ret_out) *single_ret_out = make_unit_lit(pos);
					return true;
				}
			}
		}

		return false;
	}

	ExprPtr lower_builtin_call(FuncCtx *ctx, ::Ast *node, ::Entity *be, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		::BuiltinProcId id = (::BuiltinProcId)be->Builtin.id;
		::Slice<::Ast *> args = node->CallExpr.args;
		if (id == ::BuiltinProc_unreachable || id == ::BuiltinProc_trap || id == ::BuiltinProc_debug_trap) {
			if (!ctx->in_contract && stmts != nullptr) {
				stmts->push_back(make_assert_stmt(
					OB_ASSERT,
					ctx->fn ? ctx->fn->name : "",
					"unreachable code reached",
					make_bool(false, pos),
					pos
				));
				stmts->push_back(make_assume_stmt(make_bool(false, pos), pos));
			}
			return make_unit_lit(pos);
		}
		::Type *res_ot = ::type_of_expr(node);
		bool res_ot_valid = (res_ot != nullptr && res_ot->kind != ::Type_Invalid &&
		                     !(res_ot->kind == ::Type_Basic && res_ot->Basic.kind == ::Basic_Invalid));
		Type res_t = res_ot_valid
			? lower_type(res_ot, pos)
			: (expected_t ? *expected_t : Type::make_bv(target_int_bits(), true));

		switch (id) {
		case ::BuiltinProc_len: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			const Type &at = unwrap_ref(a->type);
			ExprPtr le = (at.kind == TY_MAP) ? make_map_len(a, pos) : make_slice_len(a, pos);
			return coerce_to_type(le, res_t, pos);
		}
		case ::BuiltinProc_cap: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			ExprPtr ce = make_slice_cap(a, pos);
			return coerce_to_type(ce, res_t, pos);
		}
		case ::BuiltinProc_min:
		case ::BuiltinProc_max: {
			bool is_min = (id == ::BuiltinProc_min);
			if (args.count == 1 && args[0]->tav.mode == ::Addressing_Type) {
				Type tt = lower_type(args[0]->tav.type, pos);
				uint32_t w = bv_width_of(tt);
				bool s = bv_signed_of(tt);
				if (is_min) {
					if (!s) return make_bv(0, 0, w, false, pos);
					U128 mv = (w <= 64) ? U128(0, uint64_t(1) << (w - 1)) : U128(uint64_t(1) << (w - 65), 0);
					return make_bv(mv.hi, mv.lo, w, true, pos);
				} else {
					if (!s) {
						U128 mv = u128_mask(U128(~uint64_t(0), ~uint64_t(0)), w);
						return make_bv(mv.hi, mv.lo, w, false, pos);
					}
					U128 mv = u128_mask(U128(~uint64_t(0), ~uint64_t(0)), w - 1);
					return make_bv(mv.hi, mv.lo, w, true, pos);
				}
			}
			if (args.count >= 2) {
				ExprPtr acc = lower_expr(ctx, args[0], &res_t, stmts);
				for (isize i = 1; i < args.count; i++) {
					ExprPtr cur = lower_expr(ctx, args[i], &res_t, stmts);
					ExprPtr cmp = lower_binary_op(ctx, is_min ? ::Token_Lt : ::Token_Gt, acc, cur, Type::make_bool(), stmts, pos);
					acc = make_ite(cmp, acc, cur, pos);
				}
				return acc;
			}
			break;
		}
		case ::BuiltinProc_abs: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], &res_t, stmts);
			const Type &at = unwrap_ref(a->type);
			if (!ctx->in_contract && !ctx->is_wrapping && is_bv_like(at) && bv_signed_of(at)) {
				uint32_t w = bv_width_of(at);
				U128 min_s = (w <= 64) ? U128(0, uint64_t(1) << (w - 1)) : U128(uint64_t(1) << (w - 65), 0);
				stmts->push_back(make_assert_stmt(
					OB_OVERFLOW,
					ctx->fn ? ctx->fn->name : "",
					"abs overflow check",
					make_binary(BOP_NE, a, make_bv(min_s.hi, min_s.lo, w, true, pos), Type::make_bool(), false, pos),
					pos
				));
			}
			return make_unary(UOP_ABS, a, a->type, pos);
		}
		case ::BuiltinProc_clamp: {
			if (args.count < 3) break;
			ExprPtr x = lower_expr(ctx, args[0], &res_t, stmts);
			ExprPtr lo = lower_expr(ctx, args[1], &res_t, stmts);
			ExprPtr hi = lower_expr(ctx, args[2], &res_t, stmts);
			ExprPtr c_lo = lower_binary_op(ctx, ::Token_Lt, x, lo, Type::make_bool(), stmts, pos);
			ExprPtr step1 = make_ite(c_lo, lo, x, pos);
			ExprPtr c_hi = lower_binary_op(ctx, ::Token_Gt, step1, hi, Type::make_bool(), stmts, pos);
			return make_ite(c_hi, hi, step1, pos);
		}
		case ::BuiltinProc_size_of: {
			if (args.count >= 1) {
				::Type *ot = (args[0]->tav.mode == ::Addressing_Type) ? args[0]->tav.type : ::type_of_expr(args[0]);
				int64_t sz = ot ? ::type_size_of(ot) : 0;
				return make_bv(0, (uint64_t)sz, bv_width_of(res_t), bv_signed_of(res_t), pos);
			}
			break;
		}
		case ::BuiltinProc_align_of: {
			if (args.count >= 1) {
				::Type *ot = (args[0]->tav.mode == ::Addressing_Type) ? args[0]->tav.type : ::type_of_expr(args[0]);
				int64_t al = ot ? ::type_align_of(ot) : 1;
				return make_bv(0, (uint64_t)al, bv_width_of(res_t), bv_signed_of(res_t), pos);
			}
			break;
		}
		case ::BuiltinProc_offset_of:
		case ::BuiltinProc_offset_of_by_string:
		case ::BuiltinProc_typeid_of: {
			ExprPtr a = std::make_shared<Expr>();
			a->kind = EX_ANY;
			a->type = res_t;
			a->pos = pos;
			return a;
		}
		case ::BuiltinProc_raw_data: {
			if (args.count >= 1) {
				ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
				if (a) {
					const Type &at = unwrap_ref(a->type);
					if ((at.kind == TY_DYN_ARRAY || at.kind == TY_FIXED_ARRAY) && unwrap_ref(res_t).kind == TY_SLICE) {
						ExprPtr zero = make_bv(0, 0, target_int_bits(), true, pos);
						ExprPtr slen = (at.kind == TY_FIXED_ARRAY)
							? make_bv(0, at.array_len, target_int_bits(), true, pos)
							: make_slice_len(a, pos);
						ExprPtr sub = std::make_shared<Expr>();
						sub->kind = EX_SLICE_SUB;
						sub->type = unwrap_ref(res_t);
						sub->pos = pos;
						sub->args.push_back(a);
						sub->args.push_back(zero);
						sub->args.push_back(slen);
						return sub;
					}
				}
				return coerce_to_type(a, res_t, pos);
			}
			break;
		}
		case ::BuiltinProc_reverse_bits: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_BITREV, a, res_t, pos);
		}
		case ::BuiltinProc_byte_swap: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_BSWAP, a, res_t, pos);
		}
		case ::BuiltinProc_fused_mul_add: {
			if (args.count < 3) break;
			ExprPtr a = lower_expr(ctx, args[0], &res_t, stmts);
			ExprPtr b = lower_expr(ctx, args[1], &res_t, stmts);
			ExprPtr c = lower_expr(ctx, args[2], &res_t, stmts);
			return make_binary(BOP_ADD, make_binary(BOP_MUL, a, b, res_t, true, pos), c, res_t, true, pos);
		}
		case ::BuiltinProc_atomic_load:
		case ::BuiltinProc_atomic_load_explicit: {
			if (args.count >= 1) {
				(void)lower_expr(ctx, args[0], nullptr, stmts);
			}
			ExprPtr a = std::make_shared<Expr>();
			a->kind = EX_ANY;
			a->type = res_t;
			a->pos = pos;
			return a;
		}
		case ::BuiltinProc_atomic_store:
		case ::BuiltinProc_atomic_store_explicit: {
			if (args.count >= 2 && stmts != nullptr) {
				ExprPtr val = lower_expr(ctx, args[1], nullptr, stmts);
				::Ast *target_arg = ::unparen_expr(args[0]);
				bool had_addr = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr = true;
				}
				std::string rv; Type rt; std::vector<LValueStep> steps; ExprPtr lr;
				bool prev_sup = suppress_errors;
				suppress_errors = true;
				bool ok = target_arg != nullptr && decompose_lvalue(ctx, target_arg, &rv, &rt, &steps, &lr, stmts, !had_addr);
				suppress_errors = prev_sup;
				if (ok) {
					commit_lvalue_assign(ctx, rv, rt, steps, coerce_to_type(val, lr->type, pos), stmts, pos);
				}
			}
			return make_unit_lit(pos);
		}
		case ::BuiltinProc_atomic_add:
		case ::BuiltinProc_atomic_add_explicit:
		case ::BuiltinProc_atomic_sub:
		case ::BuiltinProc_atomic_sub_explicit:
		case ::BuiltinProc_atomic_and:
		case ::BuiltinProc_atomic_and_explicit:
		case ::BuiltinProc_atomic_nand:
		case ::BuiltinProc_atomic_nand_explicit:
		case ::BuiltinProc_atomic_or:
		case ::BuiltinProc_atomic_or_explicit:
		case ::BuiltinProc_atomic_xor:
		case ::BuiltinProc_atomic_xor_explicit:
		case ::BuiltinProc_atomic_exchange:
		case ::BuiltinProc_atomic_exchange_explicit:
		case ::BuiltinProc_atomic_compare_exchange_strong:
		case ::BuiltinProc_atomic_compare_exchange_strong_explicit:
		case ::BuiltinProc_atomic_compare_exchange_weak:
		case ::BuiltinProc_atomic_compare_exchange_weak_explicit: {
			if (args.count >= 1 && stmts != nullptr) {
				::Ast *target_arg = ::unparen_expr(args[0]);
				bool had_addr = false;
				if (target_arg != nullptr && target_arg->kind == ::Ast_UnaryExpr && target_arg->UnaryExpr.op.kind == ::Token_And) {
					target_arg = ::unparen_expr(target_arg->UnaryExpr.expr);
					had_addr = true;
				}
				std::string rv; Type rt; std::vector<LValueStep> steps; ExprPtr lr;
				bool prev_sup = suppress_errors;
				suppress_errors = true;
				bool ok = target_arg != nullptr && decompose_lvalue(ctx, target_arg, &rv, &rt, &steps, &lr, stmts, !had_addr);
				suppress_errors = prev_sup;
				if (ok) {
					std::string hv = fresh_tmp("atomic");
					ctx->local_vars[hv] = lr->type;
					stmts->push_back(make_havoc_stmt(hv, lr->type, pos));
					commit_lvalue_assign(ctx, rv, rt, steps, make_var(hv, lr->type, pos), stmts, pos);
				}
			}
			ExprPtr a = std::make_shared<Expr>();
			a->kind = EX_ANY;
			a->type = res_t;
			a->pos = pos;
			return a;
		}
		case ::BuiltinProc_atomic_thread_fence:
		case ::BuiltinProc_atomic_signal_fence:
			return make_unit_lit(pos);
		case ::BuiltinProc_count_leading_zeros: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_CLZ, a, res_t, pos);
		}
		case ::BuiltinProc_count_trailing_zeros: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_CTZ, a, res_t, pos);
		}
		case ::BuiltinProc_count_ones: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_POPCOUNT, a, res_t, pos);
		}
		case ::BuiltinProc_count_zeros: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_POPCOUNT, make_unary(UOP_BV_NOT, a, a->type, pos), res_t, pos);
		}
		case ::BuiltinProc_count_leading_ones: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_CLZ, make_unary(UOP_BV_NOT, a, a->type, pos), res_t, pos);
		}
		case ::BuiltinProc_count_trailing_ones: {
			if (args.count < 1) break;
			ExprPtr a = lower_expr(ctx, args[0], nullptr, stmts);
			return make_unary(UOP_CTZ, make_unary(UOP_BV_NOT, a, a->type, pos), res_t, pos);
		}
		case ::BuiltinProc_expect:
		case ::BuiltinProc_likely:
		case ::BuiltinProc_unlikely: {
			if (args.count < 1) break;
			return lower_expr(ctx, args[0], expected_t, stmts);
		}
		case ::BuiltinProc_unreachable:
		case ::BuiltinProc_trap:
		case ::BuiltinProc_debug_trap: {
			if (!ctx->in_contract && stmts != nullptr) {
				stmts->push_back(make_assert_stmt(
					OB_ASSERT,
					ctx->fn ? ctx->fn->name : "",
					"unreachable code reached",
					make_bool(false, pos),
					pos
				));
				stmts->push_back(make_assume_stmt(make_bool(false, pos), pos));
			}
			return make_unit_lit(pos);
		}
		default:
			break;
		}

		report_error(pos, "unsupported builtin procedure in verification lowering: " + odin_str(be->token.string));
		return make_unit_lit(pos);
	}

	bool is_pure_or_spec_callee(::Entity *callee) {
		if (callee == nullptr || callee->kind != ::Entity_Procedure) return false;
		::VerifyClauseList *cl = ::verify_get_entity_clauses(callee);
		if (cl != nullptr && cl->is_pure) return true;
		if (callee->decl_info != nullptr && callee->decl_info->proc_lit != nullptr) {
			::VerifyClauseList *acl = ::verify_get_ast_clauses(callee->decl_info->proc_lit);
			if (acl != nullptr && acl->is_pure) return true;
		}
		return false;
	}

	PtrArgTarget extract_ptr_arg_target(
		FuncCtx *ctx,
		::Ast *arg,
		ExprPtr ae,
		std::vector<StmtPtr> *stmts,
		const SourcePos &pos,
		bool snapshot_indices
	) {
		PtrArgTarget tgt;
		::Ast *u = ::unparen_expr(arg);
		if (u != nullptr && u->kind == ::Ast_UnaryExpr && u->UnaryExpr.op.kind == ::Token_And) {
			u = ::unparen_expr(u->UnaryExpr.expr);
		}
		ExprPtr cur_ae = ae;
		std::vector<PtrPathStep> rev_steps;
		bool collapsed_partial = false;

		for (int guard = 0; guard < 32 && u != nullptr; guard++) {
			u = ::unparen_expr(u);
			if (u == nullptr) break;
			if (u->kind == ::Ast_DerefExpr) {
				u = u->DerefExpr.expr;
				continue;
			}
			if (u->kind == ::Ast_SliceExpr) {
				if (u->SliceExpr.low != nullptr || u->SliceExpr.high != nullptr) {
					rev_steps.clear();
					collapsed_partial = true;
				}
				u = u->SliceExpr.expr;
				cur_ae = nullptr;
				continue;
			}
			if (u->kind == ::Ast_SelectorExpr &&
			    u->SelectorExpr.selector != nullptr && u->SelectorExpr.selector->kind == ::Ast_Ident) {
				if (!collapsed_partial) {
					PtrPathStep st;
					st.kind = PtrPathStep::STEP_FIELD;
					st.field_name = odin_str(u->SelectorExpr.selector->Ident.token.string);
					rev_steps.push_back(std::move(st));
				}
				u = u->SelectorExpr.expr;
				if (cur_ae && cur_ae->kind == EX_STRUCT_GET && !cur_ae->args.empty()) {
					cur_ae = cur_ae->args[0];
				} else {
					cur_ae = nullptr;
				}
				continue;
			}
			if (u->kind == ::Ast_IndexExpr) {
				::Type *base_ot = ::type_of_expr(u->IndexExpr.expr);
				::Type *base_bt = base_ot != nullptr ? ::base_type(base_ot) : nullptr;
				if (base_bt != nullptr && base_bt->kind == ::Type_Pointer) {
					base_bt = ::base_type(base_bt->Pointer.elem);
				}
				bool is_map_idx = (base_bt != nullptr && base_bt->kind == ::Type_Map) ||
				                  (cur_ae && cur_ae->kind == EX_MAP_GET);
				if (!collapsed_partial) {
					PtrPathStep st;
					if (is_map_idx) {
						st.kind = PtrPathStep::STEP_MAP_KEY;
						ExprPtr key_e;
						if (cur_ae && cur_ae->kind == EX_MAP_GET && cur_ae->args.size() >= 2) {
							key_e = cur_ae->args[1];
						} else {
							Type khint = (base_bt != nullptr && base_bt->kind == ::Type_Map)
								? lower_type(base_bt->Map.key, pos)
								: Type::make_unit();
							key_e = lower_expr(ctx, u->IndexExpr.index, khint.kind != TY_UNIT ? &khint : nullptr, stmts);
							if (khint.kind != TY_UNIT) key_e = coerce_to_type(key_e, khint, pos);
						}
						if (snapshot_indices && key_e && stmts != nullptr) {
							std::string snap = fresh_tmp("pkey");
							Type key_t = unwrap_ref(key_e->type);
							ctx->local_vars[snap] = key_t;
							stmts->push_back(make_assign_stmt(snap, key_t, key_e, pos));
							key_e = make_var(snap, key_t, pos);
						}
						st.index_expr = key_e;
					} else {
						st.kind = PtrPathStep::STEP_INDEX;
						ExprPtr idx_e;
						if (cur_ae && cur_ae->kind == EX_SLICE_GET && cur_ae->args.size() >= 2) {
							idx_e = widen_index_to_bv64(cur_ae->args[1], pos);
						} else {
							idx_e = widen_index_to_bv64(lower_expr(ctx, u->IndexExpr.index, nullptr, stmts), pos);
						}
						if (snapshot_indices && idx_e && stmts != nullptr) {
							std::string snap = fresh_tmp("pidx");
							Type idx_t = Type::make_bv(64, true);
							ctx->local_vars[snap] = idx_t;
							stmts->push_back(make_assign_stmt(snap, idx_t, idx_e, pos));
							idx_e = make_var(snap, idx_t, pos);
						}
						st.index_expr = idx_e;
					}
					rev_steps.push_back(std::move(st));
				}
				u = u->IndexExpr.expr;
				if (cur_ae && (cur_ae->kind == EX_SLICE_GET || cur_ae->kind == EX_MAP_GET) && cur_ae->args.size() >= 2) {
					cur_ae = cur_ae->args[0];
				} else {
					cur_ae = nullptr;
				}
				continue;
			}
			break;
		}

		if (u != nullptr && u->kind == ::Ast_Ident) {
			std::string ident = odin_str(u->Ident.token.string);
			std::reverse(rev_steps.begin(), rev_steps.end());
			std::unordered_map<std::string, PtrArgTarget>::const_iterator ait = ctx->ptr_aliases.find(ident);
			if (ait != ctx->ptr_aliases.end() && !ait->second.root_var.empty()) {
				tgt.root_var = ait->second.root_var;
				tgt.steps = ait->second.steps;
				tgt.is_exact = ait->second.is_exact && !collapsed_partial;
				if (!collapsed_partial) {
					for (size_t k = 0; k < rev_steps.size(); k++) {
						tgt.steps.push_back(std::move(rev_steps[k]));
					}
				}
			} else {
				tgt.root_var = ident;
				tgt.is_exact = !collapsed_partial;
				if (!collapsed_partial) {
					tgt.steps = std::move(rev_steps);
				}
			}
		}
		return tgt;
	}

	void lower_proc_call_stmt(
		FuncCtx *ctx,
		::Ast *call_node,
		::Entity *callee,
		const std::vector<std::string> &ret_targets,
		std::vector<StmtPtr> *stmts
	) {
		SourcePos pos = make_ast_pos(call_node);
		register_external_callee(callee);
		std::string callee_name = get_or_assign_proc_name(callee);
		const Func *callee_fn = prog->find_func(callee_name);

		::Type *pt = callee->type != nullptr ? ::base_type(callee->type) : nullptr;
		std::vector<std::string> param_names;
		std::vector<Type> param_types;
		std::vector<bool> param_is_ptr;
		std::vector<bool> param_is_mut_slice;
		if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.params != nullptr) {
			for (isize i = 0; i < pt->Proc.params->Tuple.variables.count; i++) {
				::Entity *pv = pt->Proc.params->Tuple.variables[i];
				param_names.push_back(pv != nullptr ? odin_str(pv->token.string) : "");
				param_types.push_back(lower_type(pv->type, pos));
				::Type *pbt = ::base_type(pv->type);
				bool is_ptr = (pbt != nullptr && pbt->kind == ::Type_Pointer);
				param_is_ptr.push_back(is_ptr);
				bool is_ms = false;
				if (!is_ptr && pbt != nullptr && (pbt->kind == ::Type_Slice || pbt->kind == ::Type_DynamicArray) && callee_fn != nullptr && (size_t)i < callee_fn->params.size()) {
					const std::string &pn = callee_fn->params[(size_t)i].name;
					for (size_t m = 0; m < callee_fn->modifies.size(); m++) {
						if (callee_fn->modifies[m] == pn) { is_ms = true; break; }
					}
					for (size_t m = 0; !is_ms && m < callee_fn->grows.size(); m++) {
						if (callee_fn->grows[m] == pn) { is_ms = true; break; }
					}
				}
				param_is_mut_slice.push_back(is_ms);
			}
		}

		std::vector<ExprPtr> slot_args(param_types.size());
		std::vector<bool> slot_filled(param_types.size(), false);
		std::vector<ExprPtr> extra_args;
		bool is_variadic_pack = (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.variadic &&
		                         pt->Proc.variadic_index >= 0 && (size_t)pt->Proc.variadic_index < param_types.size() &&
		                         param_types[(size_t)pt->Proc.variadic_index].kind == TY_SLICE &&
		                         call_node->CallExpr.ellipsis.kind == ::Token_Invalid);
		size_t var_idx = is_variadic_pack ? (size_t)pt->Proc.variadic_index : 0;
		std::vector<ExprPtr> variadic_elems;
		std::vector<std::string> mod_vars;
		std::unordered_set<std::string> mod_seen;
		std::vector<PtrArgTarget> ptr_targets;
		size_t param_idx = 0;
		for (isize i = 0; i < call_node->CallExpr.args.count; i++) {
			::Ast *raw_arg = call_node->CallExpr.args[i];
			::Ast *arg = raw_arg;
			bool has_named = false;
			size_t cur_pi = param_idx;
			if (raw_arg->kind == ::Ast_FieldValue) {
				arg = raw_arg->FieldValue.value;
				::Ast *fld = raw_arg->FieldValue.field;
				if (fld != nullptr && fld->kind == ::Ast_Ident) {
					std::string fname = odin_str(fld->Ident.token.string);
					for (size_t pk = 0; pk < param_names.size(); pk++) {
						if (param_names[pk] == fname) {
							cur_pi = pk;
							has_named = true;
							break;
						}
					}
				}
			}
			if (arg != nullptr && arg->tav.mode == ::Addressing_Type) {
				continue;
			}
			if (!has_named && is_variadic_pack && param_idx >= var_idx) {
				const Type *ehint = param_types[var_idx].elem ? param_types[var_idx].elem.get() : nullptr;
				ExprPtr ev = lower_expr(ctx, arg, ehint, stmts);
				if (ehint != nullptr) ev = coerce_to_type(ev, *ehint, pos);
				variadic_elems.push_back(ev);
				continue;
			}
			if (!has_named) {
				cur_pi = param_idx++;
			}
			const Type *pt_hint = cur_pi < param_types.size() ? &param_types[cur_pi] : nullptr;
			ExprPtr ae = lower_expr(ctx, arg, pt_hint, stmts);
			if (pt_hint != nullptr) {
				ae = coerce_to_type(ae, *pt_hint, pos);
				emit_union_variant_checks(ctx, ae, stmts, pos);
				if (pt_hint->kind == TY_REF && is_nil_ast_node(arg) && !ctx->in_contract && stmts != nullptr) {
					std::string ntmp = fresh_tmp("nilptr");
					ctx->local_vars[ntmp] = *pt_hint;
					ctx->local_vars[ntmp + "$is_nil"] = Type::make_bool();
					stmts->push_back(make_assign_stmt(ntmp, *pt_hint, ae, pos));
					stmts->push_back(make_assign_stmt(ntmp + "$is_nil", Type::make_bool(), make_bool(true, pos), pos));
					ae = make_var(ntmp, *pt_hint, pos);
				}
			}
			if (cur_pi < slot_args.size()) {
				slot_args[cur_pi] = ae;
				slot_filled[cur_pi] = true;
			} else {
				extra_args.push_back(ae);
			}

			bool callee_is_pure = (callee_fn != nullptr && callee_fn->is_pure);
			bool track_alias = !callee_is_pure && (
			                   (cur_pi < param_is_ptr.size() && param_is_ptr[cur_pi]) ||
			                   (cur_pi < param_is_mut_slice.size() && param_is_mut_slice[cur_pi]));
			if (track_alias) {
				PtrArgTarget tgt = extract_ptr_arg_target(ctx, arg, ae, stmts, pos, false);

				if (!tgt.is_exact && tgt.root_var == "<ambiguous>") {
					report_error(pos, "cannot pass conservatively merged pointer alias to mutating call '" + callee_name + "'");
				} else if (!tgt.root_var.empty()) {
					if (mod_seen.insert(tgt.root_var).second) {
						mod_vars.push_back(tgt.root_var);
					}
					if (!ctx->in_contract && stmts != nullptr) {
						for (size_t pi = 0; pi < ptr_targets.size(); pi++) {
							const PtrArgTarget &prev = ptr_targets[pi];
							if (prev.root_var != tgt.root_var) continue;

							bool provably_disjoint = false;
							std::vector<ExprPtr> index_neqs;
							size_t common = prev.steps.size() < tgt.steps.size() ? prev.steps.size() : tgt.steps.size();
							for (size_t k = 0; k < common; k++) {
								const PtrPathStep &ps = prev.steps[k];
								const PtrPathStep &cs = tgt.steps[k];
								if (ps.kind == PtrPathStep::STEP_FIELD && cs.kind == PtrPathStep::STEP_FIELD) {
									if (ps.field_name != cs.field_name) {
										provably_disjoint = true;
										break;
									}
								} else if ((ps.kind == PtrPathStep::STEP_INDEX && cs.kind == PtrPathStep::STEP_INDEX) ||
								           (ps.kind == PtrPathStep::STEP_MAP_KEY && cs.kind == PtrPathStep::STEP_MAP_KEY)) {
									if (ps.index_expr && cs.index_expr) {
										index_neqs.push_back(make_binary(BOP_NE, ps.index_expr, cs.index_expr, Type::make_bool(), false, pos));
									}
								} else {
									break;
								}
							}
							if (provably_disjoint) {
								continue;
							}
							ExprPtr formula;
							if (index_neqs.empty()) {
								formula = make_bool(false, pos);
							} else {
								formula = index_neqs[0];
								for (size_t k = 1; k < index_neqs.size(); k++) {
									formula = make_binary(BOP_OR, formula, index_neqs[k], Type::make_bool(), false, pos);
								}
							}
							std::string msg = index_neqs.empty()
								? ("mutable pointer arguments must not alias '" + tgt.root_var + "' in call to " + callee_name)
								: ("mutable pointer arguments must not alias element of '" + tgt.root_var + "' in call to " + callee_name);
							stmts->push_back(make_assert_stmt(
								OB_ALIASING,
								ctx->fn ? ctx->fn->name : "",
								msg,
								formula,
								pos
							));
						}
					}
					ptr_targets.push_back(std::move(tgt));
				}
			}
		}

		if (is_variadic_pack && !slot_filled[var_idx]) {
			ExprPtr mk = std::make_shared<Expr>();
			mk->kind = EX_SLICE_MK;
			mk->type = param_types[var_idx];
			mk->pos = pos;
			mk->args = std::move(variadic_elems);
			slot_args[var_idx] = mk;
			slot_filled[var_idx] = true;
		}

		std::vector<ExprPtr> lowered_args;
		lowered_args.reserve(slot_args.size() + extra_args.size());
		for (size_t k = 0; k < slot_args.size(); k++) {
			if (slot_filled[k]) {
				lowered_args.push_back(slot_args[k]);
				continue;
			}
			const Type &pt_k = param_types[k];
			ExprPtr def_arg;
			if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.params != nullptr &&
			    (isize)k < pt->Proc.params->Tuple.variables.count) {
				::Entity *pv = pt->Proc.params->Tuple.variables[(isize)k];
				if (pv != nullptr && pv->kind == ::Entity_Variable && ::has_parameter_value(pv->Variable.param_value)) {
					const ::ParameterValue &dpv = pv->Variable.param_value;
					if (dpv.kind == ::ParameterValue_Constant) {
						def_arg = lower_const_exact(dpv.value, pv->type, &pt_k, pos, ctx, stmts);
					} else if (dpv.kind == ::ParameterValue_Nil || dpv.kind == ::ParameterValue_Location) {
						def_arg = make_default_expr(prog, pt_k, pos);
					} else if (dpv.kind == ::ParameterValue_Expression && dpv.ast_value != nullptr && dpv.ast_value->kind != ::Ast_BasicDirective) {
						def_arg = lower_expr(ctx, dpv.ast_value, &pt_k, stmts);
					} else if (dpv.original_ast_expr != nullptr && dpv.original_ast_expr->kind != ::Ast_BasicDirective) {
						def_arg = lower_expr(ctx, dpv.original_ast_expr, &pt_k, stmts);
					}
				}
			}
			if (!def_arg) {
				def_arg = make_default_expr(prog, pt_k, pos);
			} else {
				def_arg = coerce_to_type(def_arg, pt_k, pos);
			}
			lowered_args.push_back(def_arg);
		}
		for (size_t k = 0; k < extra_args.size(); k++) {
			lowered_args.push_back(extra_args[k]);
		}

		StmtPtr cs = std::make_shared<Stmt>();
		cs->kind = ST_CALL;
		cs->pos = pos;
		cs->callee = callee_name;
		cs->call_args = std::move(lowered_args);
		cs->call_rets = ret_targets;
		cs->modified_vars = std::move(mod_vars);
		cs->is_trusted_call = (callee_fn == nullptr || callee_fn->is_trusted || !callee_fn->has_body);
		stmts->push_back(cs);
	}

	ExprPtr lower_call_expr(FuncCtx *ctx, ::Ast *node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		::Ast *proc_ast = ::unparen_expr(node->CallExpr.proc);

		if (proc_ast->tav.mode == ::Addressing_Type) {
			::Type *dst_ot = ::type_of_expr(node);
			if (dst_ot == nullptr || dst_ot->kind == ::Type_Invalid) dst_ot = proc_ast->tav.type;
			Type dst = lower_type(dst_ot, pos);
			if (dst.kind == TY_UNIT) dst = lower_type(proc_ast->tav.type, pos);
			if (node->CallExpr.args.count != 1) {
				report_error(pos, "type conversion expects 1 argument");
				return make_unit_lit(pos);
			}
			ExprPtr arg = lower_expr(ctx, node->CallExpr.args[0], &dst, stmts);
			Type src_t = arg ? arg->type : Type::make_unit();
			ExprPtr ptr_res = try_lower_ptr_reinterpret_cast(ctx, node->CallExpr.args[0], arg, dst_ot, dst, stmts, pos);
			if (ptr_res) return ptr_res;
			ExprPtr cast_e = coerce_to_type(arg, dst, pos);
			emit_enum_valid_check(ctx, cast_e, src_t, dst, stmts, pos);
			emit_union_variant_checks(ctx, cast_e, stmts, pos);
			if (!ctx->in_contract && stmts != nullptr) {
				std::vector<ExprPtr> refs;
				extract_type_and_ast_refinements(proc_ast->tav.type, proc_ast, "__cast", dst, &refs, ctx);
				for (size_t i = 0; i < refs.size(); i++) {
					emit_refinement_check(ctx, refs[i], "__cast", cast_e, "type refinement on conversion", stmts, pos);
				}
			}
			return cast_e;
		}

		if (proc_ast->tav.mode == ::Addressing_Builtin) {
			::Entity *be = ::entity_of_node(proc_ast);
			if (be != nullptr && be->kind == ::Entity_Builtin) {
				return lower_builtin_call(ctx, node, be, expected_t, stmts);
			}
		}

		ExprPtr stdlib_res;
		if (try_lower_stdlib_call(ctx, node, std::vector<std::string>(), &stdlib_res, stmts)) {
			return stdlib_res ? stdlib_res : make_unit_lit(pos);
		}

		::Entity *callee = ::entity_of_node(proc_ast);
		if (callee == nullptr || callee->kind != ::Entity_Procedure) {
			::Type *pt = ::type_of_expr(proc_ast);
			::Type *pbt = pt != nullptr ? ::base_type(pt) : nullptr;
			if (pbt != nullptr && pbt->kind == ::Type_Proc) {
				for (isize i = 0; i < node->CallExpr.args.count; i++) {
					::Ast *arg = node->CallExpr.args[i];
					if (arg->kind == ::Ast_FieldValue) arg = arg->FieldValue.value;
					if (arg != nullptr && arg->tav.mode == ::Addressing_Type) continue;
					ExprPtr ae = lower_expr(ctx, arg, nullptr, stmts);
					::Type *aot = ::type_of_expr(arg);
					::Type *abt = aot != nullptr ? ::base_type(aot) : nullptr;
					if (abt != nullptr && abt->kind == ::Type_Pointer && stmts != nullptr) {
						PtrArgTarget tgt = extract_ptr_arg_target(ctx, arg, ae, stmts, pos, false);
						if (!tgt.root_var.empty() && tgt.root_var != "<ambiguous>" && ctx->local_vars.count(tgt.root_var) > 0) {
							stmts->push_back(make_havoc_stmt(tgt.root_var, unwrap_ref(ctx->local_vars[tgt.root_var]), pos));
						}
					}
				}
				::Type *res_ot = ::type_of_expr(node);
				Type res_t = (res_ot != nullptr && res_ot->kind != ::Type_Invalid && res_ot->kind != ::Type_Tuple)
					? lower_type(res_ot, pos)
					: (expected_t ? *expected_t : Type::make_unit());
				if (res_t.kind == TY_UNIT) return make_unit_lit(pos);
				std::string rv = fresh_tmp("icall");
				ctx->local_vars[rv] = res_t;
				if (stmts != nullptr) stmts->push_back(make_havoc_stmt(rv, res_t, pos));
				return make_var(rv, res_t, pos);
			}
			report_error(pos, "unsupported call target in verification lowering");
			return make_unit_lit(pos);
		}

		register_external_callee(callee);
		std::string callee_name = get_or_assign_proc_name(callee);
		::Type *res_ot = ::type_of_expr(node);
		Type res_t = (res_ot != nullptr && res_ot->kind != ::Type_Invalid && res_ot->kind != ::Type_Tuple)
			? lower_type(res_ot, pos)
			: (expected_t ? *expected_t : Type::make_unit());

		bool is_spec_callee = (::verify_is_ghost_entity(callee) && is_pure_or_spec_callee(callee));
		if (is_spec_callee || (ctx->in_contract && is_pure_or_spec_callee(callee))) {
			::Type *pt = callee->type != nullptr ? ::base_type(callee->type) : nullptr;
			size_t nparams = (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.params != nullptr)
				? (size_t)pt->Proc.params->Tuple.variables.count : 0;
			std::vector<ExprPtr> slot_args(nparams);
			std::vector<bool> slot_filled(nparams, false);
			std::vector<ExprPtr> extra_args;
			bool is_variadic_pack = false;
			size_t var_idx = 0;
			Type var_slice_t = Type::make_unit();
			if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.variadic &&
			    pt->Proc.variadic_index >= 0 && (size_t)pt->Proc.variadic_index < nparams &&
			    node->CallExpr.ellipsis.kind == ::Token_Invalid) {
				var_idx = (size_t)pt->Proc.variadic_index;
				var_slice_t = lower_type(pt->Proc.params->Tuple.variables[(isize)var_idx]->type, pos);
				if (var_slice_t.kind == TY_SLICE) is_variadic_pack = true;
			}
			std::vector<ExprPtr> variadic_elems;
			size_t p_idx = 0;
			for (isize i = 0; i < node->CallExpr.args.count; i++) {
				::Ast *raw_arg = node->CallExpr.args[i];
				::Ast *arg = raw_arg;
				bool has_named = false;
				size_t cur_pi = p_idx;
				if (raw_arg->kind == ::Ast_FieldValue) {
					arg = raw_arg->FieldValue.value;
					::Ast *fld = raw_arg->FieldValue.field;
					if (fld != nullptr && fld->kind == ::Ast_Ident && nparams > 0) {
						std::string fname = odin_str(fld->Ident.token.string);
						for (size_t pk = 0; pk < nparams; pk++) {
							::Entity *pv = pt->Proc.params->Tuple.variables[(isize)pk];
							if (pv != nullptr && odin_str(pv->token.string) == fname) {
								cur_pi = pk;
								has_named = true;
								break;
							}
						}
					}
				}
				if (arg != nullptr && arg->tav.mode == ::Addressing_Type) continue;
				if (!has_named && is_variadic_pack && p_idx >= var_idx) {
					const Type *ehint = var_slice_t.elem ? var_slice_t.elem.get() : nullptr;
					ExprPtr ev = lower_expr(ctx, arg, ehint, stmts);
					if (ehint != nullptr) ev = coerce_to_type(ev, *ehint, pos);
					variadic_elems.push_back(ev);
					continue;
				}
				if (!has_named) cur_pi = p_idx++;
				Type ph = Type::make_unit();
				if (cur_pi < nparams) {
					ph = lower_type(pt->Proc.params->Tuple.variables[(isize)cur_pi]->type, pos);
				}
				ExprPtr ae = lower_expr(ctx, arg, ph.kind != TY_UNIT ? &ph : nullptr, stmts);
				if (ph.kind != TY_UNIT) ae = coerce_to_type(ae, ph, pos);
				if (cur_pi < nparams) {
					slot_args[cur_pi] = ae;
					slot_filled[cur_pi] = true;
				} else {
					extra_args.push_back(ae);
				}
			}
			if (is_variadic_pack && !slot_filled[var_idx]) {
				ExprPtr mk = std::make_shared<Expr>();
				mk->kind = EX_SLICE_MK;
				mk->type = var_slice_t;
				mk->pos = pos;
				mk->args = std::move(variadic_elems);
				slot_args[var_idx] = mk;
				slot_filled[var_idx] = true;
			}
			std::vector<ExprPtr> lowered_args;
			for (size_t k = 0; k < nparams; k++) {
				if (slot_filled[k]) {
					lowered_args.push_back(slot_args[k]);
					continue;
				}
				::Entity *pv = pt->Proc.params->Tuple.variables[(isize)k];
				Type pt_k = lower_type(pv->type, pos);
				ExprPtr def_arg;
				if (pv != nullptr && pv->kind == ::Entity_Variable && ::has_parameter_value(pv->Variable.param_value)) {
					const ::ParameterValue &dpv = pv->Variable.param_value;
					if (dpv.kind == ::ParameterValue_Constant) {
						def_arg = lower_const_exact(dpv.value, pv->type, &pt_k, pos, ctx, stmts);
					} else if (dpv.kind == ::ParameterValue_Nil || dpv.kind == ::ParameterValue_Location) {
						def_arg = make_default_expr(prog, pt_k, pos);
					} else if (dpv.kind == ::ParameterValue_Expression && dpv.ast_value != nullptr && dpv.ast_value->kind != ::Ast_BasicDirective) {
						def_arg = lower_expr(ctx, dpv.ast_value, &pt_k, stmts);
					} else if (dpv.original_ast_expr != nullptr && dpv.original_ast_expr->kind != ::Ast_BasicDirective) {
						def_arg = lower_expr(ctx, dpv.original_ast_expr, &pt_k, stmts);
					}
				}
				if (!def_arg) def_arg = make_default_expr(prog, pt_k, pos);
				else def_arg = coerce_to_type(def_arg, pt_k, pos);
				lowered_args.push_back(def_arg);
			}
			for (size_t k = 0; k < extra_args.size(); k++) lowered_args.push_back(extra_args[k]);
			return make_spec_call(callee_name, lowered_args, res_t, pos);
		}

		if (ctx->in_contract || stmts == nullptr) {
			std::vector<ExprPtr> lowered_args;
			for (isize i = 0; i < node->CallExpr.args.count; i++) {
				::Ast *arg = node->CallExpr.args[i];
				if (arg->kind == ::Ast_FieldValue) arg = arg->FieldValue.value;
				if (arg != nullptr && arg->tav.mode == ::Addressing_Type) continue;
				lowered_args.push_back(lower_expr(ctx, arg, nullptr, stmts));
			}
			return make_spec_call(callee_name, lowered_args, res_t, pos);
		}

		std::vector<std::string> rets;
		std::string ret_var;
		if (res_t.kind != TY_UNIT) {
			ret_var = fresh_tmp("call");
			ctx->local_vars[ret_var] = res_t;
			rets.push_back(ret_var);
		}
		lower_proc_call_stmt(ctx, node, callee, rets, stmts);
		return ret_var.empty() ? make_unit_lit(pos) : make_var(ret_var, res_t, pos);
	}

	ExprPtr lower_compound_lit(FuncCtx *ctx, ::Ast *node, ::Type *odin_t, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		Type t = (odin_t != nullptr && odin_t->kind != ::Type_Invalid)
			? lower_type(odin_t, pos)
			: (expected_t ? *expected_t : Type::make_unit());
		const Type &ut = unwrap_ref(t);

		if (ut.kind == TY_STRUCT) {
			const StructDef *sdef = prog->find_struct(ut.name);
			std::unordered_map<std::string, ExprPtr> named_vals;
			std::vector<ExprPtr> pos_vals;
			bool has_named = false;

			for (isize i = 0; i < node->CompoundLit.elems.count; i++) {
				::Ast *elem = node->CompoundLit.elems[i];
				if (elem->kind == ::Ast_FieldValue) {
					has_named = true;
					std::string fname;
					if (elem->FieldValue.field != nullptr && elem->FieldValue.field->kind == ::Ast_Ident) {
						fname = odin_str(elem->FieldValue.field->Ident.token.string);
					}
					const Type *fhint = nullptr;
					if (sdef) {
						for (size_t f = 0; f < sdef->fields.size(); f++) {
							if (sdef->fields[f].name == fname) {
								fhint = &sdef->fields[f].type;
								break;
							}
						}
					}
					ExprPtr fv = lower_expr(ctx, elem->FieldValue.value, fhint, stmts);
					if (fhint != nullptr) fv = coerce_to_type(fv, *fhint, pos);
					named_vals[fname] = fv;
				} else {
					const Type *fhint = (sdef && (size_t)i < sdef->fields.size()) ? &sdef->fields[(size_t)i].type : nullptr;
					ExprPtr fv = lower_expr(ctx, elem, fhint, stmts);
					if (fhint != nullptr) fv = coerce_to_type(fv, *fhint, pos);
					pos_vals.push_back(fv);
				}
			}

			std::vector<std::string> fnames;
			std::vector<ExprPtr> fvals;
			if (sdef) {
				for (size_t f = 0; f < sdef->fields.size(); f++) {
					const FieldDef &fd = sdef->fields[f];
					fnames.push_back(fd.name);
					ExprPtr val;
					if (has_named) {
						std::unordered_map<std::string, ExprPtr>::const_iterator it = named_vals.find(fd.name);
						if (it != named_vals.end()) {
							val = it->second;
						}
					} else if (f < pos_vals.size()) {
						val = pos_vals[f];
					}
					if (!val) {
						val = make_default_expr(prog, fd.type, pos);
					}
					emit_union_variant_checks(ctx, val, stmts, pos);
					if (fd.refinement && !ctx->in_contract && stmts != nullptr) {
						ExprPtr inst = subst_var(fd.refinement, "it", val);
						if (!fd.name.empty()) {
							inst = subst_var(inst, fd.name, val);
						}
						for (size_t j = 0; j < f && j < fvals.size(); j++) {
							if (!sdef->fields[j].name.empty()) {
								inst = subst_var(inst, sdef->fields[j].name, fvals[j]);
							}
						}
						stmts->push_back(make_assert_stmt(
							OB_TYPE_REFINE,
							ctx->fn ? ctx->fn->name : "",
							"field refinement for " + sdef->name + "." + fd.name,
							inst,
							pos
						));
					}
					fvals.push_back(val);
				}
			}
			ExprPtr mk = make_struct_mk(ut, fnames, fvals, pos);
			if (!ctx->in_contract && stmts != nullptr && sdef && !sdef->invariants.empty()) {
				std::string tmp = fresh_tmp("st");
				ctx->local_vars[tmp] = ut;
				stmts->push_back(make_assign_stmt(tmp, ut, mk, pos));
				ExprPtr tvar = make_var(tmp, ut, pos);
				for (size_t i = 0; i < sdef->invariants.size(); i++) {
					ExprPtr inst = subst_var(sdef->invariants[i], sdef->binder, tvar);
					stmts->push_back(make_assert_stmt(
						OB_STRUCT_INV,
						ctx->fn ? ctx->fn->name : "",
						"struct invariant for " + sdef->name,
						inst,
						pos
					));
				}
				return tvar;
			}
			return mk;
		}

		if (ut.kind == TY_SLICE || ut.kind == TY_DYN_ARRAY || ut.kind == TY_FIXED_ARRAY) {
			ExprPtr mk = std::make_shared<Expr>();
			mk->kind = EX_SLICE_MK;
			mk->type = ut;
			mk->pos = pos;
			const Type *ehint = ut.elem ? ut.elem.get() : nullptr;
			ExprPtr lit_elem_ref;
			if (!ctx->in_contract && stmts != nullptr && node->CompoundLit.type != nullptr) {
				extract_container_elem_refinements(::type_of_expr(node), node->CompoundLit.type, ut, &lit_elem_ref, nullptr, ctx);
			}
			bool has_keyed = false;
			for (isize i = 0; i < node->CompoundLit.elems.count; i++) {
				if (node->CompoundLit.elems[i] != nullptr && node->CompoundLit.elems[i]->kind == ::Ast_FieldValue) {
					has_keyed = true;
					break;
				}
			}
			if (has_keyed) {
				std::unordered_map<uint64_t, ExprPtr> keyed_vals;
				uint64_t max_idx = 0;
				uint64_t cur_idx = 0;
				bool all_const = true;
				for (isize i = 0; i < node->CompoundLit.elems.count; i++) {
					::Ast *elem = node->CompoundLit.elems[i];
					uint64_t idx = cur_idx;
					::Ast *val_ast = elem;
					if (elem != nullptr && elem->kind == ::Ast_FieldValue) {
						val_ast = elem->FieldValue.value;
						::TypeAndValue ktav = ::type_and_value_of_expr(elem->FieldValue.field);
						if (ktav.value.kind == ::ExactValue_Integer) {
							U128 kv = bigint_to_u128(&ktav.value.value_integer, 64);
							idx = kv.lo;
						} else {
							all_const = false;
						}
					}
					ExprPtr ev = lower_expr(ctx, val_ast, ehint, stmts);
					if (ehint != nullptr) ev = coerce_to_type(ev, *ehint, pos);
					if (all_const) {
						keyed_vals[idx] = ev;
						if (idx + 1 > max_idx) max_idx = idx + 1;
						cur_idx = idx + 1;
					}
				}
				uint64_t total_len = (ut.kind == TY_FIXED_ARRAY && ut.array_len > 0) ? ut.array_len : max_idx;
				if (all_const && total_len <= 1024 && ehint != nullptr) {
					ExprPtr def_v = make_default_expr(prog, *ehint, pos);
					for (uint64_t idx = 0; idx < total_len; idx++) {
						std::unordered_map<uint64_t, ExprPtr>::const_iterator it = keyed_vals.find(idx);
						mk->args.push_back(it != keyed_vals.end() ? it->second : def_v);
					}
					return mk;
				}
				if (ut.kind == TY_FIXED_ARRAY || ut.kind == TY_SLICE) {
					mk->bool_val = true;
					mk->args.push_back(make_bv(0, total_len, 64, true, pos));
					return mk;
				}
			}
			for (isize i = 0; i < node->CompoundLit.elems.count; i++) {
				::Ast *elem = node->CompoundLit.elems[i];
				if (elem->kind == ::Ast_FieldValue) {
					elem = elem->FieldValue.value;
				}
				ExprPtr ev = lower_expr(ctx, elem, ehint, stmts);
				if (ehint != nullptr) {
					ev = coerce_to_type(ev, *ehint, pos);
					emit_union_variant_checks(ctx, ev, stmts, pos);
				}
				if (lit_elem_ref) {
					emit_refinement_check(ctx, lit_elem_ref, "it", ev, "element refinement in literal", stmts, pos);
				}
				mk->args.push_back(ev);
			}
			return mk;
		}

		if (ut.kind == TY_BIT_SET) {
			uint32_t w = ut.bv_width > 0 ? ut.bv_width : 64;
			ExprPtr acc = make_bv(0, 0, w, false, pos);
			acc->type = ut;
			for (isize i = 0; i < node->CompoundLit.elems.count; i++) {
				ExprPtr ev = lower_expr(ctx, node->CompoundLit.elems[i], nullptr, stmts);
				ExprPtr ev_bv = coerce_to_type(ev, Type::make_bv(w, true), pos);
				ExprPtr bit_idx = make_binary(BOP_SUB, ev_bv, make_bv(0, (uint64_t)ut.bit_set_lo, w, true, pos), Type::make_bv(w, false), true, pos);
				ExprPtr mask = make_binary(BOP_SHL, make_bv(0, 1, w, false, pos), bit_idx, Type::make_bv(w, false), true, pos);
				acc = make_binary(BOP_BIT_OR, acc, mask, ut, true, pos);
			}
			return acc;
		}

		return make_default_expr(prog, ut, pos);
	}

	ExprPtr lower_index_expr(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		ExprPtr base = lower_expr(ctx, node->IndexExpr.expr, nullptr, stmts);
		const Type &st = unwrap_ref(base->type);
		if (st.kind == TY_MAP) {
			ExprPtr key = lower_expr(ctx, node->IndexExpr.index, st.key ? st.key.get() : nullptr, stmts);
			if (st.key) key = coerce_to_type(key, *st.key, pos);
			Type val_t = st.elem ? *st.elem : lower_type(::type_of_expr(node), pos);
			return make_map_get(base, key, val_t, pos);
		}
		ExprPtr idx = lower_expr(ctx, node->IndexExpr.index, nullptr, stmts);
		emit_slice_bounds_check(ctx, base, idx, stmts, pos);
		Type elem_t = st.elem ? *st.elem : lower_type(::type_of_expr(node), pos);
		return make_slice_get(base, idx, elem_t, pos);
	}

	ExprPtr lower_slice_expr(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		ExprPtr base = lower_expr(ctx, node->SliceExpr.expr, nullptr, stmts);
		const Type &st = unwrap_ref(base->type);
		ExprPtr len_e = (st.kind == TY_FIXED_ARRAY)
			? make_bv(0, st.array_len, 64, true, pos)
			: make_slice_len(base, pos);
		ExprPtr zero = make_bv(0, 0, 64, true, pos);
		ExprPtr lo = node->SliceExpr.low != nullptr
			? widen_index_to_bv64(lower_expr(ctx, node->SliceExpr.low, nullptr, stmts), pos)
			: zero;
		ExprPtr hi = node->SliceExpr.high != nullptr
			? widen_index_to_bv64(lower_expr(ctx, node->SliceExpr.high, nullptr, stmts), pos)
			: len_e;

		if (!ctx->in_contract && stmts != nullptr && (node->SliceExpr.low != nullptr || node->SliceExpr.high != nullptr)) {
			ExprPtr c1 = make_binary(BOP_SGE, lo, zero, Type::make_bool(), false, pos);
			ExprPtr c2 = make_binary(BOP_SLE, lo, hi, Type::make_bool(), false, pos);
			ExprPtr c3 = make_binary(BOP_SLE, hi, len_e, Type::make_bool(), false, pos);
			ExprPtr bounds = conjoin(conjoin(c1, c2, pos), c3, pos);
			stmts->push_back(make_assert_stmt(
				OB_SLICE_BOUNDS,
				ctx->fn ? ctx->fn->name : "",
				"slice range in bounds",
				bounds,
				pos
			));
		}

		Type dst_t = st.elem ? Type::make_slice(*st.elem) : lower_type(::type_of_expr(node), pos);
		return make_slice_sub(base, lo, hi, dst_t, pos);
	}

	ExprPtr lower_type_assertion(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(node);
		ExprPtr base = lower_expr(ctx, node->TypeAssertion.expr, nullptr, stmts);
		const Type &bt = unwrap_ref(base->type);
		::Type *ot = ::type_of_expr(node);
		if (ot != nullptr && ot->kind == ::Type_Tuple && ot->Tuple.variables.count >= 1) {
			ot = ot->Tuple.variables[0]->type;
		}
		Type dst = lower_type(ot, pos);
		if (bt.kind == TY_UNION) {
			const UnionDef *udef = prog->find_union(bt.name);
			int tag = -1;
			if (udef) {
				for (size_t i = 0; i < udef->variants.size(); i++) {
					if (udef->variants[i].equals(dst)) {
						tag = (int)i;
						break;
					}
				}
				if (tag < 0 && udef->variants.size() == 2 && udef->variants[0].kind == TY_UNIT) {
					tag = 1;
					dst = udef->variants[1];
				}
			}
			if (tag >= 0) {
				if (!ctx->in_contract && stmts != nullptr) {
					ExprPtr tag_e = make_union_tag(base, pos);
					stmts->push_back(make_assert_stmt(
						OB_UNION_TAG,
						ctx->fn ? ctx->fn->name : "",
						"union type assertion tag match",
						make_binary(BOP_EQ, tag_e, make_bv(0, (uint64_t)tag, 32, false, pos), Type::make_bool(), false, pos),
						pos
					));
				}
				return make_union_get(base, tag, dst, pos);
			}
		}
		if (bt.kind == TY_BV && dst.kind != TY_UNIT) {
			ExprPtr a = std::make_shared<Expr>();
			a->kind = EX_ANY;
			a->type = dst;
			a->pos = pos;
			return a;
		}
		report_error(pos, "unsupported type assertion in verification lowering");
		return make_unit_lit(pos);
	}

	void emit_defers_down_to(FuncCtx *ctx, size_t min_depth, std::vector<StmtPtr> *out) {
		if (ctx->in_defer || out == nullptr) return;
		ctx->in_defer = true;
		bool prev_emitted = ctx->emitted_branch_flag;
		std::vector<::Ast *> to_run;
		for (size_t s = ctx->defer_scopes.size(); s > min_depth; s--) {
			const std::vector<::Ast *> &scope = ctx->defer_scopes[s - 1];
			for (size_t j = scope.size(); j > 0; j--) {
				to_run.push_back(scope[j - 1]);
			}
		}
		for (size_t i = 0; i < to_run.size(); i++) {
			lower_stmt(ctx, to_run[i], out);
		}
		ctx->emitted_branch_flag = prev_emitted;
		ctx->in_defer = false;
	}

	ExprPtr make_or_fail_cond(const ExprPtr &status, bool is_bool_ok, const SourcePos &pos) {
		if (!status) return make_bool(false, pos);
		const Type &st = unwrap_ref(status->type);
		if (is_bool_ok || st.kind == TY_BOOL) {
			return make_unary(UOP_NOT, status, Type::make_bool(), pos);
		}
		if (st.kind == TY_UNION) {
			ExprPtr tag_e = make_union_tag(status, pos);
			return make_binary(BOP_NE, tag_e, make_bv(0, 0, 32, false, pos), Type::make_bool(), false, pos);
		}
		if (is_bv_like(st)) {
			return make_binary(BOP_NE, status, make_bv(0, 0, bv_width_of(st), bv_signed_of(st), pos), Type::make_bool(), false, pos);
		}
		ExprPtr a = std::make_shared<Expr>();
		a->kind = EX_ANY;
		a->type = Type::make_bool();
		a->pos = pos;
		return a;
	}

	void lower_or_inner(
		FuncCtx *ctx,
		::Ast *inner_node,
		::Type *outer_result_odin_t,
		std::vector<ExprPtr> *out_vals,
		ExprPtr *out_status,
		bool *out_is_bool_ok,
		std::vector<StmtPtr> *stmts,
		const SourcePos &pos
	) {
		::Ast *u = ::unparen_expr(inner_node);
		*out_is_bool_ok = false;
		if (u == nullptr) {
			*out_status = make_bool(false, pos);
			*out_is_bool_ok = true;
			return;
		}
		if (u->kind == ::Ast_IndexExpr) {
			ExprPtr base = lower_expr(ctx, u->IndexExpr.expr, nullptr, stmts);
			const Type &bt = unwrap_ref(base->type);
			if (bt.kind == TY_MAP && bt.elem) {
				ExprPtr key = lower_expr(ctx, u->IndexExpr.index, bt.key ? bt.key.get() : nullptr, stmts);
				if (bt.key) key = coerce_to_type(key, *bt.key, pos);
				out_vals->push_back(make_map_get(base, key, *bt.elem, pos));
				*out_status = make_map_has(base, key, pos);
				*out_is_bool_ok = true;
				return;
			}
		}
		if (u->kind == ::Ast_TypeAssertion) {
			ExprPtr base = lower_expr(ctx, u->TypeAssertion.expr, nullptr, stmts);
			const Type &bt = unwrap_ref(base->type);
			::Type *ta_ot = outer_result_odin_t;
			if (ta_ot == nullptr && u->TypeAssertion.type != nullptr && u->TypeAssertion.type->tav.mode == ::Addressing_Type) {
				ta_ot = u->TypeAssertion.type->tav.type;
			}
			if (ta_ot == nullptr) {
				::Type *not_t = ::type_of_expr(u);
				if (not_t != nullptr && not_t->kind == ::Type_Tuple && not_t->Tuple.variables.count >= 1) {
					ta_ot = not_t->Tuple.variables[0]->type;
				} else {
					ta_ot = not_t;
				}
			}
			Type dst = lower_type(ta_ot, pos);
			if (bt.kind == TY_UNION) {
				const UnionDef *udef = prog->find_union(bt.name);
				int tag = -1;
				if (udef) {
					for (size_t i = 0; i < udef->variants.size(); i++) {
						if (udef->variants[i].equals(dst)) {
							tag = (int)i;
							break;
						}
					}
					if (tag < 0 && udef->variants.size() == 2 && udef->variants[0].kind == TY_UNIT) {
						tag = 1;
						dst = udef->variants[1];
					}
				}
				if (tag >= 0) {
					ExprPtr tag_e = make_union_tag(base, pos);
					ExprPtr ok_e = make_binary(BOP_EQ, tag_e, make_bv(0, (uint64_t)tag, 32, false, pos), Type::make_bool(), false, pos);
					ExprPtr val_e = make_ite(ok_e, make_union_get(base, tag, dst, pos), make_default_expr(prog, dst, pos), pos);
					out_vals->push_back(val_e);
					*out_status = ok_e;
					*out_is_bool_ok = true;
					return;
				}
			}
			ExprPtr any_v = std::make_shared<Expr>();
			any_v->kind = EX_ANY;
			any_v->type = dst;
			any_v->pos = pos;
			ExprPtr any_ok = std::make_shared<Expr>();
			any_ok->kind = EX_ANY;
			any_ok->type = Type::make_bool();
			any_ok->pos = pos;
			out_vals->push_back(any_v);
			*out_status = any_ok;
			*out_is_bool_ok = true;
			return;
		}

		::Type *inner_ot = ::type_of_expr(u);
		if (u->kind == ::Ast_CallExpr && inner_ot != nullptr && inner_ot->kind == ::Type_Tuple && inner_ot->Tuple.variables.count >= 2) {
			isize n = inner_ot->Tuple.variables.count;
			std::vector<std::string> tnames;
			std::vector<Type> ttypes;
			for (isize i = 0; i < n; i++) {
				std::string tn = fresh_tmp("or");
				Type tt = lower_type(inner_ot->Tuple.variables[i]->type, pos);
				ctx->local_vars[tn] = tt;
				tnames.push_back(tn);
				ttypes.push_back(tt);
			}
			lower_multi_return_call(ctx, u, tnames, ttypes, stmts);
			for (isize i = 0; i < n - 1; i++) {
				out_vals->push_back(make_var(tnames[(size_t)i], ttypes[(size_t)i], pos));
			}
			*out_status = make_var(tnames[(size_t)(n - 1)], ttypes[(size_t)(n - 1)], pos);
			*out_is_bool_ok = ::is_type_boolean(inner_ot->Tuple.variables[n - 1]->type);
			return;
		}

		ExprPtr single = lower_expr(ctx, u, nullptr, stmts);
		const Type &st = unwrap_ref(single->type);
		if (st.kind == TY_UNION && outer_result_odin_t != nullptr && outer_result_odin_t->kind != ::Type_Invalid) {
			const UnionDef *udef = prog->find_union(st.name);
			if (udef && udef->variants.size() == 2 && udef->variants[0].kind == TY_UNIT) {
				Type want = lower_type(outer_result_odin_t, pos);
				if (udef->variants[1].equals(want)) {
					ExprPtr tag_e = make_union_tag(single, pos);
					ExprPtr ok_e = make_binary(BOP_EQ, tag_e, make_bv(0, 1, 32, false, pos), Type::make_bool(), false, pos);
					ExprPtr val_e = make_ite(ok_e, make_union_get(single, 1, udef->variants[1], pos), make_default_expr(prog, udef->variants[1], pos), pos);
					out_vals->push_back(val_e);
					*out_status = ok_e;
					*out_is_bool_ok = true;
					return;
				}
			}
		}
		*out_status = single;
		*out_is_bool_ok = (inner_ot != nullptr && ::is_type_boolean(inner_ot)) || (st.kind == TY_BOOL);
	}

	void lower_or_return_multi(
		FuncCtx *ctx,
		::Ast *or_node,
		const std::vector<std::string> &target_names,
		const std::vector<Type> &target_types,
		std::vector<StmtPtr> *stmts
	) {
		SourcePos pos = make_ast_pos(or_node);
		::Type *outer_ot = ::type_of_expr(or_node);
		std::vector<ExprPtr> vals;
		ExprPtr status;
		bool is_bool_ok = false;
		lower_or_inner(ctx, or_node->OrReturnExpr.expr, outer_ot, &vals, &status, &is_bool_ok, stmts, pos);

		ExprPtr fail_cond = make_or_fail_cond(status, is_bool_ok, pos);
		if (stmts != nullptr) {
			std::vector<StmtPtr> early_ret;
			Func *fn = ctx->fn;
			if (fn != nullptr && !fn->returns.empty()) {
				const Param &last_ret = fn->returns.back();
				ExprPtr coerced_err = coerce_to_type(status, last_ret.type, pos);
				early_ret.push_back(make_assign_stmt(last_ret.name, last_ret.type, coerced_err, pos));
			}
			emit_defers_down_to(ctx, 0, &early_ret);
			if (fn != nullptr && !fn->returns.empty()) {
				for (size_t i = 0; i < fn->returns.size(); i++) {
					if (fn->returns[i].refinement) {
						ExprPtr rv = make_var(fn->returns[i].name, fn->returns[i].type, pos);
						emit_refinement_check(ctx, fn->returns[i].refinement, fn->returns[i].name, rv, "return refinement for " + fn->returns[i].name, &early_ret, pos);
					}
				}
			}
			StmtPtr ret_s = std::make_shared<Stmt>();
			ret_s->kind = ST_RETURN;
			ret_s->pos = pos;
			if (fn != nullptr && fn->returns.size() == 1) {
				ret_s->expr = make_var(fn->returns[0].name, fn->returns[0].type, pos);
			}
			early_ret.push_back(ret_s);
			stmts->push_back(make_branch_stmt(fail_cond, early_ret, std::vector<StmtPtr>(), pos));

			for (size_t i = 0; i < target_names.size() && i < vals.size(); i++) {
				if (target_names[i].empty()) continue;
				Type tt = i < target_types.size() ? target_types[i] : vals[i]->type;
				stmts->push_back(make_assign_stmt(target_names[i], tt, coerce_to_type(vals[i], tt, pos), pos));
			}
		}
	}

	ExprPtr lower_or_return_expr(FuncCtx *ctx, ::Ast *or_node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(or_node);
		::Type *outer_ot = ::type_of_expr(or_node);
		Type res_t = (outer_ot != nullptr && outer_ot->kind != ::Type_Invalid && outer_ot->kind != ::Type_Tuple)
			? lower_type(outer_ot, pos)
			: (expected_t ? *expected_t : Type::make_unit());
		if (res_t.kind == TY_UNIT) {
			lower_or_return_multi(ctx, or_node, std::vector<std::string>(), std::vector<Type>(), stmts);
			return make_unit_lit(pos);
		}
		std::string tn = fresh_tmp("or_val");
		ctx->local_vars[tn] = res_t;
		lower_or_return_multi(ctx, or_node, {tn}, {res_t}, stmts);
		return make_var(tn, res_t, pos);
	}

	ExprPtr lower_or_else_expr(FuncCtx *ctx, ::Ast *oe_node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(oe_node);
		::Type *outer_ot = ::type_of_expr(oe_node);
		Type res_t = (outer_ot != nullptr && outer_ot->kind != ::Type_Invalid)
			? lower_type(outer_ot, pos)
			: (expected_t ? *expected_t : Type::make_unit());
		std::vector<ExprPtr> vals;
		ExprPtr status;
		bool is_bool_ok = false;
		lower_or_inner(ctx, oe_node->OrElseExpr.x, outer_ot, &vals, &status, &is_bool_ok, stmts, pos);
		ExprPtr fail_cond = make_or_fail_cond(status, is_bool_ok, pos);
		ExprPtr ok_val = !vals.empty() ? coerce_to_type(vals[0], res_t, pos) : make_default_expr(prog, res_t, pos);

		if (stmts == nullptr || ctx->in_contract) {
			ExprPtr fb = coerce_to_type(lower_expr(ctx, oe_node->OrElseExpr.y, &res_t, stmts), res_t, pos);
			return make_ite(fail_cond, fb, ok_val, pos);
		}
		std::string rn = fresh_tmp("or_else");
		ctx->local_vars[rn] = res_t;
		std::vector<StmtPtr> fail_b;
		ExprPtr fb = coerce_to_type(lower_expr(ctx, oe_node->OrElseExpr.y, &res_t, &fail_b), res_t, pos);
		fail_b.push_back(make_assign_stmt(rn, res_t, fb, pos));
		std::vector<StmtPtr> ok_b;
		ok_b.push_back(make_assign_stmt(rn, res_t, ok_val, pos));
		stmts->push_back(make_branch_stmt(fail_cond, fail_b, ok_b, pos));
		return make_var(rn, res_t, pos);
	}

	void lower_or_branch_multi(
		FuncCtx *ctx,
		::Ast *ob_node,
		const std::vector<std::string> &target_names,
		const std::vector<Type> &target_types,
		std::vector<StmtPtr> *stmts
	) {
		SourcePos pos = make_ast_pos(ob_node);
		::Type *outer_ot = ::type_of_expr(ob_node);
		std::vector<ExprPtr> vals;
		ExprPtr status;
		bool is_bool_ok = false;
		lower_or_inner(ctx, ob_node->OrBranchExpr.expr, outer_ot, &vals, &status, &is_bool_ok, stmts, pos);

		ExprPtr fail_cond = make_or_fail_cond(status, is_bool_ok, pos);
		if (stmts != nullptr) {
			std::vector<StmtPtr> br_stmts;
			::TokenKind tk = ob_node->OrBranchExpr.token.kind;
			std::string lbl = extract_label_name(ob_node->OrBranchExpr.label);
			bool is_break = (tk == ::Token_or_break);
			for (size_t i = ctx->control_stack.size(); i > 0; i--) {
				const ControlTarget &ct = ctx->control_stack[i - 1];
				bool match = is_break
					? (lbl.empty() || ct.label == lbl)
					: (ct.is_loop && (lbl.empty() || ct.label == lbl));
				if (match) {
					emit_defers_down_to(ctx, ct.defer_depth, &br_stmts);
					if (is_break && !ct.break_flag.empty()) {
						br_stmts.push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(true, pos), pos));
						ctx->emitted_branch_flag = true;
					} else if (!is_break && !ct.cont_flag.empty()) {
						br_stmts.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(true, pos), pos));
						ctx->emitted_branch_flag = true;
					}
					break;
				}
				if (!ct.break_flag.empty()) {
					br_stmts.push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(true, pos), pos));
					ctx->emitted_branch_flag = true;
				}
			}
			std::vector<StmtPtr> ok_stmts;
			for (size_t i = 0; i < target_names.size() && i < vals.size(); i++) {
				if (target_names[i].empty()) continue;
				Type tt = i < target_types.size() ? target_types[i] : vals[i]->type;
				ok_stmts.push_back(make_assign_stmt(target_names[i], tt, coerce_to_type(vals[i], tt, pos), pos));
			}
			stmts->push_back(make_branch_stmt(fail_cond, br_stmts, ok_stmts, pos));
		}
	}

	ExprPtr lower_or_branch_expr(FuncCtx *ctx, ::Ast *ob_node, const Type *expected_t, std::vector<StmtPtr> *stmts) {
		SourcePos pos = make_ast_pos(ob_node);
		::Type *outer_ot = ::type_of_expr(ob_node);
		Type res_t = (outer_ot != nullptr && outer_ot->kind != ::Type_Invalid && outer_ot->kind != ::Type_Tuple)
			? lower_type(outer_ot, pos)
			: (expected_t ? *expected_t : Type::make_unit());
		if (res_t.kind == TY_UNIT) {
			lower_or_branch_multi(ctx, ob_node, std::vector<std::string>(), std::vector<Type>(), stmts);
			return make_unit_lit(pos);
		}
		std::string tn = fresh_tmp("or_br");
		ctx->local_vars[tn] = res_t;
		lower_or_branch_multi(ctx, ob_node, {tn}, {res_t}, stmts);
		return make_var(tn, res_t, pos);
	}

	ExprPtr build_active_guard(FuncCtx *ctx, const SourcePos &pos) {
		ExprPtr guard;
		for (size_t i = ctx->control_stack.size(); i > 0; i--) {
			const ControlTarget &ct = ctx->control_stack[i - 1];
			if (ct.has_break && !ct.break_flag.empty()) {
				guard = conjoin(guard, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), pos);
			}
			if (ct.has_cont && !ct.cont_flag.empty()) {
				guard = conjoin(guard, make_unary(UOP_NOT, make_var(ct.cont_flag, Type::make_bool(), pos), Type::make_bool(), pos), pos);
			}
			if (ct.has_fallthrough && !ct.fallthrough_flag.empty()) {
				guard = conjoin(guard, make_unary(UOP_NOT, make_var(ct.fallthrough_flag, Type::make_bool(), pos), Type::make_bool(), pos), pos);
			}
		}
		return guard;
	}

	void lower_stmt_slice(FuncCtx *ctx, const ::Slice<::Ast *> &ast_stmts, size_t start_idx, std::vector<StmtPtr> *out) {
		for (size_t i = start_idx; i < (size_t)ast_stmts.count; i++) {
			::Ast *st = ast_stmts[i];
			if (st == nullptr || st->kind == ::Ast_EmptyStmt) continue;
			bool prev_emitted = ctx->emitted_branch_flag;
			ctx->emitted_branch_flag = false;
			lower_stmt(ctx, st, out);
			bool this_emitted = ctx->emitted_branch_flag;
			ctx->emitted_branch_flag = prev_emitted || this_emitted;
			if (this_emitted && i + 1 < (size_t)ast_stmts.count) {
				ExprPtr guard = build_active_guard(ctx, make_ast_pos(ast_stmts[i + 1]));
				if (guard) {
					std::vector<StmtPtr> rest;
					lower_stmt_slice(ctx, ast_stmts, i + 1, &rest);
					if (!rest.empty()) {
						out->push_back(make_branch_stmt(guard, rest, std::vector<StmtPtr>(), make_ast_pos(ast_stmts[i + 1])));
					}
					return;
				}
			}
		}
	}

	void lower_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		if (node == nullptr) return;
		SourcePos pos = make_ast_pos(node);
		switch (node->kind) {
		case ::Ast_EmptyStmt:
			return;
		case ::Ast_BlockStmt: {
			ctx->defer_scopes.push_back(std::vector<::Ast *>());
			lower_stmt_slice(ctx, node->BlockStmt.stmts, 0, out);
			if (!ctx->defer_scopes.empty()) {
				std::vector<::Ast *> defers = std::move(ctx->defer_scopes.back());
				ctx->defer_scopes.pop_back();
				if (!defers.empty() && !ctx->in_defer) {
					ctx->in_defer = true;
					for (size_t j = defers.size(); j > 0; j--) {
						lower_stmt(ctx, defers[j - 1], out);
					}
					ctx->in_defer = false;
				}
			}
			return;
		}
		case ::Ast_DeferStmt:
			if (node->DeferStmt.stmt != nullptr) {
				if (ctx->defer_scopes.empty()) {
					ctx->defer_scopes.push_back(std::vector<::Ast *>());
				}
				ctx->defer_scopes.back().push_back(node->DeferStmt.stmt);
			}
			return;
		case ::Ast_ExprStmt:
			lower_expr_stmt(ctx, node, out);
			return;
		case ::Ast_ValueDecl:
			lower_value_decl(ctx, node, out);
			return;
		case ::Ast_AssignStmt:
			lower_assign_stmt(ctx, node, out);
			return;
		case ::Ast_IfStmt:
			lower_if_stmt(ctx, node, out);
			return;
		case ::Ast_WhenStmt:
			lower_when_stmt(ctx, node, out);
			return;
		case ::Ast_SwitchStmt:
			lower_switch_stmt(ctx, node, out);
			return;
		case ::Ast_TypeSwitchStmt:
			lower_type_switch_stmt(ctx, node, out);
			return;
		case ::Ast_ForStmt:
			lower_for_stmt(ctx, node, out);
			return;
		case ::Ast_RangeStmt:
			lower_range_stmt(ctx, node, out);
			return;
		case ::Ast_ReturnStmt:
			lower_return_stmt(ctx, node, out);
			return;
		case ::Ast_BranchStmt:
			lower_branch_stmt(ctx, node, out);
			return;
		default:
			report_error(pos, std::string("unsupported statement kind in verification lowering: ") + odin_str(::ast_strings[node->kind]));
			return;
		}
	}

	void lower_expr_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		::Ast *expr = node->ExprStmt.expr;
		if (expr == nullptr) return;
		SourcePos pos = make_ast_pos(expr);

		::VerifyExprNode *vn = ::verify_get_ast_expr(expr);
		if (vn != nullptr) {
			if (vn->kind == ::VerifyExpr_Reveal) {
				if (vn->arg0 != nullptr) {
					::Entity *re = ::entity_of_node(::unparen_expr(vn->arg0));
					if (re != nullptr && re->kind == ::Entity_Procedure) {
						StmtPtr rs = std::make_shared<Stmt>();
						rs->kind = ST_REVEAL;
						rs->pos = pos;
						rs->callee = get_or_assign_proc_name(re);
						out->push_back(rs);
					}
				}
				return;
			}
			if (vn->kind == ::VerifyExpr_Assert) {
				bool prev = ctx->in_contract;
				ctx->in_contract = true;
				std::vector<StmtPtr> dummy;
				ExprPtr formula = lower_expr(ctx, vn->arg0, nullptr, &dummy);
				ctx->in_contract = prev;
				out->push_back(make_assert_stmt(
					OB_ASSERT,
					ctx->fn ? ctx->fn->name : "",
					"assert " + expr_to_string(formula),
					formula,
					pos
				));
				return;
			}
			if (vn->kind == ::VerifyExpr_Assume) {
				bool prev = ctx->in_contract;
				ctx->in_contract = true;
				std::vector<StmtPtr> dummy;
				ExprPtr formula = lower_expr(ctx, vn->arg0, nullptr, &dummy);
				ctx->in_contract = prev;
				out->push_back(make_assume_stmt(formula, pos));
				return;
			}
			if (vn->kind == ::VerifyExpr_Ghost) {
				if (vn->arg0 != nullptr) {
					if (::is_ast_stmt(vn->arg0) || ::is_ast_decl(vn->arg0)) {
						lower_stmt(ctx, vn->arg0, out);
					} else {
						(void)lower_expr(ctx, vn->arg0, nullptr, out);
					}
				}
				return;
			}
		}

		(void)lower_expr(ctx, expr, nullptr, out);
	}

	void lower_multi_return_call(
		FuncCtx *ctx,
		::Ast *call_node,
		const std::vector<std::string> &target_names,
		const std::vector<Type> &target_types,
		std::vector<StmtPtr> *out
	) {
		SourcePos pos = make_ast_pos(call_node);
		ExprPtr ignored;
		if (try_lower_stdlib_call(ctx, call_node, target_names, &ignored, out)) {
			return;
		}
		::Ast *proc_ast = ::unparen_expr(call_node->CallExpr.proc);
		::Entity *callee = ::entity_of_node(proc_ast);
		if (callee == nullptr || callee->kind != ::Entity_Procedure) {
			::Type *pt = ::type_of_expr(proc_ast);
			::Type *pbt = pt != nullptr ? ::base_type(pt) : nullptr;
			if (pbt != nullptr && pbt->kind == ::Type_Proc) {
				for (isize i = 0; i < call_node->CallExpr.args.count; i++) {
					::Ast *arg = call_node->CallExpr.args[i];
					if (arg->kind == ::Ast_FieldValue) arg = arg->FieldValue.value;
					if (arg != nullptr && arg->tav.mode == ::Addressing_Type) continue;
					ExprPtr ae = lower_expr(ctx, arg, nullptr, out);
					::Type *aot = ::type_of_expr(arg);
					::Type *abt = aot != nullptr ? ::base_type(aot) : nullptr;
					if (abt != nullptr && abt->kind == ::Type_Pointer && out != nullptr) {
						PtrArgTarget tgt = extract_ptr_arg_target(ctx, arg, ae, out, pos, false);
						if (!tgt.root_var.empty() && tgt.root_var != "<ambiguous>" && ctx->local_vars.count(tgt.root_var) > 0) {
							out->push_back(make_havoc_stmt(tgt.root_var, unwrap_ref(ctx->local_vars[tgt.root_var]), pos));
						}
					}
				}
				for (size_t i = 0; i < target_names.size(); i++) {
					if (!target_names[i].empty()) {
						Type dt = i < target_types.size() ? target_types[i] : Type::make_bv(64, false);
						out->push_back(make_havoc_stmt(target_names[i], dt, pos));
					}
				}
				return;
			}
			report_error(pos, "unsupported multi-return call target in verification lowering");
			return;
		}
		std::vector<std::string> call_rets;
		for (size_t i = 0; i < target_names.size(); i++) {
			if (!target_names[i].empty()) {
				call_rets.push_back(target_names[i]);
			} else {
				std::string d = fresh_tmp("discard");
				Type dt = i < target_types.size() ? target_types[i] : Type::make_bv(64, false);
				ctx->local_vars[d] = dt;
				call_rets.push_back(d);
			}
		}
		lower_proc_call_stmt(ctx, call_node, callee, call_rets, out);
	}

	void lower_value_decl(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstValueDecl &vd = node->ValueDecl;

		if (!vd.is_mutable) {
			for (isize i = 0; i < vd.names.count; i++) {
				if (::is_blank_ident(vd.names[i])) continue;
				::Entity *ce = ::entity_of_node(vd.names[i]);
				if (ce != nullptr && ce->kind == ::Entity_TypeName) continue;
				std::string name = odin_str(vd.names[i]->Ident.token.string);
				if (i < vd.values.count && vd.values[i] != nullptr) {
					if (vd.values[i]->kind == ::Ast_ProcLit || vd.values[i]->tav.mode == ::Addressing_Type) continue;
					bool prev = ctx->in_contract;
					ctx->in_contract = true;
					std::vector<StmtPtr> dummy;
					ExprPtr ce = lower_expr(ctx, vd.values[i], nullptr, &dummy);
					ctx->in_contract = prev;
					if (ce) {
						ctx->local_const_bindings[name] = ce;
					}
				}
			}
			return;
		}

		if (vd.values.count == 0) {
			for (isize i = 0; i < vd.names.count; i++) {
				if (::is_blank_ident(vd.names[i])) continue;
				std::string vname = odin_str(vd.names[i]->Ident.token.string);
				::Entity *ve = ::entity_of_node(vd.names[i]);
				::Type *ot = (ve != nullptr && ve->type != nullptr) ? ve->type : ::type_of_expr(vd.type);
				Type vt = lower_type(ot, pos);
				ctx->local_vars[vname] = vt;
				ctx->local_odin_types[vname] = ot;
				ExprPtr def_v = make_default_expr(prog, vt, pos);
				if (vt.kind == TY_REF) {
					ctx->pointer_vars.insert(vname);
					ctx->local_vars[vname + "$is_nil"] = Type::make_bool();
					out->push_back(make_assign_stmt(vname + "$is_nil", Type::make_bool(), make_bool(true, pos), pos));
				}
				emit_struct_inv_checks(ctx, def_v, vt, out, pos);
				std::vector<ExprPtr> refs;
				extract_type_and_ast_refinements(ot, vd.type, vname, vt, &refs, ctx);
				ExprPtr combined_ref;
				for (size_t r = 0; r < refs.size(); r++) {
					combined_ref = conjoin(combined_ref, refs[r], pos);
				}
				ExprPtr elem_ref, key_ref;
				extract_container_elem_refinements(ot, vd.type, vt, &elem_ref, &key_ref, ctx);
				if (elem_ref) ctx->local_elem_refinements[vname] = elem_ref;
				if (key_ref) ctx->local_key_refinements[vname] = key_ref;
				if (combined_ref) {
					ctx->local_refinements[vname] = combined_ref;
					emit_refinement_check(ctx, combined_ref, vname, def_v, "type refinement for " + vname, out, pos);
				}
				out->push_back(make_assign_stmt(vname, vt, def_v, pos));
			}
			return;
		}

		if (vd.names.count == 2 && vd.values.count == 1) {
			::Ast *rhs0 = ::unparen_expr(vd.values[0]);
			bool is_addr_map_idx = (rhs0 != nullptr && rhs0->kind == ::Ast_UnaryExpr && rhs0->UnaryExpr.op.kind == ::Token_And &&
			                        ::unparen_expr(rhs0->UnaryExpr.expr) != nullptr &&
			                        ::unparen_expr(rhs0->UnaryExpr.expr)->kind == ::Ast_IndexExpr);
			::Ast *map_idx_ast = is_addr_map_idx ? ::unparen_expr(rhs0->UnaryExpr.expr) : rhs0;
			if (map_idx_ast != nullptr && map_idx_ast->kind == ::Ast_IndexExpr) {
				ExprPtr base = lower_expr(ctx, map_idx_ast->IndexExpr.expr, nullptr, out);
				const Type &bt = unwrap_ref(base->type);
				if (bt.kind == TY_MAP && bt.elem) {
					ExprPtr key = lower_expr(ctx, map_idx_ast->IndexExpr.index, bt.key ? bt.key.get() : nullptr, out);
					if (bt.key) key = coerce_to_type(key, *bt.key, pos);
					ExprPtr val_e = make_map_get(base, key, *bt.elem, pos);
					ExprPtr has_e = make_map_has(base, key, pos);
					if (!::is_blank_ident(vd.names[0])) {
						std::string v0 = odin_str(vd.names[0]->Ident.token.string);
						if (is_addr_map_idx) {
							Type ptr_t = Type::make_ref(*bt.elem);
							ctx->local_vars[v0] = ptr_t;
							ctx->local_vars[v0 + "$is_nil"] = Type::make_bool();
							::Entity *v0e = ::entity_of_node(vd.names[0]);
							if (v0e != nullptr && v0e->type != nullptr) ctx->local_odin_types[v0] = v0e->type;
							PtrArgTarget alias_tgt = extract_ptr_arg_target(ctx, rhs0, val_e, out, pos, true);
							if (!alias_tgt.root_var.empty()) {
								ctx->ptr_aliases[v0] = std::move(alias_tgt);
							} else {
								ctx->ptr_aliases.erase(v0);
							}
							out->push_back(make_assign_stmt(v0, ptr_t, val_e, pos));
							out->push_back(make_assign_stmt(v0 + "$is_nil", Type::make_bool(), make_unary(UOP_NOT, has_e, Type::make_bool(), pos), pos));
						} else {
							ctx->local_vars[v0] = *bt.elem;
							out->push_back(make_assign_stmt(v0, *bt.elem, val_e, pos));
						}
					}
					if (!::is_blank_ident(vd.names[1])) {
						std::string v1 = odin_str(vd.names[1]->Ident.token.string);
						ctx->local_vars[v1] = Type::make_bool();
						out->push_back(make_assign_stmt(v1, Type::make_bool(), has_e, pos));
					}
					return;
				}
			}
			if (rhs0 != nullptr && rhs0->kind == ::Ast_TypeAssertion) {
				ExprPtr base = lower_expr(ctx, rhs0->TypeAssertion.expr, nullptr, out);
				const Type &bt = unwrap_ref(base->type);
				::Type *ta_ot = nullptr;
				if (!::is_blank_ident(vd.names[0])) {
					::Entity *v0e = ::entity_of_node(vd.names[0]);
					if (v0e != nullptr && v0e->type != nullptr) ta_ot = v0e->type;
				}
				if (ta_ot == nullptr && rhs0->TypeAssertion.type != nullptr && rhs0->TypeAssertion.type->tav.mode == ::Addressing_Type) {
					ta_ot = rhs0->TypeAssertion.type->tav.type;
				}
				if (ta_ot == nullptr) ta_ot = ::type_of_expr(rhs0->TypeAssertion.type);
				Type dst = lower_type(ta_ot, pos);
				if (bt.kind == TY_UNION) {
					const UnionDef *udef = prog->find_union(bt.name);
					int tag = -1;
					if (udef) {
						for (size_t i = 0; i < udef->variants.size(); i++) {
							if (udef->variants[i].equals(dst)) {
								tag = (int)i;
								break;
							}
						}
						if (tag < 0 && udef->variants.size() == 2 && udef->variants[0].kind == TY_UNIT) {
							tag = 1;
							dst = udef->variants[1];
						}
					}
					if (tag >= 0) {
						ExprPtr tag_e = make_union_tag(base, pos);
						ExprPtr ok_e = make_binary(BOP_EQ, tag_e, make_bv(0, (uint64_t)tag, 32, false, pos), Type::make_bool(), false, pos);
						ExprPtr val_e = make_ite(ok_e, make_union_get(base, tag, dst, pos), make_default_expr(prog, dst, pos), pos);
						if (!::is_blank_ident(vd.names[0])) {
							std::string vn0 = odin_str(vd.names[0]->Ident.token.string);
							ctx->local_vars[vn0] = dst;
							ctx->local_odin_types[vn0] = ta_ot;
							out->push_back(make_assign_stmt(vn0, dst, val_e, pos));
						}
						if (!::is_blank_ident(vd.names[1])) {
							std::string vn1 = odin_str(vd.names[1]->Ident.token.string);
							ctx->local_vars[vn1] = Type::make_bool();
							out->push_back(make_assign_stmt(vn1, Type::make_bool(), ok_e, pos));
						}
						return;
					}
				}
				if (bt.kind == TY_BV && dst.kind != TY_UNIT) {
					if (!::is_blank_ident(vd.names[0])) {
						std::string vn0 = odin_str(vd.names[0]->Ident.token.string);
						ctx->local_vars[vn0] = dst;
						ctx->local_odin_types[vn0] = ta_ot;
						out->push_back(make_havoc_stmt(vn0, dst, pos));
					}
					if (!::is_blank_ident(vd.names[1])) {
						std::string vn1 = odin_str(vd.names[1]->Ident.token.string);
						ctx->local_vars[vn1] = Type::make_bool();
						out->push_back(make_havoc_stmt(vn1, Type::make_bool(), pos));
					}
					return;
				}
			}
		}

		if (vd.names.count > 1 && vd.values.count == 1) {
			::Ast *rhs0 = ::unparen_expr(vd.values[0]);
			if (rhs0 != nullptr && (rhs0->kind == ::Ast_CallExpr || rhs0->kind == ::Ast_OrReturnExpr || rhs0->kind == ::Ast_OrBranchExpr)) {
				std::vector<std::string> tnames;
				std::vector<Type> ttypes;
				for (isize i = 0; i < vd.names.count; i++) {
					if (::is_blank_ident(vd.names[i])) {
						tnames.push_back(std::string());
						ttypes.push_back(Type::make_bv(64, false));
					} else {
						std::string vname = odin_str(vd.names[i]->Ident.token.string);
						::Entity *ve = ::entity_of_node(vd.names[i]);
						::Type *ot = ve != nullptr ? ve->type : nullptr;
						Type vt = lower_type(ot, pos);
						ctx->local_vars[vname] = vt;
						ctx->local_odin_types[vname] = ot;
						tnames.push_back(vname);
						ttypes.push_back(vt);
					}
				}
				if (rhs0->kind == ::Ast_CallExpr) {
					lower_multi_return_call(ctx, rhs0, tnames, ttypes, out);
				} else if (rhs0->kind == ::Ast_OrReturnExpr) {
					lower_or_return_multi(ctx, rhs0, tnames, ttypes, out);
				} else {
					lower_or_branch_multi(ctx, rhs0, tnames, ttypes, out);
				}
				for (isize i = 0; i < vd.names.count; i++) {
					if (tnames[(size_t)i].empty()) continue;
					std::string vname = tnames[(size_t)i];
					::Type *ot = ctx->local_odin_types[vname];
					Type vt = ttypes[(size_t)i];
					std::vector<ExprPtr> refs;
					extract_type_and_ast_refinements(ot, vd.type, vname, vt, &refs, ctx);
					ExprPtr combined_ref;
					for (size_t r = 0; r < refs.size(); r++) {
						combined_ref = conjoin(combined_ref, refs[r], pos);
					}
					if (combined_ref) {
						ctx->local_refinements[vname] = combined_ref;
						emit_refinement_check(ctx, combined_ref, vname, make_var(vname, vt, pos), "type refinement for " + vname, out, pos);
					}
				}
				return;
			}
		}

		std::vector<ExprPtr> lowered_rhs;
		std::vector<Type> var_types;
		std::vector<::Type *> var_odin_types;
		for (isize i = 0; i < vd.names.count && i < vd.values.count; i++) {
			::Entity *ve = ::entity_of_node(vd.names[i]);
			::Type *ot = (ve != nullptr && ve->type != nullptr) ? ve->type : ::type_of_expr(vd.values[i]);
			Type vt = lower_type(ot, pos);
			var_types.push_back(vt);
			var_odin_types.push_back(ot);
			ExprPtr rv = lower_expr(ctx, vd.values[i], &vt, out);
			rv = coerce_to_type(rv, vt, pos);
			emit_union_variant_checks(ctx, rv, out, pos);
			lowered_rhs.push_back(rv);
		}

		for (size_t i = 0; i < lowered_rhs.size(); i++) {
			if (::is_blank_ident(vd.names[(isize)i])) continue;
			std::string vname = odin_str(vd.names[(isize)i]->Ident.token.string);
			Type vt = var_types[i];
			::Type *ot = var_odin_types[i];
			ctx->local_vars[vname] = vt;
			ctx->local_odin_types[vname] = ot;
			if (ot != nullptr) {
				::Type *obt = ::base_type(ot);
				if (obt != nullptr && obt->kind == ::Type_Pointer) {
					ctx->pointer_vars.insert(vname);
					ctx->local_vars[vname + "$is_nil"] = Type::make_bool();
					ExprPtr nil_e = compute_ptr_is_nil_expr(ctx, vd.values[(isize)i], lowered_rhs[i], pos);
					out->push_back(make_assign_stmt(vname + "$is_nil", Type::make_bool(), nil_e, pos));
					PtrArgTarget alias_tgt = extract_ptr_arg_target(ctx, vd.values[(isize)i], lowered_rhs[i], out, pos, true);
					if (!alias_tgt.root_var.empty()) {
						ctx->ptr_aliases[vname] = std::move(alias_tgt);
					} else {
						ctx->ptr_aliases.erase(vname);
					}
					if (lowered_rhs[i] && lowered_rhs[i]->kind == EX_VAR && !lowered_rhs[i]->name.empty()) {
						std::unordered_map<std::string, std::string>::const_iterator rvit = ctx->raw_slice_views.find(lowered_rhs[i]->name);
						if (rvit != ctx->raw_slice_views.end()) {
							ctx->raw_slice_views[vname] = rvit->second;
						} else {
							ctx->raw_slice_views.erase(vname);
						}
					} else {
						ctx->raw_slice_views.erase(vname);
					}
				}
			}

			::Ast *inferred_type_ast = vd.type;
			if (inferred_type_ast == nullptr && (isize)i < vd.values.count && vd.values[(isize)i] != nullptr) {
				::Ast *rv_ast = ::unparen_expr(vd.values[(isize)i]);
				if (rv_ast != nullptr && rv_ast->kind == ::Ast_CompoundLit && rv_ast->CompoundLit.type != nullptr) {
					inferred_type_ast = rv_ast->CompoundLit.type;
				} else if (rv_ast != nullptr && rv_ast->kind == ::Ast_CallExpr && rv_ast->CallExpr.args.count >= 1) {
					::Ast *p_ast = ::unparen_expr(rv_ast->CallExpr.proc);
					if (p_ast != nullptr && p_ast->kind == ::Ast_Ident && odin_str(p_ast->Ident.token.string) == "make") {
						inferred_type_ast = rv_ast->CallExpr.args[0];
					}
				}
			}
			std::vector<ExprPtr> refs;
			extract_type_and_ast_refinements(ot, inferred_type_ast, vname, vt, &refs, ctx);
			ExprPtr combined_ref;
			for (size_t r = 0; r < refs.size(); r++) {
				combined_ref = conjoin(combined_ref, refs[r], pos);
			}
			ExprPtr elem_ref;
			ExprPtr key_ref;
			extract_container_elem_refinements(ot, inferred_type_ast, vt, &elem_ref, &key_ref, ctx);
			if (elem_ref) ctx->local_elem_refinements[vname] = elem_ref;
			if (key_ref) ctx->local_key_refinements[vname] = key_ref;
			if (combined_ref) {
				ctx->local_refinements[vname] = combined_ref;
				if (vd.type != nullptr) {
					emit_refinement_check(ctx, combined_ref, vname, lowered_rhs[i], "type refinement for " + vname, out, pos);
				}
			}
			out->push_back(make_assign_stmt(vname, vt, lowered_rhs[i], pos));
		}
	}

	::TokenKind compound_assign_base_op(::TokenKind op) {
		switch (op) {
		case ::Token_AddEq:    return ::Token_Add;
		case ::Token_SubEq:    return ::Token_Sub;
		case ::Token_MulEq:    return ::Token_Mul;
		case ::Token_QuoEq:    return ::Token_Quo;
		case ::Token_ModEq:    return ::Token_Mod;
		case ::Token_ModModEq: return ::Token_ModMod;
		case ::Token_AndEq:    return ::Token_And;
		case ::Token_OrEq:     return ::Token_Or;
		case ::Token_XorEq:    return ::Token_Xor;
		case ::Token_AndNotEq: return ::Token_AndNot;
		case ::Token_ShlEq:    return ::Token_Shl;
		case ::Token_ShrEq:    return ::Token_Shr;
		case ::Token_CmpAndEq: return ::Token_CmpAnd;
		case ::Token_CmpOrEq:  return ::Token_CmpOr;
		default:               return ::Token_Invalid;
		}
	}

	bool decompose_lvalue(
		FuncCtx *ctx,
		::Ast *lhs,
		std::string *root_var,
		Type *root_type,
		std::vector<LValueStep> *steps,
		ExprPtr *leaf_read,
		std::vector<StmtPtr> *stmts,
		bool deref_ptr_alias = false,
		bool *out_wrote_through_ptr = nullptr
	) {
		::Ast *u = ::unparen_expr(lhs);
		if (u == nullptr) return false;
		SourcePos pos = make_ast_pos(u);

		if (u->kind == ::Ast_Implicit && u->Implicit.kind == ::Token_context) {
			std::string cname = "__odin_context";
			*root_var = cname;
			if (ctx->local_vars.count(cname) > 0) {
				*root_type = ctx->local_vars[cname];
			} else {
				*root_type = lower_type(::type_of_expr(u), pos);
				ctx->local_vars[cname] = *root_type;
			}
			*leaf_read = make_var(cname, unwrap_ref(*root_type), pos);
			return true;
		}

		if (u->kind == ::Ast_Ident) {
			std::string vname = odin_str(u->Ident.token.string);
			if (deref_ptr_alias) {
				if (out_wrote_through_ptr != nullptr) *out_wrote_through_ptr = true;
				std::unordered_map<std::string, PtrArgTarget>::const_iterator ait = ctx->ptr_aliases.find(vname);
				if (ait != ctx->ptr_aliases.end() && !ait->second.root_var.empty()) {
					if (!ait->second.is_exact) {
						report_error(pos, "cannot write through conservatively merged pointer alias '" + vname + "'");
						return false;
					}
					*root_var = ait->second.root_var;
					if (ctx->local_vars.count(*root_var) > 0) {
						*root_type = ctx->local_vars[*root_var];
					} else {
						report_error(pos, "unknown pointer alias target '" + *root_var + "'");
						return false;
					}
					ExprPtr cur = make_var(*root_var, unwrap_ref(*root_type), pos);
					for (size_t k = 0; k < ait->second.steps.size(); k++) {
						const PtrPathStep &ps = ait->second.steps[k];
						const Type &bt = unwrap_ref(cur->type);
						if (ps.kind == PtrPathStep::STEP_FIELD) {
							Type ft = Type::make_unit();
							if (bt.kind == TY_STRUCT) {
								const StructDef *sdef = prog->find_struct(bt.name);
								if (sdef) {
									for (size_t f = 0; f < sdef->fields.size(); f++) {
										if (sdef->fields[f].name == ps.field_name) {
											ft = sdef->fields[f].type;
											break;
										}
									}
								}
							}
							if (ft.kind == TY_UNIT) {
								report_error(pos, "cannot resolve field '" + ps.field_name + "' through pointer alias '" + vname + "'");
								return false;
							}
							LValueStep st;
							st.kind = LValueStep::STEP_FIELD;
							st.field_name = ps.field_name;
							st.result_type = ft;
							st.base_before = cur;
							st.pos = pos;
							steps->push_back(st);
							cur = make_struct_get(cur, ps.field_name, ft, pos);
						} else if (ps.kind == PtrPathStep::STEP_INDEX && ps.index_expr) {
							emit_slice_bounds_check(ctx, cur, ps.index_expr, stmts, pos);
							Type et = bt.elem ? *bt.elem : Type::make_unit();
							LValueStep st;
							st.kind = LValueStep::STEP_INDEX;
							st.index_expr = ps.index_expr;
							st.result_type = et;
							st.base_before = cur;
							st.pos = pos;
							steps->push_back(st);
							cur = make_slice_get(cur, ps.index_expr, et, pos);
						} else if (ps.kind == PtrPathStep::STEP_MAP_KEY && ps.index_expr) {
							Type et = bt.elem ? *bt.elem : Type::make_unit();
							LValueStep st;
							st.kind = LValueStep::STEP_MAP_KEY;
							st.index_expr = ps.index_expr;
							st.result_type = et;
							st.base_before = cur;
							st.pos = pos;
							steps->push_back(st);
							cur = make_map_get(cur, ps.index_expr, et, pos);
						}
					}
					*leaf_read = cur;
					return true;
				}
			}
			*root_var = vname;
			if (ctx->local_vars.count(vname) > 0) {
				*root_type = ctx->local_vars[vname];
			} else {
				*root_type = lower_type(::type_of_expr(u), pos);
				ctx->local_vars[vname] = *root_type;
			}
			*leaf_read = make_var(vname, unwrap_ref(*root_type), pos);
			return true;
		}

		if (u->kind == ::Ast_DerefExpr) {
			if (out_wrote_through_ptr != nullptr) *out_wrote_through_ptr = true;
			::Ast *inner_u = ::unparen_expr(u->DerefExpr.expr);
			bool is_cast_ptr = (inner_u != nullptr && (
				inner_u->kind == ::Ast_TypeCast ||
				inner_u->kind == ::Ast_AutoCast ||
				(inner_u->kind == ::Ast_CallExpr && ::unparen_expr(inner_u->CallExpr.proc) != nullptr &&
				 ::unparen_expr(inner_u->CallExpr.proc)->tav.mode == ::Addressing_Type)
			));
			if (is_cast_ptr) {
				ExprPtr pe = lower_expr(ctx, inner_u, nullptr, stmts);
				if (pe && pe->kind == EX_VAR && !pe->name.empty() && ctx->local_vars.count(pe->name) > 0) {
					*root_var = pe->name;
					*root_type = ctx->local_vars[pe->name];
					*leaf_read = make_var(pe->name, unwrap_ref(*root_type), pos);
					return true;
				}
			}
			return decompose_lvalue(ctx, u->DerefExpr.expr, root_var, root_type, steps, leaf_read, stmts, true, out_wrote_through_ptr);
		}

		if (u->kind == ::Ast_SelectorExpr) {
			::Type *base_ot = ::type_of_expr(u->SelectorExpr.expr);
			::Type *base_bt = base_ot != nullptr ? ::base_type(base_ot) : nullptr;
			bool auto_deref = (base_bt != nullptr && base_bt->kind == ::Type_Pointer);
			if (auto_deref && out_wrote_through_ptr != nullptr) *out_wrote_through_ptr = true;
			ExprPtr base_val;
			::Ast *sel_base_u = ::unparen_expr(u->SelectorExpr.expr);
			bool is_cast_base = auto_deref && sel_base_u != nullptr && (
				sel_base_u->kind == ::Ast_TypeCast ||
				sel_base_u->kind == ::Ast_AutoCast ||
				(sel_base_u->kind == ::Ast_CallExpr && ::unparen_expr(sel_base_u->CallExpr.proc) != nullptr &&
				 ::unparen_expr(sel_base_u->CallExpr.proc)->tav.mode == ::Addressing_Type)
			);
			if (is_cast_base) {
				ExprPtr pe = lower_expr(ctx, sel_base_u, nullptr, stmts);
				if (pe && pe->kind == EX_VAR && !pe->name.empty() && ctx->local_vars.count(pe->name) > 0) {
					*root_var = pe->name;
					*root_type = ctx->local_vars[pe->name];
					base_val = make_var(pe->name, unwrap_ref(*root_type), pos);
				} else {
					return false;
				}
			} else if (!decompose_lvalue(ctx, u->SelectorExpr.expr, root_var, root_type, steps, &base_val, stmts, auto_deref, out_wrote_through_ptr)) {
				return false;
			}
			std::string fname = (u->SelectorExpr.selector != nullptr && u->SelectorExpr.selector->kind == ::Ast_Ident)
				? odin_str(u->SelectorExpr.selector->Ident.token.string)
				: std::string();
			const Type &bt = unwrap_ref(base_val->type);
			Type ft = lower_type(::type_of_expr(u), pos);
			if (bt.kind == TY_STRUCT) {
				const StructDef *sdef = prog->find_struct(bt.name);
				if (sdef) {
					for (size_t i = 0; i < sdef->fields.size(); i++) {
						if (sdef->fields[i].name == fname) {
							ft = sdef->fields[i].type;
							break;
						}
					}
				}
			}
			LValueStep st;
			st.kind = LValueStep::STEP_FIELD;
			st.field_name = fname;
			st.result_type = ft;
			st.result_odin_type = ::type_of_expr(u);
			st.base_before = base_val;
			st.pos = pos;
			steps->push_back(st);
			*leaf_read = make_struct_get(base_val, fname, ft, pos);
			return true;
		}

		if (u->kind == ::Ast_IndexExpr) {
			::Type *base_ot = ::type_of_expr(u->IndexExpr.expr);
			::Type *base_bt = base_ot != nullptr ? ::base_type(base_ot) : nullptr;
			bool auto_deref = (base_bt != nullptr && base_bt->kind == ::Type_Pointer);
			ExprPtr base_val;
			if (!decompose_lvalue(ctx, u->IndexExpr.expr, root_var, root_type, steps, &base_val, stmts, auto_deref)) {
				return false;
			}
			const Type &bt = unwrap_ref(base_val->type);
			if (bt.kind == TY_MAP) {
				ExprPtr key = lower_expr(ctx, u->IndexExpr.index, bt.key ? bt.key.get() : nullptr, stmts);
				if (bt.key) key = coerce_to_type(key, *bt.key, pos);
				Type et = bt.elem ? *bt.elem : lower_type(::type_of_expr(u), pos);
				LValueStep st;
				st.kind = LValueStep::STEP_MAP_KEY;
				st.index_expr = key;
				st.result_type = et;
				st.result_odin_type = ::type_of_expr(u);
				st.base_before = base_val;
				st.pos = pos;
				steps->push_back(st);
				*leaf_read = make_map_get(base_val, key, et, pos);
				return true;
			}
			ExprPtr idx = lower_expr(ctx, u->IndexExpr.index, nullptr, stmts);
			emit_slice_bounds_check(ctx, base_val, idx, stmts, pos);
			Type et = bt.elem ? *bt.elem : lower_type(::type_of_expr(u), pos);
			LValueStep st;
			st.kind = LValueStep::STEP_INDEX;
			st.index_expr = idx;
			st.result_type = et;
			st.result_odin_type = ::type_of_expr(u);
			st.base_before = base_val;
			st.pos = pos;
			steps->push_back(st);
			*leaf_read = make_slice_get(base_val, idx, et, pos);
			return true;
		}

		report_error(pos, "unsupported assignment target in verification lowering");
		return false;
	}

	void havoc_preserving_ptr_nil(FuncCtx *ctx, const std::string &var_name, std::vector<StmtPtr> *stmts, const SourcePos &pos) {
		std::unordered_map<std::string, Type>::const_iterator vit = ctx->local_vars.find(var_name);
		if (vit == ctx->local_vars.end()) return;
		const Type &vt = vit->second;
		if (vt.kind == TY_REF) {
			std::string nil_var = var_name + "$is_nil";
			if (ctx->local_vars.count(nil_var) == 0) {
				ctx->local_vars[nil_var] = Type::make_bool();
			}
			std::string saved_nil = fresh_tmp("raw_nil");
			ctx->local_vars[saved_nil] = Type::make_bool();
			stmts->push_back(make_assign_stmt(saved_nil, Type::make_bool(), make_var(nil_var, Type::make_bool(), pos), pos));
			stmts->push_back(make_havoc_stmt(var_name, vt, pos));
			stmts->push_back(make_assign_stmt(nil_var, Type::make_bool(), make_var(saved_nil, Type::make_bool(), pos), pos));
		} else {
			stmts->push_back(make_havoc_stmt(var_name, vt, pos));
		}
	}

	void commit_lvalue_assign(
		FuncCtx *ctx,
		const std::string &root_var,
		const Type &root_type,
		const std::vector<LValueStep> &steps,
		ExprPtr new_leaf_val,
		std::vector<StmtPtr> *stmts,
		const SourcePos &pos,
		bool wrote_through_ptr = false
	) {
		ExprPtr cur = new_leaf_val;
		for (size_t i = steps.size(); i > 0; i--) {
			const LValueStep &st = steps[i - 1];
			if (st.kind == LValueStep::STEP_FIELD) {
				cur = make_struct_set(st.base_before, st.field_name, cur, st.pos);
				emit_struct_inv_checks(ctx, cur, st.base_before->type, stmts, st.pos);
			} else if (st.kind == LValueStep::STEP_MAP_KEY) {
				if (i == 1) {
					std::unordered_map<std::string, ExprPtr>::const_iterator erit = ctx->local_elem_refinements.find(root_var);
					if (erit != ctx->local_elem_refinements.end() && erit->second) {
						emit_refinement_check(ctx, erit->second, "it", cur, "map value refinement for " + root_var, stmts, st.pos);
					}
					std::unordered_map<std::string, ExprPtr>::const_iterator krit = ctx->local_key_refinements.find(root_var);
					if (krit != ctx->local_key_refinements.end() && krit->second && st.index_expr) {
						emit_refinement_check(ctx, krit->second, "it", st.index_expr, "map key refinement for " + root_var, stmts, st.pos);
					}
				}
				cur = make_map_set(st.base_before, st.index_expr, cur, st.pos);
			} else {
				if (i == 1) {
					std::unordered_map<std::string, ExprPtr>::const_iterator erit = ctx->local_elem_refinements.find(root_var);
					if (erit != ctx->local_elem_refinements.end() && erit->second) {
						emit_refinement_check(ctx, erit->second, "it", cur, "element refinement for " + root_var, stmts, st.pos);
					}
				}
				cur = make_slice_set(st.base_before, st.index_expr, cur, st.pos);
			}
		}

		std::unordered_map<std::string, ExprPtr>::const_iterator rit = ctx->local_refinements.find(root_var);
		if (rit != ctx->local_refinements.end() && rit->second) {
			emit_refinement_check(ctx, rit->second, root_var, cur, "type refinement for " + root_var, stmts, pos);
		}
		bool is_ptr_deref_write = wrote_through_ptr || (!steps.empty() && root_type.kind == TY_REF);
		Type assign_t = (!is_ptr_deref_write && steps.empty() && root_type.kind == TY_REF)
			? root_type
			: unwrap_ref(root_type);
		stmts->push_back(make_assign_stmt(root_var, assign_t, cur, pos));

		if (is_ptr_deref_write) {
			std::unordered_map<std::string, std::string>::const_iterator rvit = ctx->raw_slice_views.find(root_var);
			if (rvit != ctx->raw_slice_views.end()) {
				std::string backing = rvit->second;
				std::unordered_map<std::string, Type>::const_iterator bit = ctx->local_vars.find(backing);
				if (bit != ctx->local_vars.end()) {
					const Type &bvt = bit->second;
					const Type &but = unwrap_ref(bvt);
					if (but.kind == TY_SLICE || but.kind == TY_DYN_ARRAY) {
						Type len_t = Type::make_bv(target_int_bits(), true);
						std::string saved_len = fresh_tmp("raw_len");
						ctx->local_vars[saved_len] = len_t;
						ExprPtr bvar = make_var(backing, but, pos);
						stmts->push_back(make_assign_stmt(saved_len, len_t, make_slice_len(bvar, pos), pos));
						std::string saved_cap;
						if (but.kind == TY_DYN_ARRAY) {
							saved_cap = fresh_tmp("raw_cap");
							ctx->local_vars[saved_cap] = len_t;
							stmts->push_back(make_assign_stmt(saved_cap, len_t, make_slice_cap(bvar, pos), pos));
						}
						havoc_preserving_ptr_nil(ctx, backing, stmts, pos);
						stmts->push_back(make_assume_stmt(
							make_binary(BOP_EQ, make_slice_len(bvar, pos), make_var(saved_len, len_t, pos), Type::make_bool(), false, pos),
							pos
						));
						if (!saved_cap.empty()) {
							stmts->push_back(make_assume_stmt(
								make_binary(BOP_EQ, make_slice_cap(bvar, pos), make_var(saved_cap, len_t, pos), Type::make_bool(), false, pos),
								pos
							));
						}
					} else {
						havoc_preserving_ptr_nil(ctx, backing, stmts, pos);
					}
					std::vector<std::string> aliased_views;
					for (std::unordered_map<std::string, std::string>::const_iterator oit = ctx->raw_slice_views.begin();
					     oit != ctx->raw_slice_views.end(); ++oit) {
						if (oit->second == backing && oit->first != root_var) {
							aliased_views.push_back(oit->first);
						}
					}
					std::sort(aliased_views.begin(), aliased_views.end());
					for (size_t vi = 0; vi < aliased_views.size(); vi++) {
						havoc_preserving_ptr_nil(ctx, aliased_views[vi], stmts, pos);
					}
				}
			}
		} else {
			std::vector<std::string> aliased_views;
			for (std::unordered_map<std::string, std::string>::const_iterator oit = ctx->raw_slice_views.begin();
			     oit != ctx->raw_slice_views.end(); ++oit) {
				if (oit->second == root_var && oit->first != root_var) {
					aliased_views.push_back(oit->first);
				}
			}
			std::sort(aliased_views.begin(), aliased_views.end());
			for (size_t vi = 0; vi < aliased_views.size(); vi++) {
				havoc_preserving_ptr_nil(ctx, aliased_views[vi], stmts, pos);
			}
		}
	}

	void lower_assign_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstAssignStmt &as = node->AssignStmt;
		::TokenKind op = as.op.kind;

		if (op == ::Token_Eq && as.lhs.count == 2 && as.rhs.count == 1) {
			::Ast *rhs0 = ::unparen_expr(as.rhs[0]);
			bool is_addr_map_idx = (rhs0 != nullptr && rhs0->kind == ::Ast_UnaryExpr && rhs0->UnaryExpr.op.kind == ::Token_And &&
			                        ::unparen_expr(rhs0->UnaryExpr.expr) != nullptr &&
			                        ::unparen_expr(rhs0->UnaryExpr.expr)->kind == ::Ast_IndexExpr);
			::Ast *map_idx_ast = is_addr_map_idx ? ::unparen_expr(rhs0->UnaryExpr.expr) : rhs0;
			if (map_idx_ast != nullptr && map_idx_ast->kind == ::Ast_IndexExpr) {
				ExprPtr base = lower_expr(ctx, map_idx_ast->IndexExpr.expr, nullptr, out);
				const Type &bt = unwrap_ref(base->type);
				if (bt.kind == TY_MAP && bt.elem) {
					ExprPtr key = lower_expr(ctx, map_idx_ast->IndexExpr.index, bt.key ? bt.key.get() : nullptr, out);
					if (bt.key) key = coerce_to_type(key, *bt.key, pos);
					ExprPtr val_e = make_map_get(base, key, *bt.elem, pos);
					ExprPtr has_e = make_map_has(base, key, pos);
					ExprPtr vals[2] = {val_e, has_e};
					if (is_addr_map_idx && !::is_blank_ident(as.lhs[0])) {
						::Ast *lhs0_u = ::unparen_expr(as.lhs[0]);
						if (lhs0_u != nullptr && lhs0_u->kind == ::Ast_Ident) {
							std::string vn = odin_str(lhs0_u->Ident.token.string);
							PtrArgTarget alias_tgt = extract_ptr_arg_target(ctx, rhs0, val_e, out, pos, true);
							if (!alias_tgt.root_var.empty()) {
								ctx->ptr_aliases[vn] = std::move(alias_tgt);
							} else {
								ctx->ptr_aliases.erase(vn);
							}
							ctx->raw_slice_views.erase(vn);
						}
					}
					for (isize i = 0; i < 2; i++) {
						if (::is_blank_ident(as.lhs[i])) continue;
						std::string rv;
						Type rt;
						std::vector<LValueStep> steps;
						ExprPtr lr;
						bool wrote_through_ptr = false;
						if (decompose_lvalue(ctx, as.lhs[i], &rv, &rt, &steps, &lr, out, false, &wrote_through_ptr)) {
							commit_lvalue_assign(ctx, rv, rt, steps, vals[i], out, pos, wrote_through_ptr);
							if (is_addr_map_idx && i == 0 && !wrote_through_ptr && steps.empty() && rt.kind == TY_REF) {
								ctx->local_vars[rv + "$is_nil"] = Type::make_bool();
								out->push_back(make_assign_stmt(rv + "$is_nil", Type::make_bool(), make_unary(UOP_NOT, has_e, Type::make_bool(), pos), pos));
							}
						}
					}
					return;
				}
			}
			if (rhs0 != nullptr && rhs0->kind == ::Ast_TypeAssertion) {
				ExprPtr base = lower_expr(ctx, rhs0->TypeAssertion.expr, nullptr, out);
				const Type &bt = unwrap_ref(base->type);
				::Type *ta_ot = !::is_blank_ident(as.lhs[0]) ? ::type_of_expr(as.lhs[0]) : nullptr;
				if (ta_ot == nullptr && rhs0->TypeAssertion.type != nullptr && rhs0->TypeAssertion.type->tav.mode == ::Addressing_Type) {
					ta_ot = rhs0->TypeAssertion.type->tav.type;
				}
				Type dst = lower_type(ta_ot, pos);
				if (bt.kind == TY_UNION) {
					const UnionDef *udef = prog->find_union(bt.name);
					int tag = -1;
					if (udef) {
						for (size_t i = 0; i < udef->variants.size(); i++) {
							if (udef->variants[i].equals(dst)) { tag = (int)i; break; }
						}
						if (tag < 0 && udef->variants.size() == 2 && udef->variants[0].kind == TY_UNIT) {
							tag = 1;
							dst = udef->variants[1];
						}
					}
					if (tag >= 0) {
						ExprPtr tag_e = make_union_tag(base, pos);
						ExprPtr ok_e = make_binary(BOP_EQ, tag_e, make_bv(0, (uint64_t)tag, 32, false, pos), Type::make_bool(), false, pos);
						ExprPtr val_e = make_ite(ok_e, make_union_get(base, tag, dst, pos), make_default_expr(prog, dst, pos), pos);
						ExprPtr vals[2] = {val_e, ok_e};
						for (isize i = 0; i < 2; i++) {
							if (::is_blank_ident(as.lhs[i])) continue;
							std::string rv; Type rt; std::vector<LValueStep> steps; ExprPtr lr;
							if (decompose_lvalue(ctx, as.lhs[i], &rv, &rt, &steps, &lr, out)) {
								commit_lvalue_assign(ctx, rv, rt, steps, vals[i], out, pos);
							}
						}
						return;
					}
				}
			}
		}

		if (op == ::Token_Eq && as.lhs.count > 1 && as.rhs.count == 1) {
			::Ast *rhs0 = ::unparen_expr(as.rhs[0]);
			if (rhs0 != nullptr && (rhs0->kind == ::Ast_CallExpr || rhs0->kind == ::Ast_OrReturnExpr || rhs0->kind == ::Ast_OrBranchExpr)) {
				std::vector<std::string> tmp_names;
				std::vector<Type> tmp_types;
				for (isize i = 0; i < as.lhs.count; i++) {
					if (::is_blank_ident(as.lhs[i])) {
						tmp_names.push_back(std::string());
						tmp_types.push_back(Type::make_bv(64, false));
					} else {
						Type lt = lower_type(::type_of_expr(as.lhs[i]), pos);
						std::string tn = fresh_tmp("mret");
						ctx->local_vars[tn] = lt;
						tmp_names.push_back(tn);
						tmp_types.push_back(lt);
					}
				}
				if (rhs0->kind == ::Ast_CallExpr) {
					lower_multi_return_call(ctx, rhs0, tmp_names, tmp_types, out);
				} else if (rhs0->kind == ::Ast_OrReturnExpr) {
					lower_or_return_multi(ctx, rhs0, tmp_names, tmp_types, out);
				} else {
					lower_or_branch_multi(ctx, rhs0, tmp_names, tmp_types, out);
				}
				for (isize i = 0; i < as.lhs.count; i++) {
					if (::is_blank_ident(as.lhs[i])) continue;
					std::string root_var;
					Type root_type;
					std::vector<LValueStep> steps;
					ExprPtr leaf_read;
					if (decompose_lvalue(ctx, as.lhs[i], &root_var, &root_type, &steps, &leaf_read, out)) {
						ExprPtr val = make_var(tmp_names[(size_t)i], tmp_types[(size_t)i], pos);
						commit_lvalue_assign(ctx, root_var, root_type, steps, val, out, pos);
					}
				}
				return;
			}
		}

		if (op == ::Token_Eq) {
			std::vector<ExprPtr> rhs_vals;
			for (isize i = 0; i < as.lhs.count && i < as.rhs.count; i++) {
				Type lt = ::is_blank_ident(as.lhs[i]) ? Type::make_unit() : lower_type(::type_of_expr(as.lhs[i]), pos);
				ExprPtr rv = lower_expr(ctx, as.rhs[i], lt.kind != TY_UNIT ? &lt : nullptr, out);
				if (lt.kind != TY_UNIT) {
					rv = coerce_to_type(rv, lt, pos);
					emit_union_variant_checks(ctx, rv, out, pos);
				}
				if (as.lhs.count > 1 && !::is_blank_ident(as.lhs[i])) {
					std::string tn = fresh_tmp("asgn");
					ctx->local_vars[tn] = rv->type;
					out->push_back(make_assign_stmt(tn, rv->type, rv, pos));
					rhs_vals.push_back(make_var(tn, rv->type, pos));
				} else {
					rhs_vals.push_back(rv);
				}
			}
			std::vector<std::pair<std::string, PtrArgTarget>> new_ptr_aliases;
			std::vector<std::string> erase_ptr_aliases;
			std::vector<std::pair<std::string, std::string>> new_raw_views;
			std::vector<std::string> erase_raw_views;
			for (size_t i = 0; i < rhs_vals.size(); i++) {
				if (::is_blank_ident(as.lhs[(isize)i])) continue;
				::Ast *lhs_u = ::unparen_expr(as.lhs[(isize)i]);
				if (lhs_u != nullptr && lhs_u->kind == ::Ast_Ident) {
					::Type *lot = ::type_of_expr(lhs_u);
					if (lot != nullptr) {
						::Type *lbt = ::base_type(lot);
						if (lbt != nullptr && lbt->kind == ::Type_Pointer) {
							std::string vn = odin_str(lhs_u->Ident.token.string);
							ctx->local_vars[vn + "$is_nil"] = Type::make_bool();
							ExprPtr nil_e = compute_ptr_is_nil_expr(ctx, as.rhs[(isize)i], rhs_vals[i], pos);
							out->push_back(make_assign_stmt(vn + "$is_nil", Type::make_bool(), nil_e, pos));
							PtrArgTarget alias_tgt = extract_ptr_arg_target(ctx, as.rhs[(isize)i], rhs_vals[i], out, pos, true);
							if (!alias_tgt.root_var.empty()) {
								new_ptr_aliases.push_back(std::make_pair(vn, std::move(alias_tgt)));
							} else {
								erase_ptr_aliases.push_back(vn);
							}
							if (rhs_vals[i] && rhs_vals[i]->kind == EX_VAR && !rhs_vals[i]->name.empty()) {
								std::unordered_map<std::string, std::string>::const_iterator rvit = ctx->raw_slice_views.find(rhs_vals[i]->name);
								if (rvit != ctx->raw_slice_views.end()) {
									new_raw_views.push_back(std::make_pair(vn, rvit->second));
								} else {
									erase_raw_views.push_back(vn);
								}
							} else {
								erase_raw_views.push_back(vn);
							}
						}
					}
				}
			}
			for (size_t i = 0; i < erase_ptr_aliases.size(); i++) {
				ctx->ptr_aliases.erase(erase_ptr_aliases[i]);
			}
			for (size_t i = 0; i < new_ptr_aliases.size(); i++) {
				ctx->ptr_aliases[new_ptr_aliases[i].first] = std::move(new_ptr_aliases[i].second);
			}
			for (size_t i = 0; i < erase_raw_views.size(); i++) {
				ctx->raw_slice_views.erase(erase_raw_views[i]);
			}
			for (size_t i = 0; i < new_raw_views.size(); i++) {
				ctx->raw_slice_views[new_raw_views[i].first] = new_raw_views[i].second;
			}
			for (size_t i = 0; i < rhs_vals.size(); i++) {
				if (::is_blank_ident(as.lhs[(isize)i])) continue;
				std::string root_var;
				Type root_type;
				std::vector<LValueStep> steps;
				ExprPtr leaf_read;
				bool wrote_through_ptr = false;
				if (decompose_lvalue(ctx, as.lhs[(isize)i], &root_var, &root_type, &steps, &leaf_read, out, false, &wrote_through_ptr)) {
					commit_lvalue_assign(ctx, root_var, root_type, steps, rhs_vals[i], out, pos, wrote_through_ptr);
				}
			}
			return;
		}

		::TokenKind base_op = compound_assign_base_op(op);
		if (base_op == ::Token_Invalid || as.lhs.count != 1 || as.rhs.count != 1) {
			report_error(pos, "unsupported compound assignment in verification lowering");
			return;
		}

		std::string root_var;
		Type root_type;
		std::vector<LValueStep> steps;
		ExprPtr cur_val;
		bool wrote_through_ptr = false;
		if (!decompose_lvalue(ctx, as.lhs[0], &root_var, &root_type, &steps, &cur_val, out, false, &wrote_through_ptr)) {
			return;
		}

		if (base_op == ::Token_CmpAnd || base_op == ::Token_CmpOr) {
			std::vector<StmtPtr> rhs_stmts;
			ExprPtr rv = lower_expr(ctx, as.rhs[0], nullptr, &rhs_stmts);
			if (rhs_stmts.empty()) {
				ExprPtr res = make_binary(base_op == ::Token_CmpAnd ? BOP_AND : BOP_OR, cur_val, rv, Type::make_bool(), false, pos);
				commit_lvalue_assign(ctx, root_var, root_type, steps, res, out, pos, wrote_through_ptr);
			} else {
				std::vector<StmtPtr> update_stmts = std::move(rhs_stmts);
				commit_lvalue_assign(ctx, root_var, root_type, steps, rv, &update_stmts, pos, wrote_through_ptr);
				if (base_op == ::Token_CmpAnd) {
					out->push_back(make_branch_stmt(cur_val, update_stmts, std::vector<StmtPtr>(), pos));
				} else {
					out->push_back(make_branch_stmt(cur_val, std::vector<StmtPtr>(), update_stmts, pos));
				}
			}
			return;
		}

		const Type *rhint = (base_op == ::Token_Shl || base_op == ::Token_Shr) ? nullptr : &cur_val->type;
		ExprPtr rv = lower_expr(ctx, as.rhs[0], rhint, out);
		if (rhint != nullptr) rv = coerce_to_type(rv, *rhint, pos);
		ExprPtr res = lower_binary_op(ctx, base_op, cur_val, rv, cur_val->type, out, pos);
		commit_lvalue_assign(ctx, root_var, root_type, steps, res, out, pos, wrote_through_ptr);
	}

	void collect_direct_assigned_idents(::Ast *node, std::unordered_set<std::string> *out) {
		if (node == nullptr) return;
		switch (node->kind) {
		case ::Ast_BlockStmt:
			for (isize i = 0; i < node->BlockStmt.stmts.count; i++) {
				collect_direct_assigned_idents(node->BlockStmt.stmts[i], out);
			}
			break;
		case ::Ast_AssignStmt:
			for (isize i = 0; i < node->AssignStmt.lhs.count; i++) {
				::Ast *lhs = ::unparen_expr(node->AssignStmt.lhs[i]);
				if (lhs != nullptr && lhs->kind == ::Ast_Ident && !::is_blank_ident(lhs)) {
					out->insert(odin_str(lhs->Ident.token.string));
				}
			}
			break;
		case ::Ast_IfStmt:
			collect_direct_assigned_idents(node->IfStmt.init, out);
			collect_direct_assigned_idents(node->IfStmt.body, out);
			collect_direct_assigned_idents(node->IfStmt.else_stmt, out);
			break;
		case ::Ast_WhenStmt:
			collect_direct_assigned_idents(node->WhenStmt.body, out);
			collect_direct_assigned_idents(node->WhenStmt.else_stmt, out);
			break;
		case ::Ast_SwitchStmt:
			collect_direct_assigned_idents(node->SwitchStmt.init, out);
			collect_direct_assigned_idents(node->SwitchStmt.body, out);
			break;
		case ::Ast_TypeSwitchStmt:
			collect_direct_assigned_idents(node->TypeSwitchStmt.body, out);
			break;
		case ::Ast_CaseClause:
			for (isize i = 0; i < node->CaseClause.stmts.count; i++) {
				collect_direct_assigned_idents(node->CaseClause.stmts[i], out);
			}
			break;
		case ::Ast_ForStmt:
			collect_direct_assigned_idents(node->ForStmt.init, out);
			collect_direct_assigned_idents(node->ForStmt.post, out);
			collect_direct_assigned_idents(node->ForStmt.body, out);
			break;
		case ::Ast_RangeStmt:
			collect_direct_assigned_idents(node->RangeStmt.init, out);
			collect_direct_assigned_idents(node->RangeStmt.body, out);
			break;
		case ::Ast_DeferStmt:
			collect_direct_assigned_idents(node->DeferStmt.stmt, out);
			break;
		default:
			break;
		}
	}

	void invalidate_loop_reassigned_aliases(FuncCtx *ctx, ::Ast *body, ::Ast *post) {
		std::unordered_set<std::string> assigned;
		collect_direct_assigned_idents(body, &assigned);
		collect_direct_assigned_idents(post, &assigned);
		for (std::unordered_set<std::string>::const_iterator it = assigned.begin(); it != assigned.end(); ++it) {
			const std::string &name = *it;
			bool is_tracked_alias = (ctx->ptr_aliases.count(name) > 0);
			bool is_outer_ptr = false;
			std::unordered_map<std::string, Type>::const_iterator lit = ctx->local_vars.find(name);
			if (lit != ctx->local_vars.end() && lit->second.kind == TY_REF) {
				is_outer_ptr = true;
			}
			if (is_tracked_alias || is_outer_ptr) {
				PtrArgTarget ambiguous;
				ambiguous.root_var = "<ambiguous>";
				ambiguous.is_exact = false;
				ctx->ptr_aliases[name] = std::move(ambiguous);
			}
		}
	}

	std::unordered_map<std::string, PtrArgTarget> merge_ptr_alias_maps(
		const std::unordered_map<std::string, PtrArgTarget> &saved,
		const std::unordered_map<std::string, Type> &outer_locals,
		const std::vector<std::unordered_map<std::string, PtrArgTarget>> &branches
	) {
		std::unordered_map<std::string, PtrArgTarget> merged;
		if (branches.empty()) return saved;
		std::unordered_set<std::string> keys;
		for (std::unordered_map<std::string, PtrArgTarget>::const_iterator it = saved.begin(); it != saved.end(); ++it) {
			keys.insert(it->first);
		}
		for (size_t b = 0; b < branches.size(); b++) {
			for (std::unordered_map<std::string, PtrArgTarget>::const_iterator it = branches[b].begin(); it != branches[b].end(); ++it) {
				if (outer_locals.count(it->first) > 0) {
					keys.insert(it->first);
				}
			}
		}
		for (std::unordered_set<std::string>::const_iterator kit = keys.begin(); kit != keys.end(); ++kit) {
			const std::string &key = *kit;
			bool all_have = true;
			bool all_same_root = true;
			bool all_exact_same = true;
			std::string first_root;
			const PtrArgTarget *first_tgt = nullptr;
			for (size_t b = 0; b < branches.size(); b++) {
				std::unordered_map<std::string, PtrArgTarget>::const_iterator bi = branches[b].find(key);
				if (bi == branches[b].end() || bi->second.root_var.empty()) {
					all_have = false;
					all_exact_same = false;
					break;
				}
				if (b == 0) {
					first_root = bi->second.root_var;
					first_tgt = &bi->second;
					if (!bi->second.is_exact) all_exact_same = false;
				} else {
					if (bi->second.root_var != first_root) {
						all_same_root = false;
						all_exact_same = false;
						break;
					}
					if (!bi->second.is_exact || bi->second.steps.size() != first_tgt->steps.size()) {
						all_exact_same = false;
					} else {
						for (size_t k = 0; k < first_tgt->steps.size(); k++) {
							if (bi->second.steps[k].kind != first_tgt->steps[k].kind ||
							    bi->second.steps[k].field_name != first_tgt->steps[k].field_name ||
							    bi->second.steps[k].index_expr.get() != first_tgt->steps[k].index_expr.get()) {
								all_exact_same = false;
								break;
							}
						}
					}
				}
			}
			if (all_have && all_same_root && all_exact_same && first_tgt != nullptr) {
				merged[key] = *first_tgt;
			} else {
				PtrArgTarget conservative;
				conservative.root_var = (all_have && all_same_root && !first_root.empty()) ? first_root : std::string("<ambiguous>");
				conservative.is_exact = false;
				merged[key] = std::move(conservative);
			}
		}
		return merged;
	}

	void lower_if_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstIfStmt &is = node->IfStmt;
		if (is.init != nullptr) {
			lower_stmt(ctx, is.init, out);
		}
		ExprPtr cond = lower_expr(ctx, is.cond, nullptr, out);
		std::vector<StmtPtr> then_b;
		std::vector<StmtPtr> else_b;
		bool prev_emitted = ctx->emitted_branch_flag;

		std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;
		std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;

		ctx->emitted_branch_flag = false;
		lower_stmt(ctx, is.body, &then_b);
		bool then_emitted = ctx->emitted_branch_flag;
		std::unordered_map<std::string, PtrArgTarget> then_aliases = ctx->ptr_aliases;

		ctx->ptr_aliases = saved_aliases;
		ctx->emitted_branch_flag = false;
		if (is.else_stmt != nullptr) {
			lower_stmt(ctx, is.else_stmt, &else_b);
		}
		bool else_emitted = ctx->emitted_branch_flag;
		std::unordered_map<std::string, PtrArgTarget> else_aliases = ctx->ptr_aliases;

		std::vector<std::unordered_map<std::string, PtrArgTarget>> branches;
		branches.push_back(std::move(then_aliases));
		branches.push_back(std::move(else_aliases));
		ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, branches);

		ctx->emitted_branch_flag = prev_emitted || then_emitted || else_emitted;
		out->push_back(make_branch_stmt(cond, then_b, else_b, pos));
	}

	void lower_when_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		const ::AstWhenStmt &ws = node->WhenStmt;
		bool cond_val = false;
		if (ws.is_cond_determined) {
			cond_val = ws.determined_cond;
		} else {
			::TypeAndValue ctav = ::type_and_value_of_expr(ws.cond);
			if (ctav.value.kind == ::ExactValue_Bool) {
				cond_val = ctav.value.value_bool;
			}
		}
		if (cond_val) {
			lower_stmt(ctx, ws.body, out);
		} else if (ws.else_stmt != nullptr) {
			lower_stmt(ctx, ws.else_stmt, out);
		}
	}

	void lower_switch_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstSwitchStmt &ss = node->SwitchStmt;
		if (ss.init != nullptr) {
			lower_stmt(ctx, ss.init, out);
		}

		ExprPtr tag_expr;
		Type tag_type = Type::make_unit();
		if (ss.tag != nullptr) {
			tag_expr = lower_expr(ctx, ss.tag, nullptr, out);
			tag_type = tag_expr->type;
			if (tag_expr->kind != EX_VAR) {
				std::string tname = fresh_tmp("sw");
				ctx->local_vars[tname] = tag_type;
				out->push_back(make_assign_stmt(tname, tag_type, tag_expr, pos));
				tag_expr = make_var(tname, tag_type, pos);
			}
		}

		if (ss.body == nullptr || ss.body->kind != ::Ast_BlockStmt) {
			return;
		}

		std::string sw_label = extract_label_name(ss.label);
		ControlScan scan;
		scan_control_rec(ss.body, sw_label, false, false, false, &scan);

		ControlTarget ct;
		ct.label = sw_label;
		ct.is_loop = false;
		ct.has_break = scan.has_break;
		ct.has_fallthrough = scan.has_fallthrough;
		ct.defer_depth = ctx->defer_scopes.size();
		if (scan.has_break) {
			ct.break_flag = fresh_tmp("sw_brk");
			ctx->local_vars[ct.break_flag] = Type::make_bool();
		}
		if (scan.has_fallthrough) {
			ct.fallthrough_flag = fresh_tmp("sw_ft");
			ctx->local_vars[ct.fallthrough_flag] = Type::make_bool();
		}

		if (scan.has_fallthrough) {
			std::vector<::Ast *> all_cases;
			int default_idx = -1;
			for (isize i = 0; i < ss.body->BlockStmt.stmts.count; i++) {
				::Ast *c = ss.body->BlockStmt.stmts[i];
				if (c == nullptr || c->kind != ::Ast_CaseClause) continue;
				if (c->CaseClause.list.count == 0) {
					default_idx = (int)all_cases.size();
				}
				all_cases.push_back(c);
			}
			std::vector<std::string> match_vars(all_cases.size());
			std::string any_match = fresh_tmp("sw_any");
			ctx->local_vars[any_match] = Type::make_bool();
			out->push_back(make_assign_stmt(any_match, Type::make_bool(), make_bool(false, pos), pos));
			for (size_t i = 0; i < all_cases.size(); i++) {
				match_vars[i] = fresh_tmp("sw_m");
				ctx->local_vars[match_vars[i]] = Type::make_bool();
				out->push_back(make_assign_stmt(match_vars[i], Type::make_bool(), make_bool(false, pos), pos));
			}
			for (size_t i = 0; i < all_cases.size(); i++) {
				if ((int)i == default_idx) continue;
				::Ast *cc = all_cases[i];
				SourcePos cpos = make_ast_pos(cc);
				std::vector<StmtPtr> eval_stmts;
				ExprPtr cond;
				for (isize k = 0; k < cc->CaseClause.list.count; k++) {
					::Ast *item = ::unparen_expr(cc->CaseClause.list[k]);
					ExprPtr one;
					if (tag_expr && item->kind == ::Ast_BinaryExpr &&
					    (item->BinaryExpr.op.kind == ::Token_RangeHalf || item->BinaryExpr.op.kind == ::Token_RangeFull)) {
						ExprPtr lo = lower_expr(ctx, item->BinaryExpr.left, &tag_type, &eval_stmts);
						ExprPtr hi = lower_expr(ctx, item->BinaryExpr.right, &tag_type, &eval_stmts);
						lo = coerce_to_type(lo, tag_type, cpos);
						hi = coerce_to_type(hi, tag_type, cpos);
						ExprPtr ge = lower_binary_op(ctx, ::Token_GtEq, tag_expr, lo, Type::make_bool(), &eval_stmts, cpos);
						ExprPtr hi_cmp = lower_binary_op(
							ctx,
							item->BinaryExpr.op.kind == ::Token_RangeFull ? ::Token_LtEq : ::Token_Lt,
							tag_expr,
							hi,
							Type::make_bool(),
							&eval_stmts,
							cpos
						);
						one = make_binary(BOP_AND, ge, hi_cmp, Type::make_bool(), false, cpos);
					} else if (tag_expr) {
						ExprPtr cv = lower_expr(ctx, item, &tag_type, &eval_stmts);
						cv = coerce_to_type(cv, tag_type, cpos);
						one = make_binary(BOP_EQ, tag_expr, cv, Type::make_bool(), false, cpos);
					} else {
						one = lower_expr(ctx, item, nullptr, &eval_stmts);
					}
					cond = cond ? make_binary(BOP_OR, cond, one, Type::make_bool(), false, cpos) : one;
				}
				if (!cond) cond = make_bool(false, cpos);
				std::vector<StmtPtr> match_then;
				match_then.push_back(make_assign_stmt(match_vars[i], Type::make_bool(), make_bool(true, cpos), cpos));
				match_then.push_back(make_assign_stmt(any_match, Type::make_bool(), make_bool(true, cpos), cpos));
				eval_stmts.push_back(make_branch_stmt(cond, match_then, std::vector<StmtPtr>(), cpos));
				out->push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(any_match, Type::make_bool(), cpos), Type::make_bool(), cpos), eval_stmts, std::vector<StmtPtr>(), cpos));
			}
			if (default_idx >= 0) {
				out->push_back(make_assign_stmt(match_vars[(size_t)default_idx], Type::make_bool(), make_unary(UOP_NOT, make_var(any_match, Type::make_bool(), pos), Type::make_bool(), pos), pos));
			}
			out->push_back(make_assign_stmt(ct.fallthrough_flag, Type::make_bool(), make_bool(false, pos), pos));
			if (ct.has_break) {
				out->push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(false, pos), pos));
			}
			ctx->control_stack.push_back(ct);
			bool prev_emitted = ctx->emitted_branch_flag;
			std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;
			std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
			std::vector<std::unordered_map<std::string, PtrArgTarget>> case_alias_maps;
			case_alias_maps.push_back(saved_aliases);
			for (size_t i = 0; i < all_cases.size(); i++) {
				::Ast *cc = all_cases[i];
				SourcePos cpos = make_ast_pos(cc);
				ExprPtr run_cond = make_binary(BOP_OR, make_var(match_vars[i], Type::make_bool(), cpos), make_var(ct.fallthrough_flag, Type::make_bool(), cpos), Type::make_bool(), false, cpos);
				if (ct.has_break) {
					run_cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), cpos), Type::make_bool(), cpos), run_cond, Type::make_bool(), false, cpos);
				}
				std::vector<StmtPtr> case_body;
				case_body.push_back(make_assign_stmt(ct.fallthrough_flag, Type::make_bool(), make_bool(false, cpos), cpos));
				ctx->ptr_aliases = saved_aliases;
				ctx->emitted_branch_flag = false;
				lower_stmt_slice(ctx, cc->CaseClause.stmts, 0, &case_body);
				case_alias_maps.push_back(ctx->ptr_aliases);
				out->push_back(make_branch_stmt(run_cond, case_body, std::vector<StmtPtr>(), cpos));
			}
			ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, case_alias_maps);
			ctx->control_stack.pop_back();
			ctx->emitted_branch_flag = prev_emitted;
			return;
		}

		std::vector<::Ast *> explicit_cases;
		::Ast *default_case = nullptr;
		for (isize i = 0; i < ss.body->BlockStmt.stmts.count; i++) {
			::Ast *c = ss.body->BlockStmt.stmts[i];
			if (c == nullptr || c->kind != ::Ast_CaseClause) continue;
			if (c->CaseClause.list.count == 0) {
				default_case = c;
			} else {
				explicit_cases.push_back(c);
			}
		}

		ctx->control_stack.push_back(ct);
		bool prev_emitted = ctx->emitted_branch_flag;
		std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;
		std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
		std::vector<std::unordered_map<std::string, PtrArgTarget>> case_alias_maps;

		std::vector<StmtPtr> current_else;
		if (default_case != nullptr) {
			if (ct.has_break) {
				current_else.push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(false, pos), pos));
			}
			ctx->ptr_aliases = saved_aliases;
			ctx->emitted_branch_flag = false;
			lower_stmt_slice(ctx, default_case->CaseClause.stmts, 0, &current_else);
			case_alias_maps.push_back(ctx->ptr_aliases);
		} else {
			case_alias_maps.push_back(saved_aliases);
		}

		for (size_t i = explicit_cases.size(); i > 0; i--) {
			::Ast *cc = explicit_cases[i - 1];
			SourcePos cpos = make_ast_pos(cc);
			ctx->ptr_aliases = saved_aliases;
			std::vector<StmtPtr> cond_stmts;
			ExprPtr cond;
			for (isize k = 0; k < cc->CaseClause.list.count; k++) {
				::Ast *item = ::unparen_expr(cc->CaseClause.list[k]);
				ExprPtr one;
				if (tag_expr && item->kind == ::Ast_BinaryExpr &&
				    (item->BinaryExpr.op.kind == ::Token_RangeHalf || item->BinaryExpr.op.kind == ::Token_RangeFull)) {
					ExprPtr lo = lower_expr(ctx, item->BinaryExpr.left, &tag_type, &cond_stmts);
					ExprPtr hi = lower_expr(ctx, item->BinaryExpr.right, &tag_type, &cond_stmts);
					lo = coerce_to_type(lo, tag_type, cpos);
					hi = coerce_to_type(hi, tag_type, cpos);
					ExprPtr ge = lower_binary_op(ctx, ::Token_GtEq, tag_expr, lo, Type::make_bool(), &cond_stmts, cpos);
					ExprPtr hi_cmp = lower_binary_op(
						ctx,
						item->BinaryExpr.op.kind == ::Token_RangeFull ? ::Token_LtEq : ::Token_Lt,
						tag_expr,
						hi,
						Type::make_bool(),
						&cond_stmts,
						cpos
					);
					one = make_binary(BOP_AND, ge, hi_cmp, Type::make_bool(), false, cpos);
				} else if (tag_expr) {
					ExprPtr cv = lower_expr(ctx, item, &tag_type, &cond_stmts);
					cv = coerce_to_type(cv, tag_type, cpos);
					one = make_binary(BOP_EQ, tag_expr, cv, Type::make_bool(), false, cpos);
				} else {
					one = lower_expr(ctx, item, nullptr, &cond_stmts);
				}
				cond = cond ? make_binary(BOP_OR, cond, one, Type::make_bool(), false, cpos) : one;
			}
			if (!cond) cond = make_bool(false, cpos);

			std::vector<StmtPtr> case_body;
			if (ct.has_break) {
				case_body.push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(false, cpos), cpos));
			}
			ctx->emitted_branch_flag = false;
			lower_stmt_slice(ctx, cc->CaseClause.stmts, 0, &case_body);
			case_alias_maps.push_back(ctx->ptr_aliases);

			std::vector<StmtPtr> wrapped;
			for (size_t s = 0; s < cond_stmts.size(); s++) {
				wrapped.push_back(cond_stmts[s]);
			}
			wrapped.push_back(make_branch_stmt(cond, case_body, current_else, cpos));
			current_else = std::move(wrapped);
		}

		ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, case_alias_maps);
		ctx->control_stack.pop_back();
		ctx->emitted_branch_flag = prev_emitted;
		for (size_t i = 0; i < current_else.size(); i++) {
			out->push_back(current_else[i]);
		}
	}

	void lower_type_switch_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstTypeSwitchStmt &ts = node->TypeSwitchStmt;
		std::string bind_name;
		::Ast *union_ast = ts.tag;
		if (ts.tag != nullptr && ts.tag->kind == ::Ast_AssignStmt) {
			if (ts.tag->AssignStmt.lhs.count >= 1 && ts.tag->AssignStmt.lhs[0] != nullptr &&
			    !::is_blank_ident(ts.tag->AssignStmt.lhs[0]) && ts.tag->AssignStmt.lhs[0]->kind == ::Ast_Ident) {
				bind_name = odin_str(ts.tag->AssignStmt.lhs[0]->Ident.token.string);
			}
			if (ts.tag->AssignStmt.rhs.count >= 1) {
				union_ast = ts.tag->AssignStmt.rhs[0];
			}
		}
		if (union_ast == nullptr || ts.body == nullptr || ts.body->kind != ::Ast_BlockStmt) {
			return;
		}
		ExprPtr u_expr = lower_expr(ctx, union_ast, nullptr, out);
		const Type &ut = unwrap_ref(u_expr->type);
		if (ut.kind != TY_UNION) {
			report_error(pos, "type switch target must be a union type in verification lowering");
			return;
		}
		if (u_expr->kind != EX_VAR) {
			std::string uname = fresh_tmp("tsw");
			ctx->local_vars[uname] = ut;
			out->push_back(make_assign_stmt(uname, ut, u_expr, pos));
			u_expr = make_var(uname, ut, pos);
		}
		const UnionDef *udef = prog->find_union(ut.name);
		if (!udef) {
			report_error(pos, "unknown union definition in type switch");
			return;
		}
		ExprPtr tag_e = make_union_tag(u_expr, pos);

		std::vector<::Ast *> explicit_cases;
		::Ast *default_case = nullptr;
		for (isize i = 0; i < ts.body->BlockStmt.stmts.count; i++) {
			::Ast *c = ts.body->BlockStmt.stmts[i];
			if (c == nullptr || c->kind != ::Ast_CaseClause) continue;
			if (c->CaseClause.list.count == 0) {
				default_case = c;
			} else {
				explicit_cases.push_back(c);
			}
		}

		std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;
		std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
		std::vector<std::unordered_map<std::string, PtrArgTarget>> case_alias_maps;

		::Type *union_ot = ::type_of_expr(union_ast);
		::Type *union_bt = union_ot != nullptr ? ::base_type(union_ot) : nullptr;
		bool is_shared_nil = (union_bt != nullptr && union_bt->kind == ::Type_Union && union_bt->Union.kind == ::UnionType_shared_nil);

		std::vector<StmtPtr> current_else;
		if (default_case != nullptr) {
			ctx->ptr_aliases = saved_aliases;
			bool had_const = !bind_name.empty() && ctx->local_const_bindings.count(bind_name) > 0;
			ExprPtr prev_const = had_const ? ctx->local_const_bindings[bind_name] : nullptr;
			if (!bind_name.empty()) {
				std::string bvar = fresh_tmp(bind_name);
				ctx->local_vars[bvar] = ut;
				ctx->local_const_bindings[bind_name] = make_var(bvar, ut, pos);
				current_else.push_back(make_assign_stmt(bvar, ut, u_expr, pos));
			}
			lower_stmt_slice(ctx, default_case->CaseClause.stmts, 0, &current_else);
			case_alias_maps.push_back(ctx->ptr_aliases);
			if (!bind_name.empty()) {
				if (had_const) ctx->local_const_bindings[bind_name] = prev_const;
				else ctx->local_const_bindings.erase(bind_name);
			}
		} else {
			case_alias_maps.push_back(saved_aliases);
		}

		for (size_t i = explicit_cases.size(); i > 0; i--) {
			::Ast *cc = explicit_cases[i - 1];
			SourcePos cpos = make_ast_pos(cc);
			ctx->ptr_aliases = saved_aliases;
			ExprPtr cond;
			int single_tag = -1;
			Type single_vt = ut;
			for (isize k = 0; k < cc->CaseClause.list.count; k++) {
				::Ast *item = ::unparen_expr(cc->CaseClause.list[k]);
				::Type *vt_ot = item->tav.mode == ::Addressing_Type ? item->tav.type : ::type_of_expr(item);
				Type vt = lower_type(vt_ot, cpos);
				int matched_tag = -1;
				for (size_t v = 0; v < udef->variants.size(); v++) {
					if (udef->variants[v].equals(vt)) {
						matched_tag = (int)v;
						break;
					}
				}
				if (matched_tag < 0 && item->kind == ::Ast_Ident && odin_str(item->Ident.token.string) == "nil" &&
				    !udef->variants.empty() && udef->variants[0].kind == TY_UNIT) {
					matched_tag = 0;
					vt = Type::make_unit();
				}
				if (matched_tag >= 0) {
					if (cc->CaseClause.list.count == 1) {
						single_tag = matched_tag;
						single_vt = vt;
					}
					ExprPtr eq = make_binary(BOP_EQ, tag_e, make_bv(0, (uint64_t)matched_tag, 32, false, cpos), Type::make_bool(), false, cpos);
					cond = cond ? make_binary(BOP_OR, cond, eq, Type::make_bool(), false, cpos) : eq;
				}
			}
			if (!cond) cond = make_bool(false, cpos);

			std::vector<StmtPtr> case_body;
			bool had_const = !bind_name.empty() && ctx->local_const_bindings.count(bind_name) > 0;
			ExprPtr prev_const = had_const ? ctx->local_const_bindings[bind_name] : nullptr;
			if (!bind_name.empty()) {
				std::string bvar = fresh_tmp(bind_name);
				if (single_tag >= 0 && single_vt.kind != TY_UNIT) {
					ctx->local_vars[bvar] = single_vt;
					ctx->local_const_bindings[bind_name] = make_var(bvar, single_vt, cpos);
					case_body.push_back(make_assign_stmt(bvar, single_vt, make_union_get(u_expr, single_tag, single_vt, cpos), cpos));
					if (is_shared_nil && single_vt.kind == TY_UNION) {
						const UnionDef *inner_ud = prog->find_union(single_vt.name);
						if (inner_ud && !inner_ud->variants.empty() && inner_ud->variants[0].kind == TY_UNIT) {
							ExprPtr inner_tag = make_union_tag(make_var(bvar, single_vt, cpos), cpos);
							case_body.push_back(make_assume_stmt(make_binary(BOP_NE, inner_tag, make_bv(0, 0, 32, false, cpos), Type::make_bool(), false, cpos), cpos));
						}
					}
				} else {
					ctx->local_vars[bvar] = ut;
					ctx->local_const_bindings[bind_name] = make_var(bvar, ut, cpos);
					case_body.push_back(make_assign_stmt(bvar, ut, u_expr, cpos));
				}
			}
			lower_stmt_slice(ctx, cc->CaseClause.stmts, 0, &case_body);
			case_alias_maps.push_back(ctx->ptr_aliases);
			if (!bind_name.empty()) {
				if (had_const) ctx->local_const_bindings[bind_name] = prev_const;
				else ctx->local_const_bindings.erase(bind_name);
			}

			std::vector<StmtPtr> wrapped;
			wrapped.push_back(make_branch_stmt(cond, case_body, current_else, cpos));
			current_else = std::move(wrapped);
		}

		ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, case_alias_maps);
		for (size_t i = 0; i < current_else.size(); i++) {
			out->push_back(current_else[i]);
		}
	}

	void extract_loop_clauses(FuncCtx *ctx, ::Ast *loop_node, std::vector<ExprPtr> *invs, std::vector<ExprPtr> *decs, bool *loop_wrapping) {
		::VerifyClauseList *cl = ::verify_get_ast_clauses(loop_node);
		if (cl == nullptr) return;
		if (cl->is_wrapping) *loop_wrapping = true;
		bool prev = ctx->in_contract;
		ctx->in_contract = true;
		std::vector<StmtPtr> dummy;
		for (isize i = 0; i < cl->items.count; i++) {
			const ::VerifyClause &item = cl->items[i];
			if (item.kind == ::VerifyClause_Inv && item.expr != nullptr) {
				ExprPtr e = lower_expr(ctx, item.expr, nullptr, &dummy);
				if (e) invs->push_back(e);
			} else if (item.kind == ::VerifyClause_Decreases && item.expr != nullptr) {
				ExprPtr e = lower_expr(ctx, item.expr, nullptr, &dummy);
				if (e) decs->push_back(e);
			}
		}
		ctx->in_contract = prev;
	}

	void lower_for_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstForStmt &fs = node->ForStmt;

		if (fs.init != nullptr) {
			lower_stmt(ctx, fs.init, out);
		}

		bool prev_wrap = ctx->is_wrapping;
		std::vector<ExprPtr> invs;
		std::vector<ExprPtr> decs;
		bool loop_wrap = prev_wrap;
		extract_loop_clauses(ctx, node, &invs, &decs, &loop_wrap);
		ctx->is_wrapping = loop_wrap;

		std::string lbl = extract_label_name(fs.label);
		ControlScan scan;
		scan_control_rec(fs.body, lbl, true, false, false, &scan);

		ControlTarget ct;
		ct.label = lbl;
		ct.is_loop = true;
		ct.has_break = scan.has_break;
		ct.has_cont = scan.has_continue;
		ct.defer_depth = ctx->defer_scopes.size();
		if (ct.has_break) {
			ct.break_flag = fresh_tmp("brk");
			ctx->local_vars[ct.break_flag] = Type::make_bool();
			out->push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(false, pos), pos));
		}
		if (ct.has_cont) {
			ct.cont_flag = fresh_tmp("cont");
			ctx->local_vars[ct.cont_flag] = Type::make_bool();
		}

		ExprPtr loop_cond;
		std::vector<StmtPtr> cond_checks;
		bool cond_in_body = false;
		if (fs.cond != nullptr) {
			std::vector<StmtPtr> c_stmts;
			ExprPtr c_val = lower_expr(ctx, fs.cond, nullptr, &c_stmts);
			if (c_stmts.empty()) {
				loop_cond = c_val;
			} else if (stmts_only_asserts(c_stmts)) {
				bool prev_c = ctx->in_contract;
				ctx->in_contract = true;
				std::vector<StmtPtr> dummy;
				loop_cond = lower_expr(ctx, fs.cond, nullptr, &dummy);
				ctx->in_contract = prev_c;
				cond_checks = std::move(c_stmts);
				for (size_t i = 0; i < cond_checks.size(); i++) {
					out->push_back(cond_checks[i]);
				}
			} else {
				cond_in_body = true;
				if (!ct.has_break) {
					ct.has_break = true;
					ct.break_flag = fresh_tmp("brk");
					ctx->local_vars[ct.break_flag] = Type::make_bool();
					out->push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(false, pos), pos));
				}
				loop_cond = make_bool(true, pos);
			}
		} else {
			loop_cond = make_bool(true, pos);
		}

		if (ct.has_break) {
			ExprPtr not_brk = make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos);
			loop_cond = (fs.cond != nullptr && !cond_in_body)
				? make_binary(BOP_AND, not_brk, loop_cond, Type::make_bool(), false, pos)
				: not_brk;
		}

		StmtPtr loop_s = std::make_shared<Stmt>();
		loop_s->kind = ST_LOOP;
		loop_s->pos = pos;
		loop_s->expr = loop_cond;
		loop_s->invariants = std::move(invs);
		loop_s->decreases = std::move(decs);
		if (ct.has_break) {
			loop_s->break_var = ct.break_flag;
		}

		ctx->control_stack.push_back(ct);
		bool prev_emitted = ctx->emitted_branch_flag;
		ctx->emitted_branch_flag = false;
		std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
		invalidate_loop_reassigned_aliases(ctx, fs.body, fs.post);
		std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;

		if (ct.has_cont) {
			loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
		}

		if (cond_in_body && fs.cond != nullptr) {
			ExprPtr c_iter = lower_expr(ctx, fs.cond, nullptr, &loop_s->body);
			std::vector<StmtPtr> iter_body;
			lower_stmt(ctx, fs.body, &iter_body);
			if (fs.post != nullptr) {
				std::vector<StmtPtr> post_stmts;
				ctx->emitted_branch_flag = false;
				lower_stmt(ctx, fs.post, &post_stmts);
				ExprPtr not_brk = make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos);
				iter_body.push_back(make_branch_stmt(not_brk, post_stmts, std::vector<StmtPtr>(), pos));
			}
			std::vector<StmtPtr> exit_body;
			exit_body.push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(true, pos), pos));
			loop_s->body.push_back(make_branch_stmt(c_iter, iter_body, exit_body, pos));
		} else {
			lower_stmt(ctx, fs.body, &loop_s->body);

			if (fs.post != nullptr) {
				std::vector<StmtPtr> post_stmts;
				ctx->emitted_branch_flag = false;
				lower_stmt(ctx, fs.post, &post_stmts);
				if (ct.has_break) {
					ExprPtr not_brk = make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos);
					loop_s->body.push_back(make_branch_stmt(not_brk, post_stmts, std::vector<StmtPtr>(), pos));
				} else {
					for (size_t i = 0; i < post_stmts.size(); i++) {
						loop_s->body.push_back(post_stmts[i]);
					}
				}
			}

			if (!cond_checks.empty()) {
				if (ct.has_break) {
					ExprPtr not_brk = make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos);
					loop_s->body.push_back(make_branch_stmt(not_brk, cond_checks, std::vector<StmtPtr>(), pos));
				} else {
					for (size_t i = 0; i < cond_checks.size(); i++) {
						loop_s->body.push_back(cond_checks[i]);
					}
				}
			}
		}

		{
			std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
			loop_branches.push_back(saved_aliases);
			loop_branches.push_back(ctx->ptr_aliases);
			ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
		}
		ctx->control_stack.pop_back();
		ctx->emitted_branch_flag = prev_emitted;
		ctx->is_wrapping = prev_wrap;

		std::unordered_set<std::string> seen;
		collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
		out->push_back(loop_s);
	}

	void lower_range_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstRangeStmt &rs = node->RangeStmt;
		if (rs.init != nullptr) {
			lower_stmt(ctx, rs.init, out);
		}

		::Ast *rexpr = ::unparen_expr(rs.expr);
		bool is_int_range = (rexpr != nullptr && rexpr->kind == ::Ast_BinaryExpr &&
		                     (rexpr->BinaryExpr.op.kind == ::Token_RangeHalf || rexpr->BinaryExpr.op.kind == ::Token_RangeFull));

		std::string lbl = extract_label_name(rs.label);
		ControlScan scan;
		scan_control_rec(rs.body, lbl, true, false, false, &scan);

		ControlTarget ct;
		ct.label = lbl;
		ct.is_loop = true;
		ct.has_break = scan.has_break;
		ct.has_cont = scan.has_continue;
		ct.defer_depth = ctx->defer_scopes.size();
		if (ct.has_break) {
			ct.break_flag = fresh_tmp("brk");
			ctx->local_vars[ct.break_flag] = Type::make_bool();
			out->push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(false, pos), pos));
		}
		if (ct.has_cont) {
			ct.cont_flag = fresh_tmp("cont");
			ctx->local_vars[ct.cont_flag] = Type::make_bool();
		}

		bool prev_wrap = ctx->is_wrapping;

		auto extract_range_val = [](::Ast *v, bool *is_ref_out) -> std::string {
			if (is_ref_out) *is_ref_out = false;
			if (v == nullptr) return std::string();
			::Ast *u = ::unparen_expr(v);
			if (u != nullptr && u->kind == ::Ast_UnaryExpr && u->UnaryExpr.op.kind == ::Token_And) {
				if (is_ref_out) *is_ref_out = true;
				u = ::unparen_expr(u->UnaryExpr.expr);
			}
			if (u == nullptr || ::is_blank_ident(u) || u->kind != ::Ast_Ident) return std::string();
			return odin_str(u->Ident.token.string);
		};

		if (rexpr != nullptr && rexpr->kind == ::Ast_CallExpr) {
			::Type *call_ot = ::type_of_expr(rexpr);
			if (call_ot != nullptr && call_ot->kind == ::Type_Tuple && call_ot->Tuple.variables.count >= 2 &&
			    ::is_type_boolean(call_ot->Tuple.variables[call_ot->Tuple.variables.count - 1]->type)) {
				isize nret = call_ot->Tuple.variables.count;
				std::vector<std::string> iter_names((size_t)nret);
				std::vector<Type> iter_types((size_t)nret);
				for (isize i = 0; i < nret - 1; i++) {
					iter_types[(size_t)i] = lower_type(call_ot->Tuple.variables[i]->type, pos);
					std::string vn = (i < rs.vals.count) ? extract_range_val(rs.vals[i], nullptr) : std::string();
					iter_names[(size_t)i] = vn.empty() ? fresh_tmp("it_v") : vn;
					ctx->local_vars[iter_names[(size_t)i]] = iter_types[(size_t)i];
				}
				iter_types[(size_t)(nret - 1)] = Type::make_bool();
				iter_names[(size_t)(nret - 1)] = fresh_tmp("it_ok");
				ctx->local_vars[iter_names[(size_t)(nret - 1)]] = Type::make_bool();

				std::vector<ExprPtr> invs;
				std::vector<ExprPtr> decs;
				bool loop_wrap = prev_wrap;
				extract_loop_clauses(ctx, node, &invs, &decs, &loop_wrap);
				ctx->is_wrapping = loop_wrap;

				lower_multi_return_call(ctx, rexpr, iter_names, iter_types, out);
				ExprPtr ok_var = make_var(iter_names[(size_t)(nret - 1)], Type::make_bool(), pos);
				ExprPtr cond = ok_var;
				if (ct.has_break) {
					cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), cond, Type::make_bool(), false, pos);
				}

				StmtPtr loop_s = std::make_shared<Stmt>();
				loop_s->kind = ST_LOOP;
				loop_s->pos = pos;
				loop_s->expr = cond;
				loop_s->invariants = std::move(invs);
				loop_s->decreases = std::move(decs);
				if (ct.has_break) loop_s->break_var = ct.break_flag;

				ctx->control_stack.push_back(ct);
				bool prev_emitted = ctx->emitted_branch_flag;
				ctx->emitted_branch_flag = false;
				std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
				invalidate_loop_reassigned_aliases(ctx, rs.body, nullptr);
				std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;

				if (ct.has_cont) {
					loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
				}
				lower_stmt(ctx, rs.body, &loop_s->body);

				std::vector<StmtPtr> next_stmts;
				lower_multi_return_call(ctx, rexpr, iter_names, iter_types, &next_stmts);
				if (ct.has_break) {
					loop_s->body.push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), next_stmts, std::vector<StmtPtr>(), pos));
				} else {
					for (size_t i = 0; i < next_stmts.size(); i++) loop_s->body.push_back(next_stmts[i]);
				}

				{
					std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
					loop_branches.push_back(saved_aliases);
					loop_branches.push_back(ctx->ptr_aliases);
					ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
				}
				ctx->control_stack.pop_back();
				ctx->emitted_branch_flag = prev_emitted;
				ctx->is_wrapping = prev_wrap;

				std::unordered_set<std::string> seen;
				collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
				out->push_back(loop_s);
				return;
			}
		}

		if (rexpr != nullptr && rexpr->tav.mode == ::Addressing_Type && rexpr->tav.type != nullptr) {
			::Type *ebt = ::base_type(rexpr->tav.type);
			if (ebt != nullptr && ebt->kind == ::Type_Enum) {
				Type ev_type = lower_type(rexpr->tav.type, pos);
				const EnumDef *edef = prog->find_enum(ev_type.name);
				std::string iv_name = (rs.vals.count >= 1 && !::is_blank_ident(rs.vals[0]))
					? odin_str(rs.vals[0]->Ident.token.string)
					: fresh_tmp("ev");
				ctx->local_vars[iv_name] = ev_type;
				std::string idx_name;
				if (rs.vals.count >= 2 && !::is_blank_ident(rs.vals[1])) {
					idx_name = odin_str(rs.vals[1]->Ident.token.string);
					ctx->local_vars[idx_name] = Type::make_bv(target_int_bits(), true);
				}
				int64_t nvars = (edef != nullptr) ? (int64_t)edef->variants.size() : 0;
				std::string ci_name = fresh_tmp("eidx");
				Type ci_type = Type::make_bv(64, true);
				ctx->local_vars[ci_name] = ci_type;
				std::vector<ExprPtr> invs;
				std::vector<ExprPtr> decs;
				bool loop_wrap = prev_wrap;
				extract_loop_clauses(ctx, node, &invs, &decs, &loop_wrap);
				ctx->is_wrapping = loop_wrap;
				out->push_back(make_assign_stmt(ci_name, ci_type, make_bv(0, 0, 64, true, pos), pos));
				ExprPtr ci_var = make_var(ci_name, ci_type, pos);
				ExprPtr lim_e = make_bv(0, (uint64_t)nvars, 64, true, pos);
				ExprPtr cond = make_binary(BOP_SLT, ci_var, lim_e, Type::make_bool(), false, pos);
				if (ct.has_break) {
					cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), cond, Type::make_bool(), false, pos);
				}
				StmtPtr loop_s = std::make_shared<Stmt>();
				loop_s->kind = ST_LOOP;
				loop_s->pos = pos;
				loop_s->expr = cond;
				loop_s->invariants.push_back(make_binary(BOP_AND, make_binary(BOP_SGE, ci_var, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos), make_binary(BOP_SLE, ci_var, lim_e, Type::make_bool(), false, pos), Type::make_bool(), false, pos));
				for (size_t i = 0; i < invs.size(); i++) loop_s->invariants.push_back(invs[i]);
				loop_s->decreases = std::move(decs);
				if (ct.has_break) loop_s->break_var = ct.break_flag;
				ctx->control_stack.push_back(ct);
				bool prev_emitted = ctx->emitted_branch_flag;
				ctx->emitted_branch_flag = false;
				std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
				invalidate_loop_reassigned_aliases(ctx, rs.body, nullptr);
				std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;
				if (ct.has_cont) loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
				loop_s->body.push_back(make_havoc_stmt(iv_name, ev_type, pos));
				if (edef && !edef->variants.empty()) {
					ExprPtr disj;
					ExprPtr iv_var = make_var(iv_name, ev_type, pos);
					for (size_t vi = 0; vi < edef->variants.size(); vi++) {
						ExprPtr eq = make_binary(BOP_EQ, iv_var, make_enum_lit(ev_type, U128(0, (uint64_t)edef->variants[vi].value), pos), Type::make_bool(), false, pos);
						disj = disj ? make_binary(BOP_OR, disj, eq, Type::make_bool(), false, pos) : eq;
					}
					if (disj) loop_s->body.push_back(make_assume_stmt(disj, pos));
				}
				if (!idx_name.empty()) {
					loop_s->body.push_back(make_assign_stmt(idx_name, Type::make_bv(target_int_bits(), true), coerce_to_type(ci_var, Type::make_bv(target_int_bits(), true), pos), pos));
				}
				lower_stmt(ctx, rs.body, &loop_s->body);
				std::vector<StmtPtr> step_stmts;
				step_stmts.push_back(make_assign_stmt(ci_name, ci_type, make_binary(BOP_ADD, ci_var, make_bv(0, 1, 64, true, pos), ci_type, true, pos), pos));
				if (ct.has_break) {
					loop_s->body.push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), step_stmts, std::vector<StmtPtr>(), pos));
				} else {
					loop_s->body.push_back(step_stmts[0]);
				}
				{
					std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
					loop_branches.push_back(saved_aliases);
					loop_branches.push_back(ctx->ptr_aliases);
					ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
				}
				ctx->control_stack.pop_back();
				ctx->emitted_branch_flag = prev_emitted;
				ctx->is_wrapping = prev_wrap;
				std::unordered_set<std::string> seen;
				collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
				out->push_back(loop_s);
				return;
			}
		}

		if (is_int_range) {
			bool inclusive = (rexpr->BinaryExpr.op.kind == ::Token_RangeFull);
			std::string iv_name = (rs.vals.count >= 1 && !::is_blank_ident(rs.vals[0]))
				? odin_str(rs.vals[0]->Ident.token.string)
				: fresh_tmp("iter");
			Type iv_type = Type::make_bv(target_int_bits(), true);
			if (rs.vals.count >= 1 && !::is_blank_ident(rs.vals[0])) {
				::Entity *ve = ::entity_of_node(rs.vals[0]);
				if (ve != nullptr && ve->type != nullptr) {
					iv_type = lower_type(ve->type, pos);
				}
			}
			ctx->local_vars[iv_name] = iv_type;

			std::string idx_name;
			if (rs.vals.count >= 2 && !::is_blank_ident(rs.vals[1])) {
				idx_name = odin_str(rs.vals[1]->Ident.token.string);
				ctx->local_vars[idx_name] = Type::make_bv(target_int_bits(), true);
			}

			ExprPtr lo = coerce_to_type(lower_expr(ctx, rexpr->BinaryExpr.left, &iv_type, out), iv_type, pos);
			ExprPtr hi = coerce_to_type(lower_expr(ctx, rexpr->BinaryExpr.right, &iv_type, out), iv_type, pos);
			if (lo->kind != EX_VAR && lo->kind != EX_BV_LIT && lo->kind != EX_INT_LIT) {
				std::string ltmp = fresh_tmp("lo");
				ctx->local_vars[ltmp] = iv_type;
				out->push_back(make_assign_stmt(ltmp, iv_type, lo, pos));
				lo = make_var(ltmp, iv_type, pos);
			}
			if (hi->kind != EX_VAR && hi->kind != EX_BV_LIT && hi->kind != EX_INT_LIT) {
				std::string htmp = fresh_tmp("hi");
				ctx->local_vars[htmp] = iv_type;
				out->push_back(make_assign_stmt(htmp, iv_type, hi, pos));
				hi = make_var(htmp, iv_type, pos);
			}

			std::vector<ExprPtr> invs;
			std::vector<ExprPtr> decs;
			bool loop_wrap = prev_wrap;
			extract_loop_clauses(ctx, node, &invs, &decs, &loop_wrap);
			ctx->is_wrapping = loop_wrap;

			ExprPtr iv_var = make_var(iv_name, iv_type, pos);
			bool is_s = bv_signed_of(iv_type);
			ExprPtr one = make_bv(0, 1, bv_width_of(iv_type), is_s, pos);

			if (rs.reverse) {
				BinaryOp has_op = inclusive ? (is_s ? BOP_SLE : BOP_ULE) : (is_s ? BOP_SLT : BOP_ULT);
				ExprPtr has_elems = make_binary(has_op, lo, hi, Type::make_bool(), false, pos);
				std::string done_name = fresh_tmp("rdone");
				ctx->local_vars[done_name] = Type::make_bool();
				ExprPtr done_var = make_var(done_name, Type::make_bool(), pos);

				std::vector<StmtPtr> rev_block;
				ExprPtr start_iv = inclusive ? hi : make_binary(BOP_SUB, hi, one, iv_type, true, pos);
				rev_block.push_back(make_assign_stmt(iv_name, iv_type, start_iv, pos));
				rev_block.push_back(make_assign_stmt(done_name, Type::make_bool(), make_bool(false, pos), pos));
				if (!idx_name.empty()) {
					rev_block.push_back(make_assign_stmt(idx_name, Type::make_bv(target_int_bits(), true), make_bv(0, 0, target_int_bits(), true, pos), pos));
				}

				ExprPtr cond = make_unary(UOP_NOT, done_var, Type::make_bool(), pos);
				if (ct.has_break) {
					cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), cond, Type::make_bool(), false, pos);
				}

				StmtPtr loop_s = std::make_shared<Stmt>();
				loop_s->kind = ST_LOOP;
				loop_s->pos = pos;
				loop_s->expr = cond;
				ExprPtr ge_lo = make_binary(is_s ? BOP_SGE : BOP_UGE, iv_var, lo, Type::make_bool(), false, pos);
				ExprPtr le_hi = make_binary(inclusive ? (is_s ? BOP_SLE : BOP_ULE) : (is_s ? BOP_SLT : BOP_ULT), iv_var, hi, Type::make_bool(), false, pos);
				loop_s->invariants.push_back(make_binary(BOP_AND, ge_lo, le_hi, Type::make_bool(), false, pos));
				for (size_t i = 0; i < invs.size(); i++) loop_s->invariants.push_back(invs[i]);
				loop_s->decreases = std::move(decs);
				if (ct.has_break) loop_s->break_var = ct.break_flag;

				ctx->control_stack.push_back(ct);
				bool prev_emitted = ctx->emitted_branch_flag;
				ctx->emitted_branch_flag = false;
				std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
				invalidate_loop_reassigned_aliases(ctx, rs.body, nullptr);
				std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;

				if (ct.has_cont) {
					loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
				}
				lower_stmt(ctx, rs.body, &loop_s->body);

				std::vector<StmtPtr> at_lo;
				at_lo.push_back(make_assign_stmt(done_name, Type::make_bool(), make_bool(true, pos), pos));
				std::vector<StmtPtr> dec_iv;
				dec_iv.push_back(make_assign_stmt(iv_name, iv_type, make_binary(BOP_SUB, iv_var, one, iv_type, true, pos), pos));
				if (!idx_name.empty()) {
					Type it = Type::make_bv(target_int_bits(), true);
					dec_iv.push_back(make_assign_stmt(idx_name, it, make_binary(BOP_ADD, make_var(idx_name, it, pos), make_bv(0, 1, target_int_bits(), true, pos), it, true, pos), pos));
				}
				StmtPtr step_br = make_branch_stmt(make_binary(BOP_EQ, iv_var, lo, Type::make_bool(), false, pos), at_lo, dec_iv, pos);
				if (ct.has_break) {
					std::vector<StmtPtr> wrap_step = {step_br};
					loop_s->body.push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), wrap_step, std::vector<StmtPtr>(), pos));
				} else {
					loop_s->body.push_back(step_br);
				}

				{
					std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
					loop_branches.push_back(saved_aliases);
					loop_branches.push_back(ctx->ptr_aliases);
					ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
				}
				ctx->control_stack.pop_back();
				ctx->emitted_branch_flag = prev_emitted;
				ctx->is_wrapping = prev_wrap;

				std::unordered_set<std::string> seen;
				collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
				rev_block.push_back(loop_s);
				out->push_back(make_branch_stmt(has_elems, rev_block, std::vector<StmtPtr>(), pos));
				return;
			}

			out->push_back(make_assign_stmt(iv_name, iv_type, lo, pos));
			if (!idx_name.empty()) {
				out->push_back(make_assign_stmt(idx_name, Type::make_bv(target_int_bits(), true), make_bv(0, 0, target_int_bits(), true, pos), pos));
			}

			BinaryOp cmp_op = inclusive ? (is_s ? BOP_SLE : BOP_ULE) : (is_s ? BOP_SLT : BOP_ULT);
			ExprPtr cond = make_binary(cmp_op, iv_var, hi, Type::make_bool(), false, pos);
			if (ct.has_break) {
				cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), cond, Type::make_bool(), false, pos);
			}

			StmtPtr loop_s = std::make_shared<Stmt>();
			loop_s->kind = ST_LOOP;
			loop_s->pos = pos;
			loop_s->expr = cond;
			loop_s->invariants = std::move(invs);
			loop_s->decreases = std::move(decs);
			if (ct.has_break) {
				loop_s->break_var = ct.break_flag;
			}

			ctx->control_stack.push_back(ct);
			bool prev_emitted = ctx->emitted_branch_flag;
			ctx->emitted_branch_flag = false;
			std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
			invalidate_loop_reassigned_aliases(ctx, rs.body, nullptr);
			std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;

			if (ct.has_cont) {
				loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
			}
			lower_stmt(ctx, rs.body, &loop_s->body);

			std::vector<StmtPtr> step_stmts;
			step_stmts.push_back(make_assign_stmt(iv_name, iv_type, make_binary(BOP_ADD, iv_var, one, iv_type, true, pos), pos));
			if (!idx_name.empty()) {
				Type it = Type::make_bv(target_int_bits(), true);
				step_stmts.push_back(make_assign_stmt(idx_name, it, make_binary(BOP_ADD, make_var(idx_name, it, pos), make_bv(0, 1, target_int_bits(), true, pos), it, true, pos), pos));
			}
			if (ct.has_break) {
				loop_s->body.push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), step_stmts, std::vector<StmtPtr>(), pos));
			} else {
				for (size_t i = 0; i < step_stmts.size(); i++) {
					loop_s->body.push_back(step_stmts[i]);
				}
			}

			{
				std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
				loop_branches.push_back(saved_aliases);
				loop_branches.push_back(ctx->ptr_aliases);
				ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
			}
			ctx->control_stack.pop_back();
			ctx->emitted_branch_flag = prev_emitted;
			ctx->is_wrapping = prev_wrap;

			std::unordered_set<std::string> seen;
			collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
			out->push_back(loop_s);
			return;
		}

		ExprPtr coll = lower_expr(ctx, rs.expr, nullptr, out);
		const Type &ct_coll = unwrap_ref(coll->type);
		if (ct_coll.kind == TY_MAP && ct_coll.key && ct_coll.elem) {
			if (coll->kind != EX_VAR) {
				std::string cname = fresh_tmp("mcoll");
				ctx->local_vars[cname] = ct_coll;
				out->push_back(make_assign_stmt(cname, ct_coll, coll, pos));
				coll = make_var(cname, ct_coll, pos);
			}
			std::string k_name = (rs.vals.count >= 1) ? extract_range_val(rs.vals[0], nullptr) : std::string();
			if (k_name.empty()) k_name = fresh_tmp("mk");
			ctx->local_vars[k_name] = *ct_coll.key;
			bool v_is_ref = false;
			std::string v_name = (rs.vals.count >= 2) ? extract_range_val(rs.vals[1], &v_is_ref) : std::string();
			if (!v_name.empty()) {
				ctx->local_vars[v_name] = *ct_coll.elem;
			}
			std::string ci_name = fresh_tmp("midx");
			Type ci_type = Type::make_bv(64, true);
			ctx->local_vars[ci_name] = ci_type;
			std::vector<ExprPtr> invs;
			std::vector<ExprPtr> decs;
			bool loop_wrap = prev_wrap;
			extract_loop_clauses(ctx, node, &invs, &decs, &loop_wrap);
			ctx->is_wrapping = loop_wrap;
			ExprPtr mlen = make_map_len(coll, pos);
			ExprPtr ci_var = make_var(ci_name, ci_type, pos);
			out->push_back(make_assign_stmt(ci_name, ci_type, make_bv(0, 0, 64, true, pos), pos));
			ExprPtr cond = make_binary(BOP_SLT, ci_var, mlen, Type::make_bool(), false, pos);
			if (ct.has_break) {
				cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), cond, Type::make_bool(), false, pos);
			}
			StmtPtr loop_s = std::make_shared<Stmt>();
			loop_s->kind = ST_LOOP;
			loop_s->pos = pos;
			loop_s->expr = cond;
			loop_s->invariants.push_back(make_binary(BOP_AND, make_binary(BOP_SGE, ci_var, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos), make_binary(BOP_SLE, ci_var, mlen, Type::make_bool(), false, pos), Type::make_bool(), false, pos));
			for (size_t i = 0; i < invs.size(); i++) loop_s->invariants.push_back(invs[i]);
			loop_s->decreases = std::move(decs);
			if (ct.has_break) loop_s->break_var = ct.break_flag;
			ctx->control_stack.push_back(ct);
			bool prev_emitted = ctx->emitted_branch_flag;
			ctx->emitted_branch_flag = false;
			std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
			invalidate_loop_reassigned_aliases(ctx, rs.body, nullptr);
			std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;
			if (ct.has_cont) loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
			loop_s->body.push_back(make_havoc_stmt(k_name, *ct_coll.key, pos));
			ExprPtr k_var = make_var(k_name, *ct_coll.key, pos);
			loop_s->body.push_back(make_assume_stmt(make_map_has(coll, k_var, pos), pos));
			if (!v_name.empty()) {
				loop_s->body.push_back(make_assign_stmt(v_name, *ct_coll.elem, make_map_get(coll, k_var, *ct_coll.elem, pos), pos));
			}
			lower_stmt(ctx, rs.body, &loop_s->body);
			std::vector<StmtPtr> step_stmts;
			step_stmts.push_back(make_assign_stmt(ci_name, ci_type, make_binary(BOP_ADD, ci_var, make_bv(0, 1, 64, true, pos), ci_type, true, pos), pos));
			if (ct.has_break) {
				loop_s->body.push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), step_stmts, std::vector<StmtPtr>(), pos));
			} else {
				loop_s->body.push_back(step_stmts[0]);
			}
			{
				std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
				loop_branches.push_back(saved_aliases);
				loop_branches.push_back(ctx->ptr_aliases);
				ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
			}
			ctx->control_stack.pop_back();
			ctx->emitted_branch_flag = prev_emitted;
			ctx->is_wrapping = prev_wrap;
			std::unordered_set<std::string> seen;
			collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
			out->push_back(loop_s);
			return;
		}
		if (ct_coll.kind == TY_BIT_SET) {
			if (coll->kind != EX_VAR) {
				std::string cname = fresh_tmp("bscoll");
				ctx->local_vars[cname] = ct_coll;
				out->push_back(make_assign_stmt(cname, ct_coll, coll, pos));
				coll = make_var(cname, ct_coll, pos);
			}
			Type elem_t = Type::make_bv(64, true);
			std::string elem_name = (rs.vals.count >= 1 && !::is_blank_ident(rs.vals[0]))
				? odin_str(rs.vals[0]->Ident.token.string) : fresh_tmp("bse");
			if (rs.vals.count >= 1 && !::is_blank_ident(rs.vals[0])) {
				::Entity *ve = ::entity_of_node(rs.vals[0]);
				if (ve != nullptr && ve->type != nullptr) elem_t = lower_type(ve->type, pos);
			}
			ctx->local_vars[elem_name] = elem_t;
			std::string ci_name = fresh_tmp("bsi");
			Type ci_type = Type::make_bv(64, true);
			ctx->local_vars[ci_name] = ci_type;
			std::vector<ExprPtr> invs;
			std::vector<ExprPtr> decs;
			bool loop_wrap = prev_wrap;
			extract_loop_clauses(ctx, node, &invs, &decs, &loop_wrap);
			ctx->is_wrapping = loop_wrap;
			ExprPtr lo_e = make_bv(0, (uint64_t)ct_coll.bit_set_lo, 64, true, pos);
			ExprPtr hi_e = make_bv(0, (uint64_t)ct_coll.bit_set_hi, 64, true, pos);
			ExprPtr ci_var = make_var(ci_name, ci_type, pos);
			out->push_back(make_assign_stmt(ci_name, ci_type, rs.reverse ? hi_e : lo_e, pos));
			ExprPtr cond = rs.reverse
				? make_binary(BOP_SGE, ci_var, lo_e, Type::make_bool(), false, pos)
				: make_binary(BOP_SLE, ci_var, hi_e, Type::make_bool(), false, pos);
			if (ct.has_break) {
				cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), cond, Type::make_bool(), false, pos);
			}
			StmtPtr loop_s = std::make_shared<Stmt>();
			loop_s->kind = ST_LOOP;
			loop_s->pos = pos;
			loop_s->expr = cond;
			if (rs.reverse) {
				loop_s->invariants.push_back(make_binary(BOP_AND, make_binary(BOP_SGE, ci_var, make_bv(0, (uint64_t)(ct_coll.bit_set_lo - 1), 64, true, pos), Type::make_bool(), false, pos), make_binary(BOP_SLE, ci_var, hi_e, Type::make_bool(), false, pos), Type::make_bool(), false, pos));
			} else {
				loop_s->invariants.push_back(make_binary(BOP_AND, make_binary(BOP_SGE, ci_var, lo_e, Type::make_bool(), false, pos), make_binary(BOP_SLE, ci_var, make_bv(0, (uint64_t)(ct_coll.bit_set_hi + 1), 64, true, pos), Type::make_bool(), false, pos), Type::make_bool(), false, pos));
			}
			for (size_t i = 0; i < invs.size(); i++) loop_s->invariants.push_back(invs[i]);
			loop_s->decreases = std::move(decs);
			if (ct.has_break) loop_s->break_var = ct.break_flag;
			ctx->control_stack.push_back(ct);
			bool prev_emitted = ctx->emitted_branch_flag;
			ctx->emitted_branch_flag = false;
			std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
			invalidate_loop_reassigned_aliases(ctx, rs.body, nullptr);
			std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;
			if (ct.has_cont) loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
			ExprPtr elem_val = coerce_to_type(ci_var, elem_t, pos);
			std::vector<StmtPtr> in_body;
			in_body.push_back(make_assign_stmt(elem_name, elem_t, elem_val, pos));
			lower_stmt(ctx, rs.body, &in_body);
			loop_s->body.push_back(make_branch_stmt(make_bitset_in(elem_val, coll, pos), in_body, std::vector<StmtPtr>(), pos));
			std::vector<StmtPtr> step_stmts;
			ExprPtr bs_step = rs.reverse
				? make_binary(BOP_SUB, ci_var, make_bv(0, 1, 64, true, pos), ci_type, true, pos)
				: make_binary(BOP_ADD, ci_var, make_bv(0, 1, 64, true, pos), ci_type, true, pos);
			step_stmts.push_back(make_assign_stmt(ci_name, ci_type, bs_step, pos));
			if (ct.has_break) {
				loop_s->body.push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), step_stmts, std::vector<StmtPtr>(), pos));
			} else {
				loop_s->body.push_back(step_stmts[0]);
			}
			{
				std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
				loop_branches.push_back(saved_aliases);
				loop_branches.push_back(ctx->ptr_aliases);
				ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
			}
			ctx->control_stack.pop_back();
			ctx->emitted_branch_flag = prev_emitted;
			ctx->is_wrapping = prev_wrap;
			std::unordered_set<std::string> seen;
			collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
			out->push_back(loop_s);
			return;
		}
		if (ct_coll.kind != TY_SLICE && ct_coll.kind != TY_DYN_ARRAY && ct_coll.kind != TY_FIXED_ARRAY) {
			report_error(pos, "unsupported range expression type in for-in loop: " + type_to_string(ct_coll));
			ctx->is_wrapping = prev_wrap;
			return;
		}
		if (coll->kind != EX_VAR) {
			std::string cname = fresh_tmp("coll");
			ctx->local_vars[cname] = ct_coll;
			out->push_back(make_assign_stmt(cname, ct_coll, coll, pos));
			coll = make_var(cname, ct_coll, pos);
		}

		Type idx_type = Type::make_bv(64, true);
		std::string idx_name = (rs.vals.count >= 2) ? extract_range_val(rs.vals[1], nullptr) : std::string();
		if (idx_name.empty()) idx_name = fresh_tmp("idx");
		ctx->local_vars[idx_name] = idx_type;

		bool elem_is_ref = false;
		std::string elem_name = (rs.vals.count >= 1) ? extract_range_val(rs.vals[0], &elem_is_ref) : std::string();
		Type elem_type = ct_coll.elem ? *ct_coll.elem : Type::make_unit();
		if (!elem_name.empty()) {
			ctx->local_vars[elem_name] = elem_type;
		}
		std::string coll_root_var;
		Type coll_root_type;
		std::vector<LValueStep> coll_lv_steps;
		ExprPtr coll_lv_read;
		bool coll_can_writeback = false;
		if (elem_is_ref && !elem_name.empty()) {
			bool prev_sup = suppress_errors;
			suppress_errors = true;
			coll_can_writeback = decompose_lvalue(ctx, rs.expr, &coll_root_var, &coll_root_type, &coll_lv_steps, &coll_lv_read, out, false);
			suppress_errors = prev_sup;
		}

		std::vector<ExprPtr> invs;
		std::vector<ExprPtr> decs;
		bool loop_wrap = prev_wrap;
		extract_loop_clauses(ctx, node, &invs, &decs, &loop_wrap);
		ctx->is_wrapping = loop_wrap;

		ExprPtr len_e = (ct_coll.kind == TY_FIXED_ARRAY)
			? make_bv(0, ct_coll.array_len, 64, true, pos)
			: make_slice_len(coll, pos);
		ExprPtr idx_var = make_var(idx_name, idx_type, pos);

		ExprPtr init_idx = rs.reverse
			? make_binary(BOP_SUB, len_e, make_bv(0, 1, 64, true, pos), idx_type, true, pos)
			: make_bv(0, 0, 64, true, pos);
		out->push_back(make_assign_stmt(idx_name, idx_type, init_idx, pos));

		ExprPtr cond = rs.reverse
			? make_binary(BOP_SGE, idx_var, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos)
			: make_binary(BOP_SLT, idx_var, len_e, Type::make_bool(), false, pos);
		if (ct.has_break) {
			cond = make_binary(BOP_AND, make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), cond, Type::make_bool(), false, pos);
		}

		ExprPtr idx_inv = rs.reverse
			? make_binary(
				BOP_AND,
				make_binary(BOP_SGE, idx_var, make_bv(0, (uint64_t)-1LL, 64, true, pos), Type::make_bool(), false, pos),
				make_binary(BOP_SLT, idx_var, len_e, Type::make_bool(), false, pos),
				Type::make_bool(),
				false,
				pos
			)
			: make_binary(
				BOP_AND,
				make_binary(BOP_SGE, idx_var, make_bv(0, 0, 64, true, pos), Type::make_bool(), false, pos),
				make_binary(BOP_SLE, idx_var, len_e, Type::make_bool(), false, pos),
				Type::make_bool(),
				false,
				pos
			);

		StmtPtr loop_s = std::make_shared<Stmt>();
		loop_s->kind = ST_LOOP;
		loop_s->pos = pos;
		loop_s->expr = cond;
		loop_s->invariants.push_back(idx_inv);
		if (ct.has_break) {
			loop_s->break_var = ct.break_flag;
		}
		for (size_t i = 0; i < invs.size(); i++) {
			loop_s->invariants.push_back(invs[i]);
		}
		loop_s->decreases = std::move(decs);

		ctx->control_stack.push_back(ct);
		bool prev_emitted = ctx->emitted_branch_flag;
		ctx->emitted_branch_flag = false;
		std::unordered_map<std::string, Type> outer_locals = ctx->local_vars;
		invalidate_loop_reassigned_aliases(ctx, rs.body, nullptr);
		std::unordered_map<std::string, PtrArgTarget> saved_aliases = ctx->ptr_aliases;

		if (ct.has_cont) {
			loop_s->body.push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(false, pos), pos));
		}
		if (!elem_name.empty()) {
			loop_s->body.push_back(make_assign_stmt(elem_name, elem_type, make_slice_get(coll, idx_var, elem_type, pos), pos));
		}
		lower_stmt(ctx, rs.body, &loop_s->body);
		if (elem_is_ref && coll_can_writeback && !elem_name.empty()) {
			ExprPtr cur_elem = make_var(elem_name, elem_type, pos);
			ExprPtr updated_coll = make_slice_set(coll, idx_var, cur_elem, pos);
			commit_lvalue_assign(ctx, coll_root_var, coll_root_type, coll_lv_steps, updated_coll, &loop_s->body, pos);
			if (coll->kind == EX_VAR && coll->name != coll_root_var) {
				loop_s->body.push_back(make_assign_stmt(coll->name, ct_coll, updated_coll, pos));
			}
		}

		std::vector<StmtPtr> step_stmts;
		ExprPtr step_expr = rs.reverse
			? make_binary(BOP_SUB, idx_var, make_bv(0, 1, 64, true, pos), idx_type, true, pos)
			: make_binary(BOP_ADD, idx_var, make_bv(0, 1, 64, true, pos), idx_type, true, pos);
		step_stmts.push_back(make_assign_stmt(idx_name, idx_type, step_expr, pos));
		if (ct.has_break) {
			loop_s->body.push_back(make_branch_stmt(make_unary(UOP_NOT, make_var(ct.break_flag, Type::make_bool(), pos), Type::make_bool(), pos), step_stmts, std::vector<StmtPtr>(), pos));
		} else {
			loop_s->body.push_back(step_stmts[0]);
		}

		{
			std::vector<std::unordered_map<std::string, PtrArgTarget>> loop_branches;
			loop_branches.push_back(saved_aliases);
			loop_branches.push_back(ctx->ptr_aliases);
			ctx->ptr_aliases = merge_ptr_alias_maps(saved_aliases, outer_locals, loop_branches);
		}
		ctx->control_stack.pop_back();
		ctx->emitted_branch_flag = prev_emitted;
		ctx->is_wrapping = prev_wrap;

		std::unordered_set<std::string> seen;
		collect_modified_vars_rec(loop_s->body, &seen, &loop_s->modified_vars);
		out->push_back(loop_s);
	}

	void lower_return_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		const ::AstReturnStmt &rs = node->ReturnStmt;
		Func *fn = ctx->fn;

		if (fn != nullptr && rs.results.count > 0) {
			if (rs.results.count == 1 && fn->returns.size() > 1) {
				::Ast *r0 = ::unparen_expr(rs.results[0]);
				if (r0 != nullptr && r0->kind == ::Ast_CallExpr) {
					std::vector<std::string> rnames;
					std::vector<Type> rtypes;
					for (size_t i = 0; i < fn->returns.size(); i++) {
						rnames.push_back(fn->returns[i].name);
						rtypes.push_back(fn->returns[i].type);
					}
					lower_multi_return_call(ctx, r0, rnames, rtypes, out);
					emit_defers_down_to(ctx, 0, out);
					StmtPtr ret_s = std::make_shared<Stmt>();
					ret_s->kind = ST_RETURN;
					ret_s->pos = pos;
					out->push_back(ret_s);
					return;
				}
			}

			std::vector<ExprPtr> vals;
			for (isize i = 0; i < rs.results.count; i++) {
				const Type *hint = ((size_t)i < fn->returns.size()) ? &fn->returns[(size_t)i].type : nullptr;
				ExprPtr rv = lower_expr(ctx, rs.results[i], hint, out);
				if (hint != nullptr) {
					rv = coerce_to_type(rv, *hint, pos);
					emit_union_variant_checks(ctx, rv, out, pos);
				}
				if (rs.results.count > 1) {
					std::string tn = fresh_tmp("ret");
					ctx->local_vars[tn] = rv->type;
					out->push_back(make_assign_stmt(tn, rv->type, rv, pos));
					vals.push_back(make_var(tn, rv->type, pos));
				} else {
					vals.push_back(rv);
				}
			}

			for (size_t i = 0; i < vals.size() && i < fn->returns.size(); i++) {
				if (fn->returns[i].type.kind == TY_REF && (isize)i < rs.results.count) {
					ctx->local_vars[fn->returns[i].name + "$is_nil"] = Type::make_bool();
					ExprPtr nil_e = compute_ptr_is_nil_expr(ctx, rs.results[(isize)i], vals[i], pos);
					out->push_back(make_assign_stmt(fn->returns[i].name + "$is_nil", Type::make_bool(), nil_e, pos));
				}
				out->push_back(make_assign_stmt(fn->returns[i].name, fn->returns[i].type, vals[i], pos));
			}
		}

		emit_defers_down_to(ctx, 0, out);

		StmtPtr ret_s = std::make_shared<Stmt>();
		ret_s->kind = ST_RETURN;
		ret_s->pos = pos;
		if (fn != nullptr && fn->returns.size() == 1) {
			ret_s->expr = make_var(fn->returns[0].name, fn->returns[0].type, pos);
		}
		out->push_back(ret_s);
	}

	void lower_branch_stmt(FuncCtx *ctx, ::Ast *node, std::vector<StmtPtr> *out) {
		SourcePos pos = make_ast_pos(node);
		::TokenKind tk = node->BranchStmt.token.kind;
		std::string lbl = extract_label_name(node->BranchStmt.label);

		if (tk == ::Token_break) {
			for (size_t i = ctx->control_stack.size(); i > 0; i--) {
				const ControlTarget &ct = ctx->control_stack[i - 1];
				bool match = lbl.empty() || ct.label == lbl;
				if (match) {
					emit_defers_down_to(ctx, ct.defer_depth, out);
					if (!ct.break_flag.empty()) {
						out->push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(true, pos), pos));
						ctx->emitted_branch_flag = true;
					}
					return;
				}
				if (!ct.break_flag.empty()) {
					out->push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(true, pos), pos));
					ctx->emitted_branch_flag = true;
				}
			}
			report_error(pos, "break statement with no matching enclosing loop or switch");
			return;
		}

		if (tk == ::Token_continue) {
			for (size_t i = ctx->control_stack.size(); i > 0; i--) {
				const ControlTarget &ct = ctx->control_stack[i - 1];
				bool match = ct.is_loop && (lbl.empty() || ct.label == lbl);
				if (match) {
					emit_defers_down_to(ctx, ct.defer_depth, out);
					if (!ct.cont_flag.empty()) {
						out->push_back(make_assign_stmt(ct.cont_flag, Type::make_bool(), make_bool(true, pos), pos));
						ctx->emitted_branch_flag = true;
					}
					return;
				}
				if (!ct.break_flag.empty()) {
					out->push_back(make_assign_stmt(ct.break_flag, Type::make_bool(), make_bool(true, pos), pos));
					ctx->emitted_branch_flag = true;
				}
			}
			report_error(pos, "continue statement with no matching enclosing loop");
			return;
		}

		if (tk == ::Token_fallthrough) {
			for (size_t i = ctx->control_stack.size(); i > 0; i--) {
				const ControlTarget &ct = ctx->control_stack[i - 1];
				if (!ct.is_loop && ct.has_fallthrough && !ct.fallthrough_flag.empty()) {
					emit_defers_down_to(ctx, ct.defer_depth, out);
					out->push_back(make_assign_stmt(ct.fallthrough_flag, Type::make_bool(), make_bool(true, pos), pos));
					ctx->emitted_branch_flag = true;
					return;
				}
				if (!ct.is_loop) break;
			}
			report_error(pos, "fallthrough statement with no matching enclosing switch");
			return;
		}

		report_error(pos, "unsupported branch statement in verification lowering: " + odin_str(node->BranchStmt.token.string));
	}

	ExprPtr lower_spec_expr(FuncCtx *ctx, ::Ast *node, const Type *expected_t, const std::unordered_map<std::string, ExprPtr> &env) {
		std::vector<StmtPtr> dummy;
		ExprPtr raw = lower_expr(ctx, node, expected_t, &dummy);
		return subst_map_expr(raw, env);
	}

	ExprPtr lower_spec_queue(
		FuncCtx *ctx,
		const std::vector<::Ast *> &queue,
		size_t idx,
		std::unordered_map<std::string, ExprPtr> env,
		const Type &ret_t
	) {
		while (idx < queue.size()) {
			::Ast *st = queue[idx];
			idx++;
			if (st == nullptr || st->kind == ::Ast_EmptyStmt) continue;
			SourcePos pos = make_ast_pos(st);

			switch (st->kind) {
			case ::Ast_BlockStmt: {
				std::vector<::Ast *> next_q;
				for (isize i = 0; i < st->BlockStmt.stmts.count; i++) {
					next_q.push_back(st->BlockStmt.stmts[i]);
				}
				for (size_t i = idx; i < queue.size(); i++) {
					next_q.push_back(queue[i]);
				}
				return lower_spec_queue(ctx, next_q, 0, std::move(env), ret_t);
			}
			case ::Ast_ValueDecl: {
				const ::AstValueDecl &vd = st->ValueDecl;
				for (isize i = 0; i < vd.names.count; i++) {
					if (::is_blank_ident(vd.names[i])) continue;
					std::string vname = odin_str(vd.names[i]->Ident.token.string);
					::Entity *ve = ::entity_of_node(vd.names[i]);
					Type vt = (ve != nullptr && ve->type != nullptr) ? lower_type(ve->type, pos) : Type::make_unit();
					ctx->local_vars[vname] = vt;
					ExprPtr rhs;
					if (i < vd.values.count && vd.values[i] != nullptr) {
						rhs = lower_spec_expr(ctx, vd.values[i], vt.kind != TY_UNIT ? &vt : nullptr, env);
						if (vt.kind != TY_UNIT) rhs = coerce_to_type(rhs, vt, pos);
					} else {
						rhs = make_default_expr(prog, vt, pos);
					}
					env[vname] = rhs;
				}
				break;
			}
			case ::Ast_AssignStmt: {
				const ::AstAssignStmt &as = st->AssignStmt;
				for (isize i = 0; i < as.lhs.count && i < as.rhs.count; i++) {
					::Ast *lhs = ::unparen_expr(as.lhs[i]);
					if (::is_blank_ident(lhs)) continue;
					Type lt = lower_type(::type_of_expr(lhs), pos);
					ExprPtr rv = coerce_to_type(lower_spec_expr(ctx, as.rhs[i], &lt, env), lt, pos);
					if (as.op.kind != ::Token_Eq) {
						::TokenKind bop = compound_assign_base_op(as.op.kind);
						ExprPtr cur = lower_spec_expr(ctx, lhs, &lt, env);
						std::vector<StmtPtr> dummy;
						rv = lower_binary_op(ctx, bop, cur, rv, lt, &dummy, pos);
					}
					if (lhs->kind == ::Ast_Ident) {
						env[odin_str(lhs->Ident.token.string)] = rv;
					} else if (lhs->kind == ::Ast_SelectorExpr && lhs->SelectorExpr.expr->kind == ::Ast_Ident &&
					           lhs->SelectorExpr.selector->kind == ::Ast_Ident) {
						std::string base_name = odin_str(lhs->SelectorExpr.expr->Ident.token.string);
						std::string fname = odin_str(lhs->SelectorExpr.selector->Ident.token.string);
						ExprPtr base_e = env.count(base_name) ? env[base_name] : make_var(base_name, ctx->local_vars[base_name], pos);
						env[base_name] = make_struct_set(base_e, fname, rv, pos);
					} else {
						report_error(pos, "unsupported assignment target inside spec procedure");
						return nullptr;
					}
				}
				break;
			}
			case ::Ast_ReturnStmt: {
				const ::AstReturnStmt &rs = st->ReturnStmt;
				if (rs.results.count == 1) {
					ExprPtr rv = lower_spec_expr(ctx, rs.results[0], &ret_t, env);
					return coerce_to_type(rv, ret_t, pos);
				}
				if (rs.results.count == 0 && ctx->fn && ctx->fn->returns.size() == 1) {
					const std::string &rn = ctx->fn->returns[0].name;
					if (env.count(rn)) return env[rn];
					return make_default_expr(prog, ret_t, pos);
				}
				report_error(pos, "spec procedure must return a single value");
				return nullptr;
			}
			case ::Ast_IfStmt: {
				const ::AstIfStmt &is = st->IfStmt;
				if (is.init != nullptr) {
					::Ast *init_st = is.init;
					SourcePos ipos = make_ast_pos(init_st);
					if (init_st->kind == ::Ast_ValueDecl) {
						const ::AstValueDecl &vd = init_st->ValueDecl;
						for (isize i = 0; i < vd.names.count; i++) {
							if (::is_blank_ident(vd.names[i])) continue;
							std::string vname = odin_str(vd.names[i]->Ident.token.string);
							::Entity *ve = ::entity_of_node(vd.names[i]);
							Type vt = (ve != nullptr && ve->type != nullptr) ? lower_type(ve->type, ipos) : Type::make_unit();
							ctx->local_vars[vname] = vt;
							ExprPtr rhs;
							if (i < vd.values.count && vd.values[i] != nullptr) {
								rhs = lower_spec_expr(ctx, vd.values[i], vt.kind != TY_UNIT ? &vt : nullptr, env);
								if (vt.kind != TY_UNIT) rhs = coerce_to_type(rhs, vt, ipos);
							} else {
								rhs = make_default_expr(prog, vt, ipos);
							}
							env[vname] = rhs;
						}
					} else if (init_st->kind == ::Ast_AssignStmt) {
						const ::AstAssignStmt &as = init_st->AssignStmt;
						for (isize i = 0; i < as.lhs.count && i < as.rhs.count; i++) {
							::Ast *lhs = ::unparen_expr(as.lhs[i]);
							if (::is_blank_ident(lhs)) continue;
							Type lt = lower_type(::type_of_expr(lhs), ipos);
							ExprPtr rv = coerce_to_type(lower_spec_expr(ctx, as.rhs[i], &lt, env), lt, ipos);
							if (as.op.kind != ::Token_Eq) {
								::TokenKind bop = compound_assign_base_op(as.op.kind);
								ExprPtr cur = lower_spec_expr(ctx, lhs, &lt, env);
								std::vector<StmtPtr> dummy;
								rv = lower_binary_op(ctx, bop, cur, rv, lt, &dummy, ipos);
							}
							if (lhs->kind == ::Ast_Ident) {
								env[odin_str(lhs->Ident.token.string)] = rv;
							} else if (lhs->kind == ::Ast_SelectorExpr && lhs->SelectorExpr.expr->kind == ::Ast_Ident &&
							           lhs->SelectorExpr.selector->kind == ::Ast_Ident) {
								std::string base_name = odin_str(lhs->SelectorExpr.expr->Ident.token.string);
								std::string fname = odin_str(lhs->SelectorExpr.selector->Ident.token.string);
								ExprPtr base_e = env.count(base_name) ? env[base_name] : make_var(base_name, ctx->local_vars[base_name], ipos);
								env[base_name] = make_struct_set(base_e, fname, rv, ipos);
							} else {
								report_error(ipos, "unsupported assignment target inside spec procedure");
								return nullptr;
							}
						}
					}
				}
				ExprPtr cond = lower_spec_expr(ctx, is.cond, nullptr, env);
				std::vector<::Ast *> then_q;
				if (is.body != nullptr) then_q.push_back(is.body);
				for (size_t i = idx; i < queue.size(); i++) then_q.push_back(queue[i]);

				std::vector<::Ast *> else_q;
				if (is.else_stmt != nullptr) else_q.push_back(is.else_stmt);
				for (size_t i = idx; i < queue.size(); i++) else_q.push_back(queue[i]);

				ExprPtr tv = lower_spec_queue(ctx, then_q, 0, env, ret_t);
				ExprPtr fv = lower_spec_queue(ctx, else_q, 0, env, ret_t);
				if (!tv || !fv) return nullptr;
				return make_ite(cond, tv, fv, pos);
			}
			case ::Ast_WhenStmt: {
				const ::AstWhenStmt &ws = st->WhenStmt;
				bool cond_val = ws.is_cond_determined ? ws.determined_cond : false;
				std::vector<::Ast *> next_q;
				if (cond_val && ws.body != nullptr) next_q.push_back(ws.body);
				else if (!cond_val && ws.else_stmt != nullptr) next_q.push_back(ws.else_stmt);
				for (size_t i = idx; i < queue.size(); i++) next_q.push_back(queue[i]);
				return lower_spec_queue(ctx, next_q, 0, std::move(env), ret_t);
			}
			case ::Ast_SwitchStmt: {
				const ::AstSwitchStmt &ss = st->SwitchStmt;
				if (ss.body == nullptr || ss.body->kind != ::Ast_BlockStmt) break;
				ExprPtr tag_e;
				Type tag_t = Type::make_unit();
				if (ss.tag != nullptr) {
					tag_e = lower_spec_expr(ctx, ss.tag, nullptr, env);
					tag_t = tag_e->type;
				}
				std::vector<::Ast *> cases;
				::Ast *def_case = nullptr;
				for (isize i = 0; i < ss.body->BlockStmt.stmts.count; i++) {
					::Ast *c = ss.body->BlockStmt.stmts[i];
					if (c == nullptr || c->kind != ::Ast_CaseClause) continue;
					if (c->CaseClause.list.count == 0) def_case = c;
					else cases.push_back(c);
				}

				std::vector<::Ast *> def_q;
				if (def_case != nullptr) {
					for (isize k = 0; k < def_case->CaseClause.stmts.count; k++) def_q.push_back(def_case->CaseClause.stmts[k]);
				}
				for (size_t i = idx; i < queue.size(); i++) def_q.push_back(queue[i]);
				ExprPtr acc = lower_spec_queue(ctx, def_q, 0, env, ret_t);
				if (!acc) acc = make_default_expr(prog, ret_t, pos);

				for (size_t i = cases.size(); i > 0; i--) {
					::Ast *cc = cases[i - 1];
					SourcePos cpos = make_ast_pos(cc);
					ExprPtr cond;
					for (isize k = 0; k < cc->CaseClause.list.count; k++) {
						::Ast *item = ::unparen_expr(cc->CaseClause.list[k]);
						ExprPtr one;
						if (tag_e) {
							ExprPtr cv = coerce_to_type(lower_spec_expr(ctx, item, &tag_t, env), tag_t, cpos);
							one = make_binary(BOP_EQ, tag_e, cv, Type::make_bool(), false, cpos);
						} else {
							one = lower_spec_expr(ctx, item, nullptr, env);
						}
						cond = cond ? make_binary(BOP_OR, cond, one, Type::make_bool(), false, cpos) : one;
					}
					std::vector<::Ast *> cq;
					for (isize k = 0; k < cc->CaseClause.stmts.count; k++) cq.push_back(cc->CaseClause.stmts[k]);
					for (size_t k = idx; k < queue.size(); k++) cq.push_back(queue[k]);
					ExprPtr cv = lower_spec_queue(ctx, cq, 0, env, ret_t);
					if (!cv) return nullptr;
					acc = make_ite(cond, cv, acc, cpos);
				}
				return acc;
			}
			case ::Ast_TypeSwitchStmt: {
				const ::AstTypeSwitchStmt &ts = st->TypeSwitchStmt;
				std::string bind_name;
				::Ast *union_ast = ts.tag;
				if (ts.tag != nullptr && ts.tag->kind == ::Ast_AssignStmt) {
					if (ts.tag->AssignStmt.lhs.count >= 1 && ts.tag->AssignStmt.lhs[0] != nullptr &&
					    !::is_blank_ident(ts.tag->AssignStmt.lhs[0]) && ts.tag->AssignStmt.lhs[0]->kind == ::Ast_Ident) {
						bind_name = odin_str(ts.tag->AssignStmt.lhs[0]->Ident.token.string);
					}
					if (ts.tag->AssignStmt.rhs.count >= 1) {
						union_ast = ts.tag->AssignStmt.rhs[0];
					}
				}
				if (union_ast == nullptr || ts.body == nullptr || ts.body->kind != ::Ast_BlockStmt) break;
				ExprPtr u_expr = lower_spec_expr(ctx, union_ast, nullptr, env);
				const Type &ut = unwrap_ref(u_expr->type);
				if (ut.kind != TY_UNION) {
					report_error(pos, "type switch target must be a union type in spec procedure");
					return nullptr;
				}
				const UnionDef *udef = prog->find_union(ut.name);
				if (!udef) {
					report_error(pos, "unknown union definition in spec type switch");
					return nullptr;
				}
				ExprPtr tag_e = make_union_tag(u_expr, pos);
				std::vector<::Ast *> cases;
				::Ast *def_case = nullptr;
				for (isize i = 0; i < ts.body->BlockStmt.stmts.count; i++) {
					::Ast *c = ts.body->BlockStmt.stmts[i];
					if (c == nullptr || c->kind != ::Ast_CaseClause) continue;
					if (c->CaseClause.list.count == 0) def_case = c;
					else cases.push_back(c);
				}
				std::vector<::Ast *> def_q;
				if (def_case != nullptr) {
					for (isize k = 0; k < def_case->CaseClause.stmts.count; k++) def_q.push_back(def_case->CaseClause.stmts[k]);
				}
				for (size_t i = idx; i < queue.size(); i++) def_q.push_back(queue[i]);
				std::unordered_map<std::string, ExprPtr> def_env = env;
				if (!bind_name.empty()) def_env[bind_name] = u_expr;
				ExprPtr acc = lower_spec_queue(ctx, def_q, 0, std::move(def_env), ret_t);
				if (!acc) acc = make_default_expr(prog, ret_t, pos);

				for (size_t i = cases.size(); i > 0; i--) {
					::Ast *cc = cases[i - 1];
					SourcePos cpos = make_ast_pos(cc);
					ExprPtr cond;
					int single_tag = -1;
					Type single_vt = ut;
					for (isize k = 0; k < cc->CaseClause.list.count; k++) {
						::Ast *item = ::unparen_expr(cc->CaseClause.list[k]);
						::Type *vt_ot = item->tav.mode == ::Addressing_Type ? item->tav.type : ::type_of_expr(item);
						Type vt = lower_type(vt_ot, cpos);
						int matched_tag = -1;
						for (size_t v = 0; v < udef->variants.size(); v++) {
							if (udef->variants[v].equals(vt)) {
								matched_tag = (int)v;
								break;
							}
						}
						if (matched_tag < 0 && item->kind == ::Ast_Ident && odin_str(item->Ident.token.string) == "nil" &&
						    !udef->variants.empty() && udef->variants[0].kind == TY_UNIT) {
							matched_tag = 0;
							vt = Type::make_unit();
						}
						if (matched_tag >= 0) {
							if (cc->CaseClause.list.count == 1) {
								single_tag = matched_tag;
								single_vt = vt;
							}
							ExprPtr eq = make_binary(BOP_EQ, tag_e, make_bv(0, (uint64_t)matched_tag, 32, false, cpos), Type::make_bool(), false, cpos);
							cond = cond ? make_binary(BOP_OR, cond, eq, Type::make_bool(), false, cpos) : eq;
						}
					}
					if (!cond) cond = make_bool(false, cpos);
					std::vector<::Ast *> cq;
					for (isize k = 0; k < cc->CaseClause.stmts.count; k++) cq.push_back(cc->CaseClause.stmts[k]);
					for (size_t k = idx; k < queue.size(); k++) cq.push_back(queue[k]);
					std::unordered_map<std::string, ExprPtr> cenv = env;
					if (!bind_name.empty()) {
						if (single_tag >= 0 && single_vt.kind != TY_UNIT) {
							cenv[bind_name] = make_union_get(u_expr, single_tag, single_vt, cpos);
						} else {
							cenv[bind_name] = u_expr;
						}
					}
					ExprPtr cv = lower_spec_queue(ctx, cq, 0, std::move(cenv), ret_t);
					if (!cv) return nullptr;
					acc = make_ite(cond, cv, acc, cpos);
				}
				return acc;
			}
			default:
				report_error(pos, std::string("unsupported statement inside spec procedure: ") + odin_str(::ast_strings[st->kind]));
				return nullptr;
			}
		}

		if (ctx->fn && ctx->fn->returns.size() == 1 && env.count(ctx->fn->returns[0].name) > 0) {
			return env[ctx->fn->returns[0].name];
		}
		return nullptr;
	}

	void collect_field_list_type_asts(::Ast *field_list_ast, std::vector<::Ast *> *out) {
		if (field_list_ast == nullptr || field_list_ast->kind != ::Ast_FieldList) return;
		for (isize i = 0; i < field_list_ast->FieldList.list.count; i++) {
			::Ast *f = field_list_ast->FieldList.list[i];
			if (f == nullptr || f->kind != ::Ast_Field) continue;
			isize n = f->Field.names.count > 0 ? f->Field.names.count : 1;
			for (isize k = 0; k < n; k++) {
				out->push_back(f->Field.type);
			}
		}
	}

	enum SliceScanMode {
		SLICE_SCAN_READ_VALUE = 0,
		SLICE_SCAN_READ_ONLY_REF = 1,
		SLICE_SCAN_WRITE_LVALUE = 2,
	};

	bool is_readonly_slice_callee(::Ast *proc_expr) {
		if (proc_expr == nullptr) return false;
		::Ast *u = ::unparen_expr(proc_expr);
		if (u == nullptr) return false;
		if (u->kind == ::Ast_Ident) {
			std::string nm = odin_str(u->Ident.token.string);
			if (nm == "len" || nm == "cap") return true;
			::Entity *ce = ::entity_of_node(u);
			if (ce != nullptr && is_pure_or_spec_callee(ce)) return true;
		} else if (u->kind == ::Ast_SelectorExpr) {
			::Entity *ce = ::entity_of_node(u);
			if (ce != nullptr && is_pure_or_spec_callee(ce)) return true;
			if (u->SelectorExpr.selector != nullptr && u->SelectorExpr.selector->kind == ::Ast_Ident) {
				std::string fnm = odin_str(u->SelectorExpr.selector->Ident.token.string);
				if (fnm == "clone" || fnm == "equal" || fnm == "contains" || fnm == "linear_search" || fnm == "binary_search") {
					if (u->SelectorExpr.expr != nullptr && u->SelectorExpr.expr->kind == ::Ast_Ident) {
						std::string pnm = odin_str(u->SelectorExpr.expr->Ident.token.string);
						if (pnm == "slice" || pnm == "bytes") return true;
					}
				}
			}
		}
		return false;
	}

	bool ast_may_mutate_slice_param(::Ast *node, ::Entity *param_ent, SliceScanMode mode) {
		if (node == nullptr || param_ent == nullptr) return false;
		switch (node->kind) {
		case ::Ast_Ident:
			if (::entity_of_node(node) == param_ent) {
				return mode != SLICE_SCAN_READ_ONLY_REF;
			}
			return false;
		case ::Ast_ParenExpr:
			return ast_may_mutate_slice_param(node->ParenExpr.expr, param_ent, mode);
		case ::Ast_IndexExpr: {
			SliceScanMode base_mode = (mode == SLICE_SCAN_WRITE_LVALUE) ? SLICE_SCAN_WRITE_LVALUE : SLICE_SCAN_READ_ONLY_REF;
			if (ast_may_mutate_slice_param(node->IndexExpr.expr, param_ent, base_mode)) return true;
			return ast_may_mutate_slice_param(node->IndexExpr.index, param_ent, SLICE_SCAN_READ_VALUE);
		}
		case ::Ast_SelectorExpr: {
			SliceScanMode base_mode = (mode == SLICE_SCAN_WRITE_LVALUE) ? SLICE_SCAN_WRITE_LVALUE : SLICE_SCAN_READ_VALUE;
			return ast_may_mutate_slice_param(node->SelectorExpr.expr, param_ent, base_mode);
		}
		case ::Ast_UnaryExpr: {
			if (node->UnaryExpr.op.kind == ::Token_And) {
				return ast_may_mutate_slice_param(node->UnaryExpr.expr, param_ent, SLICE_SCAN_WRITE_LVALUE);
			}
			return ast_may_mutate_slice_param(node->UnaryExpr.expr, param_ent, SLICE_SCAN_READ_VALUE);
		}
		case ::Ast_BinaryExpr: {
			bool is_nil_cmp = (node->BinaryExpr.op.kind == ::Token_CmpEq || node->BinaryExpr.op.kind == ::Token_NotEq);
			SliceScanMode side_mode = is_nil_cmp ? SLICE_SCAN_READ_ONLY_REF : SLICE_SCAN_READ_VALUE;
			if (ast_may_mutate_slice_param(node->BinaryExpr.left, param_ent, side_mode)) return true;
			return ast_may_mutate_slice_param(node->BinaryExpr.right, param_ent, side_mode);
		}
		case ::Ast_CallExpr: {
			if (ast_may_mutate_slice_param(node->CallExpr.proc, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			SliceScanMode arg_mode = is_readonly_slice_callee(node->CallExpr.proc) ? SLICE_SCAN_READ_ONLY_REF : SLICE_SCAN_READ_VALUE;
			for (isize i = 0; i < node->CallExpr.args.count; i++) {
				::Ast *a = node->CallExpr.args[i];
				if (a != nullptr && a->kind == ::Ast_FieldValue) a = a->FieldValue.value;
				if (ast_may_mutate_slice_param(a, param_ent, arg_mode)) return true;
			}
			return false;
		}
		case ::Ast_SliceExpr:
			if (ast_may_mutate_slice_param(node->SliceExpr.expr, param_ent, SLICE_SCAN_WRITE_LVALUE)) return true;
			if (ast_may_mutate_slice_param(node->SliceExpr.low, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->SliceExpr.high, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_AssignStmt:
			for (isize i = 0; i < node->AssignStmt.lhs.count; i++) {
				if (ast_may_mutate_slice_param(node->AssignStmt.lhs[i], param_ent, SLICE_SCAN_WRITE_LVALUE)) return true;
			}
			for (isize i = 0; i < node->AssignStmt.rhs.count; i++) {
				if (ast_may_mutate_slice_param(node->AssignStmt.rhs[i], param_ent, SLICE_SCAN_READ_VALUE)) return true;
			}
			return false;
		case ::Ast_ValueDecl:
			for (isize i = 0; i < node->ValueDecl.values.count; i++) {
				if (ast_may_mutate_slice_param(node->ValueDecl.values[i], param_ent, SLICE_SCAN_READ_VALUE)) return true;
			}
			return false;
		case ::Ast_BlockStmt:
			for (isize i = 0; i < node->BlockStmt.stmts.count; i++) {
				if (ast_may_mutate_slice_param(node->BlockStmt.stmts[i], param_ent, SLICE_SCAN_READ_VALUE)) return true;
			}
			return false;
		case ::Ast_IfStmt:
			if (ast_may_mutate_slice_param(node->IfStmt.init, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			if (ast_may_mutate_slice_param(node->IfStmt.cond, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			if (ast_may_mutate_slice_param(node->IfStmt.body, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->IfStmt.else_stmt, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_WhenStmt:
			if (ast_may_mutate_slice_param(node->WhenStmt.body, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->WhenStmt.else_stmt, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_ForStmt:
			if (ast_may_mutate_slice_param(node->ForStmt.init, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			if (ast_may_mutate_slice_param(node->ForStmt.cond, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			if (ast_may_mutate_slice_param(node->ForStmt.post, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->ForStmt.body, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_RangeStmt: {
			bool by_ref = (node->RangeStmt.vals.count > 0 && node->RangeStmt.vals[0] != nullptr &&
			               node->RangeStmt.vals[0]->kind == ::Ast_UnaryExpr &&
			               node->RangeStmt.vals[0]->UnaryExpr.op.kind == ::Token_And);
			if (ast_may_mutate_slice_param(node->RangeStmt.expr, param_ent, by_ref ? SLICE_SCAN_WRITE_LVALUE : SLICE_SCAN_READ_ONLY_REF)) return true;
			return ast_may_mutate_slice_param(node->RangeStmt.body, param_ent, SLICE_SCAN_READ_VALUE);
		}
		case ::Ast_SwitchStmt:
			if (ast_may_mutate_slice_param(node->SwitchStmt.init, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			if (ast_may_mutate_slice_param(node->SwitchStmt.tag, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->SwitchStmt.body, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_TypeSwitchStmt:
			if (ast_may_mutate_slice_param(node->TypeSwitchStmt.tag, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->TypeSwitchStmt.body, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_CaseClause:
			for (isize i = 0; i < node->CaseClause.list.count; i++) {
				if (ast_may_mutate_slice_param(node->CaseClause.list[i], param_ent, SLICE_SCAN_READ_VALUE)) return true;
			}
			for (isize i = 0; i < node->CaseClause.stmts.count; i++) {
				if (ast_may_mutate_slice_param(node->CaseClause.stmts[i], param_ent, SLICE_SCAN_READ_VALUE)) return true;
			}
			return false;
		case ::Ast_ReturnStmt:
			for (isize i = 0; i < node->ReturnStmt.results.count; i++) {
				if (ast_may_mutate_slice_param(node->ReturnStmt.results[i], param_ent, SLICE_SCAN_READ_VALUE)) return true;
			}
			return false;
		case ::Ast_DeferStmt:
			return ast_may_mutate_slice_param(node->DeferStmt.stmt, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_ExprStmt:
			return ast_may_mutate_slice_param(node->ExprStmt.expr, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_TernaryIfExpr:
			if (ast_may_mutate_slice_param(node->TernaryIfExpr.cond, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			if (ast_may_mutate_slice_param(node->TernaryIfExpr.x, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->TernaryIfExpr.y, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_TypeCast:
			return ast_may_mutate_slice_param(node->TypeCast.expr, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_AutoCast:
			return ast_may_mutate_slice_param(node->AutoCast.expr, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_DerefExpr:
			return ast_may_mutate_slice_param(node->DerefExpr.expr, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_CompoundLit:
			for (isize i = 0; i < node->CompoundLit.elems.count; i++) {
				::Ast *el = node->CompoundLit.elems[i];
				if (el != nullptr && el->kind == ::Ast_FieldValue) el = el->FieldValue.value;
				if (ast_may_mutate_slice_param(el, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			}
			return false;
		case ::Ast_OrReturnExpr:
			return ast_may_mutate_slice_param(node->OrReturnExpr.expr, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_OrElseExpr:
			if (ast_may_mutate_slice_param(node->OrElseExpr.x, param_ent, SLICE_SCAN_READ_VALUE)) return true;
			return ast_may_mutate_slice_param(node->OrElseExpr.y, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_OrBranchExpr:
			return ast_may_mutate_slice_param(node->OrBranchExpr.expr, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_TypeAssertion:
			return ast_may_mutate_slice_param(node->TypeAssertion.expr, param_ent, SLICE_SCAN_READ_VALUE);
		case ::Ast_ProcLit:
			return ast_may_mutate_slice_param(node->ProcLit.body, param_ent, SLICE_SCAN_READ_VALUE);
		default:
			return false;
		}
	}

	uint32_t eval_const_u32(::Ast *expr, uint32_t fallback) {
		if (expr == nullptr) return fallback;
		::TypeAndValue tav = ::type_and_value_of_expr(expr);
		if (tav.value.kind == ::ExactValue_Integer) {
			U128 v = bigint_to_u128(&tav.value.value_integer, 32);
			return (uint32_t)v.lo;
		}
		return fallback;
	}

	size_t lower_func_signature(::Entity *e, bool is_external_stub, bool is_target = false) {
		std::string fname = get_or_assign_proc_name(e);
		std::unordered_map<std::string, size_t>::const_iterator existing = prog->func_index.find(fname);
		if (existing != prog->func_index.end()) {
			return existing->second;
		}

		SourcePos pos = make_pos(e->token.pos);
		Func fn;
		fn.name = fname;
		fn.qualified_name = get_qualified_proc_name(e, fname);
		fn.pos = pos;
		fn.is_target = is_target && !is_external_stub;
		fn.is_strict = (e->file != nullptr && ::verify_file_strict(e->file));

		::Ast *proc_lit = (e->decl_info != nullptr) ? e->decl_info->proc_lit : nullptr;
		::VerifyClauseList *cl = ::verify_get_entity_clauses(e);
		if (cl == nullptr && proc_lit != nullptr) {
			cl = ::verify_get_ast_clauses(proc_lit);
		}
		if (cl != nullptr) {
			fn.is_wrapping = cl->is_wrapping;
			fn.is_no_overflow = cl->is_no_overflow;
			fn.is_trusted = cl->is_trusted;
			fn.is_pure = cl->is_pure;
			fn.is_ghost = cl->is_ghost;
			fn.is_opaque = cl->is_opaque;
			fn.check_oom = cl->is_oom;
			if (cl->has_fuel) {
				fn.fuel = cl->fuel;
			}
		}
		if (::verify_is_ghost_entity(e) || (proc_lit != nullptr && ::verify_is_ghost_ast(proc_lit))) {
			fn.is_ghost = true;
		}
		if (is_external_stub) {
			fn.is_trusted = true;
			fn.has_body = false;
		} else {
			fn.has_body = (proc_lit != nullptr && proc_lit->kind == ::Ast_ProcLit && proc_lit->ProcLit.body != nullptr);
		}

		::Type *pt = e->type != nullptr ? ::base_type(e->type) : nullptr;
		std::vector<::Ast *> param_type_asts;
		std::vector<::Ast *> result_type_asts;
		if (proc_lit != nullptr && proc_lit->kind == ::Ast_ProcLit &&
		    proc_lit->ProcLit.type != nullptr && proc_lit->ProcLit.type->kind == ::Ast_ProcType) {
			collect_field_list_type_asts(proc_lit->ProcLit.type->ProcType.params, &param_type_asts);
			collect_field_list_type_asts(proc_lit->ProcLit.type->ProcType.results, &result_type_asts);
		}

		if (pt != nullptr && pt->kind == ::Type_Proc) {
			FuncCtx sig_ctx;
			sig_ctx.in_contract = true;
			if (pt->Proc.params != nullptr && pt->Proc.params->kind == ::Type_Tuple) {
				for (isize i = 0; i < pt->Proc.params->Tuple.variables.count; i++) {
					::Entity *pv = pt->Proc.params->Tuple.variables[i];
					if (pv == nullptr) continue;
					Param p;
					std::string pn = odin_str(pv->token.string);
					if (pn.empty() || pn == "_") {
						pn = "_param_" + std::to_string(i);
					}
					p.name = pn;
					p.type = lower_type(pv->type, pos);
					::Type *pbt = ::base_type(pv->type);
					p.is_mut_ref = (pbt != nullptr && pbt->kind == ::Type_Pointer);
					p.is_ghost = ::verify_is_ghost_entity(pv);
					if (pbt != nullptr && pbt->kind == ::Type_Slice && !fn.is_pure) {
						bool is_known_readonly_stdlib = false;
						if (e->pkg != nullptr && odin_str(e->pkg->name) == "endian") {
							std::string base_fn = odin_str(e->token.string);
							if (base_fn.rfind("get_", 0) == 0 || base_fn.rfind("unchecked_get_", 0) == 0) {
								is_known_readonly_stdlib = true;
							}
						}
						if (is_known_readonly_stdlib) {
							p.mutates_slice = false;
						} else if (fn.is_trusted || !fn.has_body || proc_lit == nullptr ||
						    proc_lit->kind != ::Ast_ProcLit || proc_lit->ProcLit.body == nullptr) {
							p.mutates_slice = true;
						} else {
							p.mutates_slice = ast_may_mutate_slice_param(proc_lit->ProcLit.body, pv, SLICE_SCAN_READ_VALUE);
						}
					}
					sig_ctx.local_vars[pn] = p.type;
					sig_ctx.local_odin_types[pn] = pv->type;
					fn.params.push_back(std::move(p));
				}
				size_t pi = 0;
				for (isize i = 0; i < pt->Proc.params->Tuple.variables.count && pi < fn.params.size(); i++) {
					::Entity *pv = pt->Proc.params->Tuple.variables[i];
					if (pv == nullptr) continue;
					Param &p = fn.params[pi++];
					::Type *pbt = ::base_type(pv->type);
					::Ast *pt_ast = (size_t)i < param_type_asts.size() ? param_type_asts[(size_t)i] : nullptr;
					std::vector<ExprPtr> refs;
					extract_type_and_ast_refinements(pv->type, pt_ast, p.name, p.type, &refs, &sig_ctx);
					if (pbt != nullptr && pbt->kind == ::Type_Pointer && pbt->Pointer.elem != nullptr) {
						::Ast *elem_ast = nullptr;
						if (pt_ast != nullptr) {
							::Ast *up = ::unparen_expr(pt_ast);
							if (up != nullptr && up->kind == ::Ast_PointerType) {
								elem_ast = up->PointerType.type;
							}
						}
						Type inner_t = unwrap_ref(p.type);
						extract_type_and_ast_refinements(pbt->Pointer.elem, elem_ast, p.name, inner_t, &refs, &sig_ctx);
					}
					for (size_t r = 0; r < refs.size(); r++) {
						p.refinement = conjoin(p.refinement, refs[r], pos);
					}
				}
			}

			if (pt->Proc.results != nullptr && pt->Proc.results->kind == ::Type_Tuple) {
				for (isize i = 0; i < pt->Proc.results->Tuple.variables.count; i++) {
					::Entity *rv = pt->Proc.results->Tuple.variables[i];
					if (rv == nullptr) continue;
					Param r;
					std::string rn = odin_str(rv->token.string);
					if (rn.empty() || rn == "_") {
						rn = "_ret_" + std::to_string(i);
					}
					r.name = rn;
					r.type = lower_type(rv->type, pos);
					r.is_ghost = ::verify_is_ghost_entity(rv);
					sig_ctx.local_vars[rn] = r.type;
					sig_ctx.local_odin_types[rn] = rv->type;
					fn.returns.push_back(std::move(r));
				}
				size_t ri = 0;
				for (isize i = 0; i < pt->Proc.results->Tuple.variables.count && ri < fn.returns.size(); i++) {
					::Entity *rv = pt->Proc.results->Tuple.variables[i];
					if (rv == nullptr) continue;
					Param &r = fn.returns[ri++];
					::Ast *rt_ast = (size_t)i < result_type_asts.size() ? result_type_asts[(size_t)i] : nullptr;
					std::vector<ExprPtr> refs;
					extract_type_and_ast_refinements(rv->type, rt_ast, r.name, r.type, &refs, &sig_ctx);
					for (size_t k = 0; k < refs.size(); k++) {
						r.refinement = conjoin(r.refinement, refs[k], pos);
					}
				}
			}
		}

		size_t idx = prog->funcs.size();
		prog->funcs.push_back(std::move(fn));
		prog->func_index[fname] = idx;
		return idx;
	}

	void lower_func_clauses_and_body(::Entity *e) {
		std::string fname = get_or_assign_proc_name(e);
		std::unordered_map<std::string, size_t>::const_iterator it = prog->func_index.find(fname);
		if (it == prog->func_index.end()) return;
		size_t fn_idx = it->second;

		::Ast *proc_lit = (e->decl_info != nullptr) ? e->decl_info->proc_lit : nullptr;
		::VerifyClauseList *cl = ::verify_get_entity_clauses(e);
		if (cl == nullptr && proc_lit != nullptr) {
			cl = ::verify_get_ast_clauses(proc_lit);
		}

		FuncCtx ctx;
		ctx.fn = &prog->funcs[fn_idx];
		ctx.proc_entity = e;
		ctx.is_wrapping = ctx.fn->is_wrapping;

		::Type *pt = e->type != nullptr ? ::base_type(e->type) : nullptr;
		std::vector<::Ast *> param_type_asts;
		if (proc_lit->ProcLit.type != nullptr && proc_lit->ProcLit.type->kind == ::Ast_ProcType &&
		    proc_lit->ProcLit.type->ProcType.params != nullptr) {
			::Ast *fl = proc_lit->ProcLit.type->ProcType.params;
			for (isize i = 0; i < fl->FieldList.list.count; i++) {
				::Ast *af = fl->FieldList.list[i];
				if (af == nullptr || af->kind != ::Ast_Field) continue;
				isize n = af->Field.names.count > 0 ? af->Field.names.count : 1;
				for (isize k = 0; k < n; k++) param_type_asts.push_back(af->Field.type);
			}
		}
		for (size_t i = 0; i < ctx.fn->params.size(); i++) {
			const Param &p = ctx.fn->params[i];
			ctx.local_vars[p.name] = p.type;
			if (p.is_mut_ref) ctx.pointer_vars.insert(p.name);
			if (p.refinement) ctx.local_refinements[p.name] = p.refinement;
			if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.params != nullptr &&
			    (isize)i < pt->Proc.params->Tuple.variables.count) {
				::Type *pot = pt->Proc.params->Tuple.variables[(isize)i]->type;
				ctx.local_odin_types[p.name] = pot;
				if (i < param_type_asts.size() && param_type_asts[i] != nullptr) {
					ExprPtr eref, kref;
					extract_container_elem_refinements(pot, param_type_asts[i], p.type, &eref, &kref, &ctx);
					if (eref) ctx.local_elem_refinements[p.name] = eref;
					if (kref) ctx.local_key_refinements[p.name] = kref;
				}
			}
		}

		if (cl != nullptr) {
			ctx.in_contract = true;
			std::vector<StmtPtr> dummy;
			for (isize i = 0; i < cl->items.count; i++) {
				const ::VerifyClause &item = cl->items[i];
				if (item.expr == nullptr) continue;
				if (item.kind == ::VerifyClause_Pre) {
					ExprPtr pe = lower_expr(&ctx, item.expr, nullptr, &dummy);
					if (pe) prog->funcs[fn_idx].preconditions.push_back(pe);
				} else if (item.kind == ::VerifyClause_Decreases) {
					ExprPtr de = lower_expr(&ctx, item.expr, nullptr, &dummy);
					if (de) prog->funcs[fn_idx].decreases.push_back(de);
				} else if (item.kind == ::VerifyClause_Mut) {
					::Ast *mu = ::unparen_expr(item.expr);
					if (mu != nullptr && mu->kind == ::Ast_SelectorExpr &&
					    mu->SelectorExpr.expr != nullptr && mu->SelectorExpr.selector != nullptr &&
					    ::unparen_expr(mu->SelectorExpr.expr)->kind == ::Ast_Ident &&
					    mu->SelectorExpr.selector->kind == ::Ast_Ident) {
						std::string root = odin_str(::unparen_expr(mu->SelectorExpr.expr)->Ident.token.string);
						std::string fld = odin_str(mu->SelectorExpr.selector->Ident.token.string);
						prog->funcs[fn_idx].modifies_fields.push_back(std::make_pair(root, fld));
					} else {
						PtrArgTarget mt = extract_ptr_arg_target(&ctx, item.expr, nullptr, &dummy, make_ast_pos(item.expr), false);
						if (!mt.root_var.empty()) prog->funcs[fn_idx].modifies.push_back(mt.root_var);
					}
				} else if (item.kind == ::VerifyClause_Grows) {
					PtrArgTarget gt = extract_ptr_arg_target(&ctx, item.expr, nullptr, &dummy, make_ast_pos(item.expr), false);
					if (!gt.root_var.empty()) prog->funcs[fn_idx].grows.push_back(gt.root_var);
					ExprPtr ge = lower_expr(&ctx, item.expr, nullptr, &dummy);
					if (ge) prog->funcs[fn_idx].grows_exprs.push_back(ge);
				}
			}

			for (size_t i = 0; i < prog->funcs[fn_idx].returns.size(); i++) {
				const Param &r = prog->funcs[fn_idx].returns[i];
				ctx.local_vars[r.name] = r.type;
				if (r.refinement) ctx.local_refinements[r.name] = r.refinement;
				if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.results != nullptr &&
				    (isize)i < pt->Proc.results->Tuple.variables.count) {
					ctx.local_odin_types[r.name] = pt->Proc.results->Tuple.variables[(isize)i]->type;
				}
			}

			for (isize i = 0; i < cl->items.count; i++) {
				const ::VerifyClause &item = cl->items[i];
				if (item.expr == nullptr) continue;
				if (item.kind == ::VerifyClause_Post) {
					ExprPtr pe = lower_expr(&ctx, item.expr, nullptr, &dummy);
					if (pe) prog->funcs[fn_idx].postconditions.push_back(pe);
				}
			}
			ctx.in_contract = false;
		} else {
			for (size_t i = 0; i < prog->funcs[fn_idx].returns.size(); i++) {
				const Param &r = prog->funcs[fn_idx].returns[i];
				ctx.local_vars[r.name] = r.type;
				if (r.refinement) ctx.local_refinements[r.name] = r.refinement;
			}
		}

		ctx.fn = &prog->funcs[fn_idx];
		if (ctx.fn->is_trusted || !ctx.fn->has_body || proc_lit == nullptr || proc_lit->kind != ::Ast_ProcLit || proc_lit->ProcLit.body == nullptr) {
			return;
		}

		::Ast *body = proc_lit->ProcLit.body;
		SourcePos bpos = make_ast_pos(body);

		if (ctx.fn->is_pure_ghost_spec()) {
			if (ctx.fn->returns.size() != 1) {
				report_error(ctx.fn->pos, "#ghost #pure procedure '" + ctx.fn->name + "' must have exactly 1 return value");
				return;
			}
			ctx.in_contract = true;
			std::vector<::Ast *> queue;
			if (body->kind == ::Ast_BlockStmt) {
				for (isize i = 0; i < body->BlockStmt.stmts.count; i++) {
					queue.push_back(body->BlockStmt.stmts[i]);
				}
			} else {
				queue.push_back(body);
			}
			std::unordered_map<std::string, ExprPtr> env;
			ExprPtr spec_e = lower_spec_queue(&ctx, queue, 0, env, ctx.fn->returns[0].type);
			prog->funcs[fn_idx].spec_body = spec_e;
			ctx.in_contract = false;
			return;
		}

		if (ctx.fn->is_pure && ctx.fn->returns.size() == 1) {
			bool prev_sup = suppress_errors;
			suppress_errors = true;
			FuncCtx sctx = ctx;
			sctx.in_contract = true;
			std::vector<::Ast *> queue;
			if (body->kind == ::Ast_BlockStmt) {
				for (isize i = 0; i < body->BlockStmt.stmts.count; i++) {
					queue.push_back(body->BlockStmt.stmts[i]);
				}
			}
			std::unordered_map<std::string, ExprPtr> env;
			ExprPtr spec_e = lower_spec_queue(&sctx, queue, 0, env, ctx.fn->returns[0].type);
			suppress_errors = prev_sup;
			if (spec_e) {
				prog->funcs[fn_idx].spec_body = spec_e;
			}
		}

		if (!ctx.fn->is_target) {
			return;
		}
		func_idx_to_entity[fn_idx] = e;
	}

	bool lower_body_for_func(size_t fn_idx) {
		std::unordered_map<size_t, ::Entity *>::const_iterator eit = func_idx_to_entity.find(fn_idx);
		if (eit == func_idx_to_entity.end() || eit->second == nullptr) {
			return true;
		}
		::Entity *e = eit->second;
		::Ast *proc_lit = (e->decl_info != nullptr) ? e->decl_info->proc_lit : nullptr;
		if (fn_idx >= prog->funcs.size()) return true;
		Func &fn = prog->funcs[fn_idx];
		if (!fn.is_target || fn.is_trusted || fn.is_pure_ghost_spec() || !fn.has_body ||
		    proc_lit == nullptr || proc_lit->kind != ::Ast_ProcLit || proc_lit->ProcLit.body == nullptr) {
			return true;
		}

		FuncCtx ctx;
		ctx.fn = &prog->funcs[fn_idx];
		ctx.proc_entity = e;
		ctx.is_wrapping = ctx.fn->is_wrapping;

		::Type *pt = e->type != nullptr ? ::base_type(e->type) : nullptr;
		std::vector<::Ast *> param_type_asts;
		if (proc_lit->ProcLit.type != nullptr && proc_lit->ProcLit.type->kind == ::Ast_ProcType &&
		    proc_lit->ProcLit.type->ProcType.params != nullptr) {
			::Ast *fl = proc_lit->ProcLit.type->ProcType.params;
			for (isize i = 0; i < fl->FieldList.list.count; i++) {
				::Ast *af = fl->FieldList.list[i];
				if (af == nullptr || af->kind != ::Ast_Field) continue;
				isize n = af->Field.names.count > 0 ? af->Field.names.count : 1;
				for (isize k = 0; k < n; k++) param_type_asts.push_back(af->Field.type);
			}
		}
		for (size_t i = 0; i < ctx.fn->params.size(); i++) {
			const Param &p = ctx.fn->params[i];
			ctx.local_vars[p.name] = p.type;
			if (p.is_mut_ref) ctx.pointer_vars.insert(p.name);
			if (p.refinement) ctx.local_refinements[p.name] = p.refinement;
			if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.params != nullptr &&
			    (isize)i < pt->Proc.params->Tuple.variables.count) {
				::Type *pot = pt->Proc.params->Tuple.variables[(isize)i]->type;
				ctx.local_odin_types[p.name] = pot;
				if (i < param_type_asts.size() && param_type_asts[i] != nullptr) {
					ExprPtr eref, kref;
					extract_container_elem_refinements(pot, param_type_asts[i], p.type, &eref, &kref, &ctx);
					if (eref) ctx.local_elem_refinements[p.name] = eref;
					if (kref) ctx.local_key_refinements[p.name] = kref;
				}
			}
		}
		for (size_t i = 0; i < ctx.fn->returns.size(); i++) {
			const Param &r = ctx.fn->returns[i];
			ctx.local_vars[r.name] = r.type;
			if (r.refinement) ctx.local_refinements[r.name] = r.refinement;
			if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.results != nullptr &&
			    (isize)i < pt->Proc.results->Tuple.variables.count) {
				ctx.local_odin_types[r.name] = pt->Proc.results->Tuple.variables[(isize)i]->type;
			}
		}

		::Ast *body = proc_lit->ProcLit.body;
		SourcePos bpos = make_ast_pos(body);
		tmp_counter = 0;
		anon_counter = 0;
		std::vector<StmtPtr> body_stmts;
		if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.has_named_results) {
			for (size_t i = 0; i < ctx.fn->returns.size(); i++) {
				const Param &r = ctx.fn->returns[i];
				body_stmts.push_back(make_assign_stmt(r.name, r.type, make_default_expr(prog, r.type, bpos), bpos));
			}
		}
		lower_stmt(&ctx, body, &body_stmts);
		prog->funcs[fn_idx].body = make_seq_stmt(body_stmts, bpos);
		return errors == nullptr || errors->empty();
	}

	void flush_deferred_ext() {
		while (deferred_ext_flushed < deferred_ext_procs.size()) {
			::Entity *ext_e = deferred_ext_procs[deferred_ext_flushed++];
			(void)lower_func_signature(ext_e, true, false);
		}
	}

	bool run_headers() {
		if (checker == nullptr || prog == nullptr) {
			return false;
		}

		std::vector<::Entity *> verified_types;
		std::unordered_set<::Entity *> seen_entities;

		std::function<void(::Entity *)> inspect_entity = [&](::Entity *e) {
			if (e == nullptr || !seen_entities.insert(e).second) return;
			if (e->file == nullptr || !::verify_file_enabled(e->file)) return;
			if (e->kind == ::Entity_TypeName) {
				verified_types.push_back(e);
			} else if (e->kind == ::Entity_Procedure) {
				if (e->Procedure.is_foreign) return;
				::Type *pt = e->type != nullptr ? ::base_type(e->type) : nullptr;
				if (pt != nullptr && pt->kind == ::Type_Proc && pt->Proc.is_polymorphic && !pt->Proc.is_poly_specialized) {
					if (e->Procedure.gen_procs != nullptr) {
						for (isize gi = 0; gi < e->Procedure.gen_procs->procs.count; gi++) {
							inspect_entity(e->Procedure.gen_procs->procs[gi]);
						}
					}
					return;
				}
				if (verified_proc_set.insert(e).second) {
					verified_procs.push_back(e);
				}
			}
		};

		for (isize i = 0; i < checker->info.entities.count; i++) {
			inspect_entity(checker->info.entities[i]);
		}

		for (auto const &entry : checker->info.files) {
			::AstFile *f = entry.value;
			if (f == nullptr || !::verify_file_enabled(f) || f->scope == nullptr) continue;
			for (auto const &slot : f->scope->elements) {
				if (slot.value != nullptr) {
					inspect_entity(slot.value);
				}
			}
		}

		auto entity_pos_less = [](::Entity *a, ::Entity *b) -> bool {
			::TokenPos pa = a->token.pos;
			::TokenPos pb = b->token.pos;
			if (pa.file_id != pb.file_id) {
				::String fa = ::get_file_path_string(pa.file_id);
				::String fb = ::get_file_path_string(pb.file_id);
				isize min_len = fa.len < fb.len ? fa.len : fb.len;
				int cmp = min_len > 0 ? memcmp(fa.text, fb.text, (size_t)min_len) : 0;
				if (cmp != 0) return cmp < 0;
				return fa.len < fb.len;
			}
			if (pa.line != pb.line) return pa.line < pb.line;
			if (pa.column != pb.column) return pa.column < pb.column;
			::String na = a->token.string;
			::String nb = b->token.string;
			isize min_len = na.len < nb.len ? na.len : nb.len;
			int cmp = min_len > 0 ? memcmp(na.text, nb.text, (size_t)min_len) : 0;
			if (cmp != 0) return cmp < 0;
			if (na.len != nb.len) return na.len < nb.len;
			if (a->type != nullptr && b->type != nullptr && a->type != b->type) {
				::gbString sa = ::type_to_string(a->type);
				::gbString sb = ::type_to_string(b->type);
				int tcmp = strcmp(sa, sb);
				::gb_string_free(sa);
				::gb_string_free(sb);
				if (tcmp != 0) return tcmp < 0;
			}
			return false;
		};
		std::sort(verified_types.begin(), verified_types.end(), entity_pos_less);
		std::sort(verified_procs.begin(), verified_procs.end(), entity_pos_less);

		for (size_t i = 0; i < verified_types.size(); i++) {
			::Entity *te = verified_types[i];
			if (te->type == nullptr) continue;
			::Type *bt = ::base_type(te->type);
			if (bt != nullptr && bt->kind == ::Type_Struct && bt->Struct.is_polymorphic && !bt->Struct.is_poly_specialized) continue;
			if (bt != nullptr && bt->kind == ::Type_Union && bt->Union.is_polymorphic && !bt->Union.is_poly_specialized) continue;
			if (bt != nullptr && (bt->kind == ::Type_Struct || bt->kind == ::Type_Enum || bt->kind == ::Type_Union)) {
				(void)lower_type(te->type, make_pos(te->token.pos));
			}
		}

		auto is_target_pkg = [](::AstPackage *pkg) -> bool {
			if (pkg == nullptr) return false;
			if (global_verify_config.transitive) return true;
			return pkg->kind == ::Package_Init || pkg->is_extra;
		};

		for (size_t i = 0; i < verified_procs.size(); i++) {
			bool target = is_target_pkg(verified_procs[i]->pkg);
			(void)lower_func_signature(verified_procs[i], false, target);
		}

		for (size_t i = 0; i < verified_procs.size(); i++) {
			lower_func_clauses_and_body(verified_procs[i]);
		}

		flush_deferred_ext();
		return errors == nullptr || errors->empty();
	}

	bool run_all_bodies() {
		for (size_t i = 0; i < prog->funcs.size(); i++) {
			if (prog->funcs[i].is_target) {
				if (!lower_body_for_func(i)) return false;
			}
		}
		flush_deferred_ext();
		return errors == nullptr || errors->empty();
	}
};

} // namespace lower_impl

LowerSession::~LowerSession() {
	if (impl != nullptr) {
		delete (lower_impl::Lowerer *)impl;
		impl = nullptr;
	}
}

bool lower_session_begin(LowerSession *sess, Checker *c, VerifyState *vs, Program *out, std::vector<std::string> *errors) {
	if (sess == nullptr) return false;
	if (sess->impl != nullptr) {
		delete (lower_impl::Lowerer *)sess->impl;
		sess->impl = nullptr;
	}
	lower_impl::Lowerer *l = new lower_impl::Lowerer(c, vs, out, errors);
	sess->impl = l;
	return l->run_headers();
}

bool lower_session_lower_body(LowerSession *sess, size_t func_idx) {
	if (sess == nullptr || sess->impl == nullptr) return false;
	return ((lower_impl::Lowerer *)sess->impl)->lower_body_for_func(func_idx);
}

void lower_session_flush_ext(LowerSession *sess) {
	if (sess == nullptr || sess->impl == nullptr) return;
	((lower_impl::Lowerer *)sess->impl)->flush_deferred_ext();
}

bool lower_program(Checker *c, VerifyState *vs, Program *out, std::vector<std::string> *errors) {
	LowerSession sess;
	if (!lower_session_begin(&sess, c, vs, out, errors)) return false;
	return ((lower_impl::Lowerer *)sess.impl)->run_all_bodies();
}

} // namespace vir
} // namespace odin_verify
