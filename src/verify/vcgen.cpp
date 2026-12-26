#include "vcgen.hpp"

#include <algorithm>
#include <functional>
#include <stdint.h>
#include <stdio.h>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace odin_verify {
namespace vir {
namespace vcgen_impl {

typedef std::unordered_map<std::string, ExprPtr> VarEnv;

static const Type &unwrap_ref(const Type &t) {
	const Type *cur = &t;
	while (cur->kind == TY_REF && cur->elem) {
		cur = cur->elem.get();
	}
	return *cur;
}

static bool is_lit_true(const ExprPtr &e) {
	return e && e->kind == EX_BOOL_LIT && e->bool_val;
}

static bool is_lit_false(const ExprPtr &e) {
	return e && e->kind == EX_BOOL_LIT && !e->bool_val;
}

static bool str_vec_contains(const std::vector<std::string> &v, const std::string &s) {
	for (size_t i = 0; i < v.size(); i++) {
		if (v[i] == s) return true;
	}
	return false;
}

static ExprPtr subst_expr_rec(
	const ExprPtr &e,
	const VarEnv &var_env,
	const VarEnv &old_env,
	const std::unordered_set<std::string> &bound,
	std::unordered_map<const Expr *, ExprPtr> *memo
) {
	if (!e) return nullptr;
	if (memo != nullptr && bound.empty()) {
		std::unordered_map<const Expr *, ExprPtr>::const_iterator mit = memo->find(e.get());
		if (mit != memo->end()) return mit->second;
	}

	ExprPtr res = e;
	switch (e->kind) {
	case EX_VAR: {
		if (bound.count(e->name) > 0) {
			res = e;
		} else {
			VarEnv::const_iterator it = var_env.find(e->name);
			res = (it != var_env.end() && it->second) ? it->second : e;
		}
		break;
	}
	case EX_OLD: {
		if (e->args.size() == 1) {
			res = subst_expr_rec(e->args[0], old_env, old_env, bound, nullptr);
		}
		break;
	}
	case EX_FORALL:
	case EX_EXISTS: {
		ExprPtr ne = std::make_shared<Expr>(*e);
		std::unordered_set<std::string> inner_bound = bound;
		inner_bound.insert(e->binder);
		if (e->is_range_quant && e->args.size() >= 3) {
			ne->args[0] = subst_expr_rec(e->args[0], var_env, old_env, bound, memo);
			ne->args[1] = subst_expr_rec(e->args[1], var_env, old_env, bound, memo);
			ne->args[2] = subst_expr_rec(e->args[2], var_env, old_env, inner_bound, nullptr);
		} else if (!e->args.empty()) {
			for (size_t i = 0; i < e->args.size(); i++) {
				ne->args[i] = subst_expr_rec(e->args[i], var_env, old_env, inner_bound, nullptr);
			}
		}
		for (size_t ti = 0; ti < ne->triggers.size(); ti++) {
			for (size_t tj = 0; tj < ne->triggers[ti].size(); tj++) {
				ne->triggers[ti][tj] = subst_expr_rec(ne->triggers[ti][tj], var_env, old_env, inner_bound, nullptr);
			}
		}
		res = ne;
		break;
	}
	case EX_BOOL_LIT:
	case EX_BV_LIT:
	case EX_INT_LIT:
	case EX_ANY:
	case EX_LEN_CONST:
		res = e;
		break;
	case EX_STRUCT_GET: {
		if (e->args.size() == 1) {
			ExprPtr base = subst_expr_rec(e->args[0], var_env, old_env, bound, memo);
			while (base) {
				if (base->kind == EX_STRUCT_SET && base->args.size() == 2) {
					if (base->field_or_callee == e->field_or_callee) {
						if (base->args[1] && base->args[1]->type.equals(e->type)) {
							res = base->args[1];
							goto subst_done;
						}
						break;
					}
					base = base->args[0];
					continue;
				}
				if (base->kind == EX_STRUCT_MK && base->field_names.size() == base->args.size()) {
					for (size_t fi = 0; fi < base->field_names.size(); fi++) {
						if (base->field_names[fi] == e->field_or_callee && base->args[fi] &&
						    base->args[fi]->type.equals(e->type)) {
							res = base->args[fi];
							goto subst_done;
						}
					}
				}
				break;
			}
			ExprPtr ne = std::make_shared<Expr>(*e);
			ne->args[0] = base;
			res = ne;
		}
		break;
	}
	case EX_STRUCT_SET: {
		if (e->args.size() == 2) {
			ExprPtr base = subst_expr_rec(e->args[0], var_env, old_env, bound, memo);
			ExprPtr val = subst_expr_rec(e->args[1], var_env, old_env, bound, memo);
			while (base && base->kind == EX_STRUCT_SET && base->args.size() == 2 &&
			       base->field_or_callee == e->field_or_callee) {
				base = base->args[0];
			}
			ExprPtr ne = std::make_shared<Expr>(*e);
			ne->args[0] = base;
			ne->args[1] = val;
			res = ne;
		}
		break;
	}
	case EX_SLICE_LEN:
	case EX_SLICE_CAP: {
		if (e->args.size() == 1) {
			ExprPtr base = subst_expr_rec(e->args[0], var_env, old_env, bound, memo);
			while (base && base->kind == EX_SLICE_SET && base->args.size() == 3) {
				base = base->args[0];
			}
			ExprPtr ne = std::make_shared<Expr>(*e);
			ne->args[0] = base;
			res = ne;
		}
		break;
	}
	case EX_UNARY:
	case EX_BINARY:
	case EX_ITE:
	case EX_CAST:
	case EX_MATH_INT:
	case EX_STRUCT_MK:
	case EX_SLICE_GET:
	case EX_SLICE_SET:
	case EX_SLICE_SUB:
	case EX_SLICE_MK:
	case EX_MAP_MK:
	case EX_MAP_LEN:
	case EX_MAP_HAS:
	case EX_MAP_GET:
	case EX_MAP_SET:
	case EX_MAP_DEL:
	case EX_BITSET_IN:
	case EX_SPEC_CALL:
	case EX_NO_OVERFLOW:
	case EX_UNION_MK:
	case EX_UNION_TAG:
	case EX_UNION_GET: {
		if (!e->args.empty()) {
			ExprPtr ne = std::make_shared<Expr>(*e);
			for (size_t i = 0; i < e->args.size(); i++) {
				ne->args[i] = subst_expr_rec(e->args[i], var_env, old_env, bound, memo);
			}
			res = ne;
		}
		break;
	}
	}
subst_done:
	if (memo != nullptr && bound.empty()) {
		(*memo)[e.get()] = res;
	}
	return res;
}

static ExprPtr subst_expr(const ExprPtr &e, const VarEnv &var_env, const VarEnv &old_env) {
	std::unordered_set<std::string> empty_bound;
	std::unordered_map<const Expr *, ExprPtr> memo;
	return subst_expr_rec(e, var_env, old_env, empty_bound, &memo);
}

static ExprPtr combine_balanced(const std::vector<ExprPtr> &terms, BinaryOp op, size_t lo, size_t hi) {
	if (hi - lo == 1) return terms[lo];
	size_t mid = lo + (hi - lo) / 2;
	ExprPtr l = combine_balanced(terms, op, lo, mid);
	ExprPtr r = combine_balanced(terms, op, mid, hi);
	return make_binary(op, l, r, Type::make_bool());
}

static ExprPtr conjoin_all(const std::vector<ExprPtr> &items) {
	std::vector<ExprPtr> filtered;
	filtered.reserve(items.size());
	for (size_t i = 0; i < items.size(); i++) {
		if (!items[i] || is_lit_true(items[i])) continue;
		if (is_lit_false(items[i])) return items[i];
		filtered.push_back(items[i]);
	}
	if (filtered.empty()) return make_bool(true);
	return combine_balanced(filtered, BOP_AND, 0, filtered.size());
}

static ExprPtr disjoin_all(const std::vector<ExprPtr> &items) {
	std::vector<ExprPtr> filtered;
	filtered.reserve(items.size());
	for (size_t i = 0; i < items.size(); i++) {
		if (!items[i] || is_lit_false(items[i])) continue;
		if (is_lit_true(items[i])) return items[i];
		filtered.push_back(items[i]);
	}
	if (filtered.empty()) return make_bool(false);
	return combine_balanced(filtered, BOP_OR, 0, filtered.size());
}

static ExprPtr make_ge_zero(const ExprPtr &e, const SourcePos &pos) {
	if (!e) return make_bool(true, pos);
	const Type &t = unwrap_ref(e->type);
	if (t.kind == TY_MATH_INT) {
		return make_binary(BOP_INT_GE, e, make_int_lit("0", pos), Type::make_bool(), false, pos);
	}
	if (t.kind == TY_BV || t.kind == TY_ENUM) {
		if (!t.is_signed) {
			return make_bool(true, pos);
		}
		uint32_t w = t.bv_width > 0 ? t.bv_width : 64;
		return make_binary(BOP_SGE, e, make_bv(0, 0, w, true, pos), Type::make_bool(), false, pos);
	}
	return make_bool(true, pos);
}

static ExprPtr make_strictly_less(const ExprPtr &a, const ExprPtr &b, const SourcePos &pos) {
	if (!a || !b) return make_bool(true, pos);
	const Type &t = unwrap_ref(a->type);
	if (t.kind == TY_MATH_INT) {
		return make_binary(BOP_INT_LT, a, b, Type::make_bool(), false, pos);
	}
	if (t.kind == TY_BV || t.kind == TY_ENUM) {
		BinaryOp op = t.is_signed ? BOP_SLT : BOP_ULT;
		return make_binary(op, a, b, Type::make_bool(), false, pos);
	}
	return make_binary(BOP_INT_LT, a, b, Type::make_bool(), false, pos);
}

static void collect_assigned_vars_stmt(
	const Program &prog,
	const StmtPtr &s,
	std::unordered_map<std::string, Type> *out_types
);

static void collect_assigned_vars_list(
	const Program &prog,
	const std::vector<StmtPtr> &stmts,
	std::unordered_map<std::string, Type> *out_types
) {
	for (size_t i = 0; i < stmts.size(); i++) {
		collect_assigned_vars_stmt(prog, stmts[i], out_types);
	}
}

static void collect_assigned_vars_stmt(
	const Program &prog,
	const StmtPtr &s,
	std::unordered_map<std::string, Type> *out_types
) {
	if (!s) return;
	switch (s->kind) {
	case ST_ASSIGN:
		if (!s->target_var.empty()) {
			Type t = s->target_type;
			if (t.kind == TY_UNIT && s->expr) {
				t = s->expr->type;
			}
			if (out_types->find(s->target_var) == out_types->end() || (*out_types)[s->target_var].kind == TY_UNIT) {
				(*out_types)[s->target_var] = t;
			}
			if (t.kind == TY_REF) {
				(*out_types)[s->target_var + "$is_nil"] = Type::make_bool();
			}
		}
		break;
	case ST_HAVOC:
	case ST_SORT:
		if (!s->target_var.empty()) {
			if (out_types->find(s->target_var) == out_types->end() || (*out_types)[s->target_var].kind == TY_UNIT) {
				(*out_types)[s->target_var] = s->target_type;
			}
			if (s->kind == ST_HAVOC && s->target_type.kind == TY_REF) {
				(*out_types)[s->target_var + "$is_nil"] = Type::make_bool();
			}
		}
		break;
	case ST_CALL: {
		const Func *callee = prog.find_func(s->callee);
		for (size_t i = 0; i < s->call_rets.size(); i++) {
			if (s->call_rets[i].empty()) continue;
			Type rt = Type::make_unit();
			if (callee && i < callee->returns.size()) {
				rt = callee->returns[i].type;
			} else if (s->call_rets.size() == 1 && s->target_type.kind != TY_UNIT) {
				rt = s->target_type;
			}
			if (out_types->find(s->call_rets[i]) == out_types->end() || (*out_types)[s->call_rets[i]].kind == TY_UNIT) {
				(*out_types)[s->call_rets[i]] = rt;
			}
			if (rt.kind == TY_REF) {
				(*out_types)[s->call_rets[i] + "$is_nil"] = Type::make_bool();
			}
		}
		if (callee) {
			for (size_t i = 0; i < callee->params.size() && i < s->call_args.size(); i++) {
				const Param &cp = callee->params[i];
				bool is_mut = !callee->is_pure && (cp.is_mut_ref ||
					str_vec_contains(callee->modifies, cp.name) ||
					str_vec_contains(callee->grows, cp.name));
				if (is_mut && s->call_args[i] && s->call_args[i]->kind == EX_VAR && !s->call_args[i]->name.empty()) {
					const std::string &av = s->call_args[i]->name;
					if (out_types->find(av) == out_types->end() || (*out_types)[av].kind == TY_UNIT) {
						(*out_types)[av] = cp.type;
					}
				}
			}
		}
		for (size_t i = 0; i < s->modified_vars.size(); i++) {
			if (!s->modified_vars[i].empty() && out_types->find(s->modified_vars[i]) == out_types->end()) {
				(*out_types)[s->modified_vars[i]] = Type::make_unit();
			}
		}
		break;
	}
	case ST_SEQ:
		collect_assigned_vars_list(prog, s->body, out_types);
		break;
	case ST_BRANCH:
	case ST_NONDET_BRANCH:
	case ST_OOM_CHECK:
		collect_assigned_vars_list(prog, s->body, out_types);
		collect_assigned_vars_list(prog, s->else_body, out_types);
		break;
	case ST_LOOP:
		for (size_t i = 0; i < s->modified_vars.size(); i++) {
			if (!s->modified_vars[i].empty() && out_types->find(s->modified_vars[i]) == out_types->end()) {
				(*out_types)[s->modified_vars[i]] = Type::make_unit();
			}
		}
		collect_assigned_vars_list(prog, s->body, out_types);
		collect_assigned_vars_list(prog, s->else_body, out_types);
		break;
	case ST_ASSUME:
	case ST_ASSERT:
	case ST_RETURN:
		break;
	}
}

struct SymState {
	VarEnv var_env;
	std::unordered_map<std::string, Type> var_types;
	std::vector<ExprPtr> path_conds;
	std::vector<ExprPtr> local_assumes;
	std::vector<std::string> revealed_funcs;
	bool returned;
	bool broken;
	bool continued;

	SymState() : returned(false), broken(false), continued(false) {}

	bool is_exited() const {
		return returned || broken || continued;
	}

	void add_assume(const ExprPtr &e) {
		if (!e || is_lit_true(e)) return;
		path_conds.push_back(e);
		local_assumes.push_back(e);
	}
};

struct VcGenerator {
	const Program &prog;
	const Func &fn;
	std::vector<VC> *out;
	std::vector<std::pair<std::string, Type>> declared_vars;
	std::unordered_set<std::string> declared_names;
	VarEnv old_env;
	uint64_t fresh_counter;
	std::unordered_map<std::string, std::unordered_set<std::string>> fn_read_fields;
	std::unordered_set<std::string> fn_whole_structs;

	VcGenerator(const Program &p, const Func &f, std::vector<VC> *o)
		: prog(p), fn(f), out(o), fresh_counter(0) {}

	void scan_expr_fields(const ExprPtr &e, std::unordered_set<const Expr *> *vis) {
		if (!e || !vis->insert(e.get()).second) return;
		if (e->kind == EX_STRUCT_GET && !e->args.empty() && e->args[0]) {
			const Type &st = unwrap_ref(e->args[0]->type);
			if (st.kind == TY_STRUCT && !st.name.empty() && !e->field_or_callee.empty()) {
				fn_read_fields[st.name].insert(e->field_or_callee);
			}
		} else if (e->kind == EX_BINARY && (e->bop == BOP_EQ || e->bop == BOP_NE) && e->args.size() == 2) {
			for (size_t i = 0; i < 2; i++) {
				if (e->args[i]) {
					const Type &st = unwrap_ref(e->args[i]->type);
					if (st.kind == TY_STRUCT && !st.name.empty()) {
						fn_whole_structs.insert(st.name);
					}
				}
			}
		} else if (e->kind == EX_SPEC_CALL) {
			for (size_t i = 0; i < e->args.size(); i++) {
				if (e->args[i]) {
					const Type &st = unwrap_ref(e->args[i]->type);
					if (st.kind == TY_STRUCT && !st.name.empty()) {
						fn_whole_structs.insert(st.name);
					}
				}
			}
		}
		for (size_t i = 0; i < e->args.size(); i++) {
			scan_expr_fields(e->args[i], vis);
		}
	}

	void scan_stmt_fields(const StmtPtr &s, std::unordered_set<const Expr *> *vis) {
		if (!s) return;
		scan_expr_fields(s->expr, vis);
		scan_expr_fields(s->obligation.formula, vis);
		for (size_t i = 0; i < s->invariants.size(); i++) scan_expr_fields(s->invariants[i], vis);
		for (size_t i = 0; i < s->decreases.size(); i++) scan_expr_fields(s->decreases[i], vis);
		for (size_t i = 0; i < s->call_args.size(); i++) scan_expr_fields(s->call_args[i], vis);
		for (size_t i = 0; i < s->body.size(); i++) scan_stmt_fields(s->body[i], vis);
		for (size_t i = 0; i < s->else_body.size(); i++) scan_stmt_fields(s->else_body[i], vis);
	}

	void init_fn_read_fields() {
		std::unordered_set<const Expr *> vis;
		for (size_t i = 0; i < fn.preconditions.size(); i++) scan_expr_fields(fn.preconditions[i], &vis);
		for (size_t i = 0; i < fn.postconditions.size(); i++) scan_expr_fields(fn.postconditions[i], &vis);
		for (size_t i = 0; i < fn.decreases.size(); i++) scan_expr_fields(fn.decreases[i], &vis);
		for (size_t i = 0; i < fn.params.size(); i++) scan_expr_fields(fn.params[i].refinement, &vis);
		for (size_t i = 0; i < fn.returns.size(); i++) scan_expr_fields(fn.returns[i].refinement, &vis);
		scan_stmt_fields(fn.body, &vis);
		std::vector<std::string> snames;
		for (std::unordered_map<std::string, std::unordered_set<std::string>>::const_iterator it = fn_read_fields.begin(); it != fn_read_fields.end(); ++it) {
			snames.push_back(it->first);
		}
		for (size_t i = 0; i < snames.size(); i++) {
			const StructDef *sd = prog.find_struct(snames[i]);
			if (!sd) continue;
			for (size_t k = 0; k < sd->invariants.size(); k++) scan_expr_fields(sd->invariants[k], &vis);
			for (size_t k = 0; k < sd->fields.size(); k++) scan_expr_fields(sd->fields[k].refinement, &vis);
		}
	}

	bool is_field_needed_for_frame(const std::string &struct_name, const std::string &field_name) const {
		if (fn_whole_structs.count(struct_name) > 0) return true;
		std::unordered_map<std::string, std::unordered_set<std::string>>::const_iterator it = fn_read_fields.find(struct_name);
		if (it == fn_read_fields.end()) return false;
		return it->second.count(field_name) > 0;
	}

	std::string proc_display_name() const {
		return fn.qualified_name.empty() ? fn.name : fn.qualified_name;
	}

	void declare_var(const std::string &name, const Type &t) {
		if (name.empty()) return;
		if (declared_names.insert(name).second) {
			declared_vars.push_back(std::make_pair(name, t));
		}
	}

	ExprPtr make_fresh_var(const std::string &base, const char *tag, const Type &t, const SourcePos &pos = SourcePos()) {
		uint64_t id = ++fresh_counter;
		char buf[64];
		snprintf(buf, sizeof(buf), "#%s%llu", tag, (unsigned long long)id);
		std::string name = (base.empty() ? std::string("v") : base) + std::string(buf);
		declare_var(name, t);
		return make_var(name, t, pos);
	}

	void emit_vc(const Obligation &ob_in, const ExprPtr &goal, const SymState &st) {
		if (!goal || is_lit_true(goal)) {
			return;
		}
		VC vc;
		vc.obligation = ob_in;
		if (vc.obligation.proc_name.empty()) {
			vc.obligation.proc_name = proc_display_name();
		}
		if (vc.obligation.pos.file.empty()) {
			vc.obligation.pos = fn.pos;
		}
		if (vc.obligation.label.empty()) {
			vc.obligation.label = expr_to_string(goal);
		}
		vc.env = declared_vars;
		vc.assumptions = st.path_conds;
		vc.goal = goal;
		vc.revealed_funcs = st.revealed_funcs;
		out->push_back(std::move(vc));
	}

	void collect_struct_invariants(
		const ExprPtr &val,
		const Type &t_in,
		const VarEnv &base_env,
		std::vector<ExprPtr> *out,
		int depth
	) {
		if (!val || !out || depth > 3) return;
		const Type &t = unwrap_ref(t_in);
		if (t.kind != TY_STRUCT) return;
		const StructDef *sd = prog.find_struct(t.name);
		if (!sd) return;
		std::string binder = sd->binder.empty() ? std::string("it") : sd->binder;
		for (size_t i = 0; i < sd->invariants.size(); i++) {
			if (!sd->invariants[i]) continue;
			VarEnv inv_env = base_env;
			inv_env[binder] = val;
			if (binder != "it") inv_env["it"] = val;
			out->push_back(subst_expr(sd->invariants[i], inv_env, old_env));
		}
		for (size_t i = 0; i < sd->fields.size(); i++) {
			const FieldDef &fd = sd->fields[i];
			ExprPtr fval = make_struct_get(val, fd.name, fd.type);
			if (fd.refinement) {
				VarEnv fenv = base_env;
				for (size_t j = 0; j < i; j++) {
					const FieldDef &prev = sd->fields[j];
					if (!prev.name.empty()) {
						fenv[prev.name] = make_struct_get(val, prev.name, prev.type);
					}
				}
				fenv["it"] = fval;
				if (!fd.name.empty()) fenv[fd.name] = fval;
				out->push_back(subst_expr(fd.refinement, fenv, old_env));
			}
			if (unwrap_ref(fd.type).kind == TY_STRUCT) {
				collect_struct_invariants(fval, fd.type, base_env, out, depth + 1);
			}
		}
	}

	void assume_slice_elem_invariants(SymState *st, const ExprPtr &val, const Type &elem_t, int depth) {
		if (!val || depth > 2) return;
		if (unwrap_ref(elem_t).kind != TY_STRUCT) return;
		std::string qname = "__ei_" + std::to_string(++fresh_counter);
		ExprPtr qvar = make_var(qname, Type::make_bv(64, true));
		ExprPtr elem_val = make_slice_get(val, qvar, elem_t);
		std::vector<ExprPtr> elem_invs;
		collect_struct_invariants(elem_val, elem_t, st->var_env, &elem_invs, 0);
		if (elem_invs.empty()) return;
		ExprPtr body = conjoin_all(elem_invs);
		ExprPtr q = std::make_shared<Expr>();
		q->kind = EX_FORALL;
		q->type = Type::make_bool();
		q->binder = qname;
		q->binder_type = Type::make_bv(64, true);
		q->is_range_quant = true;
		q->range_inclusive = false;
		q->args.push_back(make_bv(0, 0, 64, true));
		q->args.push_back(make_slice_len(val));
		q->args.push_back(body);
		st->add_assume(q);
	}

	void assume_type_invariants(SymState *st, const ExprPtr &val, const Type &t_in, int depth) {
		if (!val || depth > 4) return;
		const Type &t = unwrap_ref(t_in);
		switch (t.kind) {
		case TY_ENUM: {
			const EnumDef *ed = prog.find_enum(t.name);
			if (ed && !ed->variants.empty()) {
				std::vector<ExprPtr> choices;
				uint32_t w = ed->bv_width > 0 ? ed->bv_width : (t.bv_width > 0 ? t.bv_width : 64);
				for (size_t i = 0; i < ed->variants.size(); i++) {
					ExprPtr lit = make_bv(0, (uint64_t)ed->variants[i].value, w, ed->is_signed);
					choices.push_back(make_binary(BOP_EQ, val, lit, Type::make_bool()));
				}
				st->add_assume(disjoin_all(choices));
			}
			break;
		}
		case TY_SLICE: {
			ExprPtr zero = make_bv(0, 0, 64, true);
			st->add_assume(make_binary(BOP_SGE, make_slice_len(val), zero, Type::make_bool()));
			if (t.elem) {
				assume_slice_elem_invariants(st, val, *t.elem, depth + 1);
			}
			break;
		}
		case TY_DYN_ARRAY: {
			ExprPtr zero = make_bv(0, 0, 64, true);
			ExprPtr len_e = make_slice_len(val);
			ExprPtr cap_e = make_slice_cap(val);
			st->add_assume(make_binary(BOP_SGE, len_e, zero, Type::make_bool()));
			st->add_assume(make_binary(BOP_SGE, cap_e, len_e, Type::make_bool()));
			if (t.elem) {
				assume_slice_elem_invariants(st, val, *t.elem, depth + 1);
			}
			break;
		}
		case TY_STRUCT: {
			assume_type_invariants_struct_fields(st, val, t, depth);
			break;
		}
		case TY_UNION: {
			const UnionDef *ud = prog.find_union(t.name);
			if (ud && !ud->variants.empty()) {
				ExprPtr tag = std::make_shared<Expr>();
				tag->kind = EX_UNION_TAG;
				tag->type = Type::make_bv(32, false);
				tag->args.push_back(val);
				ExprPtr lim = make_bv(0, (uint64_t)ud->variants.size(), 32, false);
				st->add_assume(make_binary(BOP_ULT, tag, lim, Type::make_bool()));
				for (size_t vi = 0; vi < ud->variants.size(); vi++) {
					const Type &vt = ud->variants[vi];
					if (vt.kind == TY_UNIT) continue;
					ExprPtr vref = (vi < ud->variant_refinements.size()) ? ud->variant_refinements[vi] : nullptr;
					std::unordered_set<std::string> vis;
					bool has_struct_inv = type_has_user_invariants(vt, &vis);
					if (!vref && !has_struct_inv) continue;
					ExprPtr payload = std::make_shared<Expr>();
					payload->kind = EX_UNION_GET;
					payload->type = vt;
					payload->union_tag = (int)vi;
					payload->args.push_back(val);
					ExprPtr tag_eq = make_binary(BOP_EQ, tag, make_bv(0, (uint64_t)vi, 32, false), Type::make_bool());
					if (vref) {
						VarEnv venv = st->var_env;
						venv["it"] = payload;
						st->add_assume(make_binary(BOP_IMPLIES, tag_eq, subst_expr(vref, venv, old_env), Type::make_bool()));
					}
					if (has_struct_inv && unwrap_ref(vt).kind == TY_STRUCT) {
						std::vector<ExprPtr> sinvs;
						collect_struct_invariants(payload, vt, st->var_env, &sinvs, 0);
						for (size_t si = 0; si < sinvs.size(); si++) {
							st->add_assume(make_binary(BOP_IMPLIES, tag_eq, sinvs[si], Type::make_bool()));
						}
					}
				}
			}
			break;
		}
		case TY_FIXED_ARRAY: {
			if (t.elem && unwrap_ref(*t.elem).kind == TY_STRUCT && t.array_len > 0) {
				std::string qname = "__fi_" + std::to_string(++fresh_counter);
				ExprPtr qvar = make_var(qname, Type::make_bv(64, true));
				ExprPtr elem_val = make_slice_get(val, qvar, *t.elem);
				std::vector<ExprPtr> elem_invs;
				collect_struct_invariants(elem_val, *t.elem, st->var_env, &elem_invs, 0);
				if (!elem_invs.empty()) {
					ExprPtr body = conjoin_all(elem_invs);
					ExprPtr q = std::make_shared<Expr>();
					q->kind = EX_FORALL;
					q->type = Type::make_bool();
					q->binder = qname;
					q->binder_type = Type::make_bv(64, true);
					q->is_range_quant = true;
					q->range_inclusive = false;
					q->args.push_back(make_bv(0, 0, 64, true));
					q->args.push_back(make_bv(0, t.array_len, 64, true));
					q->args.push_back(body);
					st->add_assume(q);
				}
			}
			break;
		}
		case TY_MAP: {
			ExprPtr zero = make_bv(0, 0, 64, true);
			st->add_assume(make_binary(BOP_SGE, make_map_len(val), zero, Type::make_bool()));
			break;
		}
		case TY_BOOL:
		case TY_BV:
		case TY_MATH_INT:
		case TY_BIT_SET:
		case TY_FLOAT:
		case TY_REF:
		case TY_UNIT:
			break;
		}
	}

	bool type_has_user_invariants(const Type &t_in, std::unordered_set<std::string> *vis) const {
		const Type &t = unwrap_ref(t_in);
		switch (t.kind) {
		case TY_STRUCT: {
			if (!vis->insert(t.name).second) return false;
			const StructDef *sd = prog.find_struct(t.name);
			if (!sd) return false;
			if (!sd->invariants.empty()) return true;
			for (size_t i = 0; i < sd->fields.size(); i++) {
				if (sd->fields[i].refinement) return true;
				if (type_has_user_invariants(sd->fields[i].type, vis)) return true;
			}
			return false;
		}
		case TY_SLICE:
		case TY_DYN_ARRAY:
		case TY_FIXED_ARRAY:
			return t.elem && type_has_user_invariants(*t.elem, vis);
		default:
			return false;
		}
	}

	void assume_type_invariants_struct_fields(SymState *st, const ExprPtr &val, const Type &t_in, int depth) {
		const Type &t = unwrap_ref(t_in);
		if (t.kind != TY_STRUCT) return;
		const StructDef *sd = prog.find_struct(t.name);
		if (!sd) return;
		std::string binder = sd->binder.empty() ? std::string("it") : sd->binder;
		for (size_t i = 0; i < sd->invariants.size(); i++) {
			if (!sd->invariants[i]) continue;
			VarEnv inv_env = st->var_env;
			inv_env[binder] = val;
			if (binder != "it") inv_env["it"] = val;
			st->add_assume(subst_expr(sd->invariants[i], inv_env, old_env));
		}
		for (size_t i = 0; i < sd->fields.size(); i++) {
			const FieldDef &fd = sd->fields[i];
			std::unordered_set<std::string> vis;
			bool has_user = (fd.refinement != nullptr) || type_has_user_invariants(fd.type, &vis);
			if (!has_user) continue;
			ExprPtr fval = make_struct_get(val, fd.name, fd.type);
			if (fd.refinement) {
				VarEnv fenv = st->var_env;
				for (size_t j = 0; j < i; j++) {
					const FieldDef &prev = sd->fields[j];
					if (!prev.name.empty()) {
						fenv[prev.name] = make_struct_get(val, prev.name, prev.type);
					}
				}
				fenv["it"] = fval;
				if (!fd.name.empty()) fenv[fd.name] = fval;
				st->add_assume(subst_expr(fd.refinement, fenv, old_env));
			}
			const Type &ft = unwrap_ref(fd.type);
			if (ft.kind == TY_STRUCT || ft.kind == TY_SLICE || ft.kind == TY_DYN_ARRAY || ft.kind == TY_FIXED_ARRAY || ft.kind == TY_UNION) {
				assume_type_invariants(st, fval, ft, depth + 1);
			}
		}
	}

	void assert_struct_invariants(
		const SymState &st,
		const ExprPtr &val,
		const Type &t_in,
		const SourcePos &pos,
		const std::string &label_prefix,
		int depth
	) {
		if (!val || depth > 4) return;
		const Type &t = unwrap_ref(t_in);
		if (t.kind != TY_STRUCT) return;
		const StructDef *sd = prog.find_struct(t.name);
		if (!sd) return;

		std::string binder = sd->binder.empty() ? std::string("it") : sd->binder;
		for (size_t i = 0; i < sd->invariants.size(); i++) {
			if (!sd->invariants[i]) continue;
			VarEnv inv_env = st.var_env;
			inv_env[binder] = val;
			if (binder != "it") inv_env["it"] = val;
			ExprPtr goal = subst_expr(sd->invariants[i], inv_env, old_env);
			Obligation ob;
			ob.kind = OB_STRUCT_INV;
			ob.proc_name = proc_display_name();
			ob.pos = pos.file.empty() ? fn.pos : pos;
			ob.label = label_prefix + " struct invariant " + expr_to_string(sd->invariants[i]);
			emit_vc(ob, goal, st);
		}
		for (size_t i = 0; i < sd->fields.size(); i++) {
			const FieldDef &fd = sd->fields[i];
			ExprPtr fval = make_struct_get(val, fd.name, fd.type, pos);
			if (fd.refinement) {
				VarEnv fenv = st.var_env;
				for (size_t j = 0; j < i; j++) {
					const FieldDef &prev = sd->fields[j];
					if (!prev.name.empty()) {
						fenv[prev.name] = make_struct_get(val, prev.name, prev.type, pos);
					}
				}
				fenv["it"] = fval;
				if (!fd.name.empty()) fenv[fd.name] = fval;
				ExprPtr goal = subst_expr(fd.refinement, fenv, old_env);
				Obligation ob;
				ob.kind = OB_TYPE_REFINE;
				ob.proc_name = proc_display_name();
				ob.pos = pos.file.empty() ? fn.pos : pos;
				ob.label = label_prefix + "." + fd.name + " refinement " + expr_to_string(fd.refinement);
				emit_vc(ob, goal, st);
			}
			if (unwrap_ref(fd.type).kind == TY_STRUCT) {
				assert_struct_invariants(st, fval, fd.type, pos, label_prefix + "." + fd.name, depth + 1);
			}
		}
	}

	void check_postconditions(const SymState &st, const SourcePos &pos, const ExprPtr &ret_expr_fallback) {
		SourcePos eff_pos = pos.file.empty() ? fn.pos : pos;
		for (size_t i = 0; i < fn.postconditions.size(); i++) {
			if (!fn.postconditions[i]) continue;
			ExprPtr goal = subst_expr(fn.postconditions[i], st.var_env, old_env);
			Obligation ob;
			ob.kind = OB_POST;
			ob.proc_name = proc_display_name();
			ob.pos = eff_pos;
			ob.label = "postcondition " + expr_to_string(fn.postconditions[i]);
			emit_vc(ob, goal, st);
		}

		auto check_grows_pair = [&](const std::string &glabel, const ExprPtr &before, const ExprPtr &after) {
			if (!before || !after) return;
			const Type &gt = unwrap_ref(after->type);
			if (gt.kind != TY_SLICE && gt.kind != TY_DYN_ARRAY && gt.kind != TY_FIXED_ARRAY) return;
			ExprPtr len_before = make_slice_len(before, eff_pos);
			ExprPtr len_after = make_slice_len(after, eff_pos);
			{
				ExprPtr goal = make_binary(BOP_SGE, len_after, len_before, Type::make_bool(), false, eff_pos);
				Obligation ob;
				ob.kind = OB_POST;
				ob.proc_name = proc_display_name();
				ob.pos = eff_pos;
				ob.label = "grows " + glabel + ": len(" + glabel + ") >= len(#old(" + glabel + "))";
				emit_vc(ob, goal, st);
			}
			if (gt.elem) {
				std::string idx_name = "__grows_i";
				ExprPtr idx_v = make_var(idx_name, Type::make_bv(64, true), eff_pos);
				ExprPtr elem_before = make_slice_get(before, idx_v, *gt.elem, eff_pos);
				ExprPtr elem_after = make_slice_get(after, idx_v, *gt.elem, eff_pos);
				ExprPtr eq = make_binary(BOP_EQ, elem_after, elem_before, Type::make_bool(), false, eff_pos);
				ExprPtr q = std::make_shared<Expr>();
				q->kind = EX_FORALL;
				q->type = Type::make_bool();
				q->binder = idx_name;
				q->binder_type = Type::make_bv(64, true);
				q->is_range_quant = true;
				q->range_inclusive = false;
				q->pos = eff_pos;
				q->args.push_back(make_bv(0, 0, 64, true, eff_pos));
				q->args.push_back(len_before);
				q->args.push_back(eq);
				Obligation ob;
				ob.kind = OB_POST;
				ob.proc_name = proc_display_name();
				ob.pos = eff_pos;
				ob.label = "grows " + glabel + ": preserves existing elements [0 ..< len(#old(" + glabel + "))]";
				emit_vc(ob, q, st);
			}
		};
		if (!fn.grows_exprs.empty()) {
			for (size_t i = 0; i < fn.grows_exprs.size(); i++) {
				if (!fn.grows_exprs[i]) continue;
				ExprPtr before = subst_expr(fn.grows_exprs[i], old_env, old_env);
				ExprPtr after = subst_expr(fn.grows_exprs[i], st.var_env, old_env);
				check_grows_pair(expr_to_string(fn.grows_exprs[i]), before, after);
			}
		} else {
			for (size_t i = 0; i < fn.grows.size(); i++) {
				const std::string &gname = fn.grows[i];
				VarEnv::const_iterator bi = old_env.find(gname);
				VarEnv::const_iterator ai = st.var_env.find(gname);
				if (bi == old_env.end() || ai == st.var_env.end()) continue;
				check_grows_pair(gname, bi->second, ai->second);
			}
		}

		for (size_t i = 0; i < fn.params.size(); i++) {
			const Param &p = fn.params[i];
			bool whole_mut = str_vec_contains(fn.modifies, p.name) || str_vec_contains(fn.grows, p.name);
			std::unordered_set<std::string> allowed_fields;
			for (size_t mfi = 0; mfi < fn.modifies_fields.size(); mfi++) {
				if (fn.modifies_fields[mfi].first == p.name) {
					allowed_fields.insert(fn.modifies_fields[mfi].second);
				}
			}
			bool is_mut = p.is_mut_ref || whole_mut || !allowed_fields.empty();
			bool is_modified_slice = false;
			if (!is_mut && unwrap_ref(p.type).kind == TY_SLICE && p.refinement && !p.name.empty()) {
				VarEnv::const_iterator pit0 = st.var_env.find(p.name);
				VarEnv::const_iterator oit0 = old_env.find(p.name);
				if (pit0 != st.var_env.end() && oit0 != old_env.end() && pit0->second.get() != oit0->second.get()) {
					is_modified_slice = true;
				}
			}
			if ((!is_mut && !is_modified_slice) || p.name.empty()) continue;
			VarEnv::const_iterator pit = st.var_env.find(p.name);
			if (pit == st.var_env.end() || !pit->second) continue;
			ExprPtr pval = pit->second;
			if (!allowed_fields.empty() && !whole_mut) {
				VarEnv::const_iterator oit = old_env.find(p.name);
				const Type &upt = unwrap_ref(p.type);
				if (oit != old_env.end() && oit->second && upt.kind == TY_STRUCT) {
					const StructDef *sd = prog.find_struct(upt.name);
					if (sd) {
						for (size_t fi = 0; fi < sd->fields.size(); fi++) {
							const FieldDef &fd = sd->fields[fi];
							if (allowed_fields.count(fd.name) > 0) continue;
							ExprPtr cur_f = make_struct_get(pval, fd.name, fd.type, eff_pos);
							ExprPtr old_f = make_struct_get(oit->second, fd.name, fd.type, eff_pos);
							ExprPtr eq = make_binary(BOP_EQ, cur_f, old_f, Type::make_bool(), false, eff_pos);
							Obligation ob;
							ob.kind = OB_POST;
							ob.proc_name = proc_display_name();
							ob.pos = eff_pos;
							ob.label = "frame preservation: untouched field " + p.name + "." + fd.name;
							emit_vc(ob, eq, st);
						}
					}
				}
			}
			if (p.refinement) {
				VarEnv penv = st.var_env;
				penv["it"] = pval;
				penv[p.name] = pval;
				ExprPtr goal = subst_expr(p.refinement, penv, old_env);
				Obligation ob;
				ob.kind = OB_TYPE_REFINE;
				ob.proc_name = proc_display_name();
				ob.pos = eff_pos;
				ob.label = "mut param " + p.name + " refinement on exit";
				emit_vc(ob, goal, st);
			}
			assert_struct_invariants(st, pval, p.type, eff_pos, "mut param " + p.name, 0);
		}

		for (size_t i = 0; i < fn.returns.size(); i++) {
			const Param &ret = fn.returns[i];
			ExprPtr rval = nullptr;
			if (!ret.name.empty()) {
				VarEnv::const_iterator it = st.var_env.find(ret.name);
				if (it != st.var_env.end()) {
					rval = it->second;
				}
			}
			if (!rval && i == 0 && ret_expr_fallback) {
				rval = ret_expr_fallback;
			}
			if (!rval) continue;

			std::string rlabel = ret.name.empty() ? std::string("return") : ("return " + ret.name);
			if (ret.refinement) {
				VarEnv renv = st.var_env;
				renv["it"] = rval;
				if (!ret.name.empty()) renv[ret.name] = rval;
				ExprPtr goal = subst_expr(ret.refinement, renv, old_env);
				Obligation ob;
				ob.kind = OB_TYPE_REFINE;
				ob.proc_name = proc_display_name();
				ob.pos = eff_pos;
				ob.label = rlabel + " refinement " + expr_to_string(ret.refinement);
				emit_vc(ob, goal, st);
			}
			assert_struct_invariants(st, rval, ret.type, eff_pos, rlabel, 0);
		}
	}

	Type resolve_var_type(const SymState &st, const std::string &name, const Type &hint) const {
		if (hint.kind != TY_UNIT) return hint;
		std::unordered_map<std::string, Type>::const_iterator tit = st.var_types.find(name);
		if (tit != st.var_types.end() && tit->second.kind != TY_UNIT) {
			return tit->second;
		}
		VarEnv::const_iterator vit = st.var_env.find(name);
		if (vit != st.var_env.end() && vit->second && vit->second->type.kind != TY_UNIT) {
			return vit->second->type;
		}
		return Type::make_bv(64, false);
	}

	ExprPtr havoc_var(SymState *st, const std::string &name, const Type &hint, const char *tag, const SourcePos &pos) {
		Type t = resolve_var_type(*st, name, hint);
		ExprPtr fv = make_fresh_var(name, tag, t, pos);
		st->var_env[name] = fv;
		st->var_types[name] = t;
		assume_type_invariants(st, fv, t, 0);
		return fv;
	}

	void exec_branch(SymState *st, const ExprPtr &cond, const std::vector<StmtPtr> &then_body, const std::vector<StmtPtr> &else_body, const SourcePos &pos) {
		if (!cond) {
			exec_seq(st, then_body);
			return;
		}
		if (is_lit_true(cond)) {
			exec_seq(st, then_body);
			return;
		}
		if (is_lit_false(cond)) {
			exec_seq(st, else_body);
			return;
		}

		SymState then_st = *st;
		then_st.local_assumes.clear();
		then_st.path_conds.push_back(cond);
		exec_seq(&then_st, then_body);

		SymState else_st = *st;
		else_st.local_assumes.clear();
		ExprPtr not_cond = make_unary(UOP_NOT, cond, Type::make_bool(), pos);
		else_st.path_conds.push_back(not_cond);
		exec_seq(&else_st, else_body);

		if (then_st.is_exited() && else_st.is_exited()) {
			st->returned = then_st.returned && else_st.returned;
			st->broken = then_st.broken || else_st.broken;
			st->continued = then_st.continued || else_st.continued;
			if (!st->is_exited()) {
				st->returned = true;
			}
			return;
		}
		if (then_st.is_exited() && !else_st.is_exited()) {
			st->var_env = std::move(else_st.var_env);
			st->var_types = std::move(else_st.var_types);
			st->add_assume(not_cond);
			for (size_t i = 0; i < else_st.local_assumes.size(); i++) {
				st->add_assume(else_st.local_assumes[i]);
			}
			return;
		}
		if (!then_st.is_exited() && else_st.is_exited()) {
			st->var_env = std::move(then_st.var_env);
			st->var_types = std::move(then_st.var_types);
			st->add_assume(cond);
			for (size_t i = 0; i < then_st.local_assumes.size(); i++) {
				st->add_assume(then_st.local_assumes[i]);
			}
			return;
		}

		if (!then_st.local_assumes.empty()) {
			ExprPtr tc = conjoin_all(then_st.local_assumes);
			if (!is_lit_true(tc)) {
				st->add_assume(make_binary(BOP_IMPLIES, cond, tc, Type::make_bool(), false, pos));
			}
		}
		if (!else_st.local_assumes.empty()) {
			ExprPtr ec = conjoin_all(else_st.local_assumes);
			if (!is_lit_true(ec)) {
				st->add_assume(make_binary(BOP_IMPLIES, not_cond, ec, Type::make_bool(), false, pos));
			}
		}

		VarEnv pre_env = st->var_env;
		std::unordered_map<std::string, Type> pre_types = st->var_types;

		for (std::unordered_map<std::string, Type>::const_iterator it = then_st.var_types.begin(); it != then_st.var_types.end(); ++it) {
			if (st->var_types.find(it->first) == st->var_types.end() || st->var_types[it->first].kind == TY_UNIT) {
				st->var_types[it->first] = it->second;
			}
		}
		for (std::unordered_map<std::string, Type>::const_iterator it = else_st.var_types.begin(); it != else_st.var_types.end(); ++it) {
			if (st->var_types.find(it->first) == st->var_types.end() || st->var_types[it->first].kind == TY_UNIT) {
				st->var_types[it->first] = it->second;
			}
		}

		std::unordered_set<std::string> key_set;
		for (VarEnv::const_iterator it = then_st.var_env.begin(); it != then_st.var_env.end(); ++it) {
			key_set.insert(it->first);
		}
		for (VarEnv::const_iterator it = else_st.var_env.begin(); it != else_st.var_env.end(); ++it) {
			key_set.insert(it->first);
		}
		std::vector<std::string> keys(key_set.begin(), key_set.end());
		std::sort(keys.begin(), keys.end());

		for (size_t i = 0; i < keys.size(); i++) {
			const std::string &k = keys[i];
			VarEnv::const_iterator ti = then_st.var_env.find(k);
			VarEnv::const_iterator ei = else_st.var_env.find(k);
			bool has_t = (ti != then_st.var_env.end() && ti->second != nullptr);
			bool has_e = (ei != else_st.var_env.end() && ei->second != nullptr);
			if (has_t && has_e) {
				bool same = (ti->second.get() == ei->second.get()) ||
					(ti->second->kind == EX_VAR && ei->second->kind == EX_VAR && ti->second->name == ei->second->name);
				if (same || ti->second->type.kind == TY_UNIT) {
					st->var_env[k] = ti->second;
				} else if (!unwrap_ref(ti->second->type).equals(unwrap_ref(ei->second->type))) {
					VarEnv::const_iterator pi = pre_env.find(k);
					if (pi != pre_env.end() && pi->second != nullptr) {
						Type pt = unwrap_ref(pi->second->type);
						if (pre_types.count(k) > 0) st->var_types[k] = pre_types[k];
						if (unwrap_ref(ti->second->type).equals(pt)) {
							ExprPtr mvar = make_fresh_var(k, "m", pt, pos);
							ExprPtr ite = make_ite(cond, ti->second, pi->second, pos);
							st->add_assume(make_binary(BOP_EQ, mvar, ite, Type::make_bool(), false, pos));
							st->var_env[k] = mvar;
						} else if (unwrap_ref(ei->second->type).equals(pt)) {
							ExprPtr mvar = make_fresh_var(k, "m", pt, pos);
							ExprPtr ite = make_ite(cond, pi->second, ei->second, pos);
							st->add_assume(make_binary(BOP_EQ, mvar, ite, Type::make_bool(), false, pos));
							st->var_env[k] = mvar;
						} else {
							st->var_env[k] = pi->second;
						}
					} else {
						st->var_env.erase(k);
					}
				} else {
					Type mt = resolve_var_type(*st, k, ti->second->type);
					ExprPtr mvar = make_fresh_var(k, "m", mt, pos);
					ExprPtr ite = make_ite(cond, ti->second, ei->second, pos);
					st->add_assume(make_binary(BOP_EQ, mvar, ite, Type::make_bool(), false, pos));
					st->var_env[k] = mvar;
				}
			} else if (has_t) {
				st->var_env[k] = ti->second;
			} else if (has_e) {
				st->var_env[k] = ei->second;
			}
		}
	}

	void exec_loop(SymState *st, const StmtPtr &s) {
		SourcePos eff_pos = s->pos.file.empty() ? fn.pos : s->pos;

		for (size_t i = 0; i < s->invariants.size(); i++) {
			if (!s->invariants[i]) continue;
			ExprPtr goal = subst_expr(s->invariants[i], st->var_env, old_env);
			Obligation ob;
			ob.kind = OB_LOOP_INV_INIT;
			ob.proc_name = proc_display_name();
			ob.pos = eff_pos;
			ob.label = "loop invariant on entry: " + expr_to_string(s->invariants[i]);
			emit_vc(ob, goal, *st);
		}

		std::unordered_map<std::string, Type> mod_types;
		collect_assigned_vars_list(prog, s->body, &mod_types);
		for (size_t i = 0; i < s->modified_vars.size(); i++) {
			const std::string &mv = s->modified_vars[i];
			if (mv.empty()) continue;
			std::unordered_map<std::string, Type>::iterator it = mod_types.find(mv);
			if (it == mod_types.end() || it->second.kind == TY_UNIT) {
				Type rt = resolve_var_type(*st, mv, Type::make_unit());
				if (it == mod_types.end() || rt.kind != TY_UNIT) {
					mod_types[mv] = rt;
				}
			}
		}

		std::vector<std::string> mod_vars;
		mod_vars.reserve(mod_types.size());
		for (std::unordered_map<std::string, Type>::const_iterator it = mod_types.begin(); it != mod_types.end(); ++it) {
			mod_vars.push_back(it->first);
		}
		std::sort(mod_vars.begin(), mod_vars.end());

		struct FieldWriteNode {
			bool whole_written;
			bool slice_elem_only;
			std::unordered_map<std::string, FieldWriteNode> children;
			FieldWriteNode() : whole_written(false), slice_elem_only(false) {}
		};
		struct LoopWriteInfo {
			std::unordered_map<std::string, FieldWriteNode> vars;
		};
		auto expr_matches_path = [](const ExprPtr &e, const std::string &var, const std::vector<std::string> &path) -> bool {
			const Expr *cur = e.get();
			for (size_t k = path.size(); k > 0; k--) {
				if (!cur || cur->kind != EX_STRUCT_GET || cur->args.size() != 1 || cur->field_or_callee != path[k - 1]) {
					return false;
				}
				cur = cur->args[0].get();
			}
			return cur != nullptr && cur->kind == EX_VAR && cur->name == var;
		};
		std::function<bool(const ExprPtr &, const std::string &, std::vector<std::string> *, FieldWriteNode *)> record_nested_update =
			[&](const ExprPtr &rhs, const std::string &var, std::vector<std::string> *path, FieldWriteNode *node) -> bool {
				if (!rhs || !node) {
					if (node) node->whole_written = true;
					return false;
				}
				if (rhs->kind == EX_STRUCT_SET && rhs->args.size() == 2) {
					bool base_ok = false;
					if (expr_matches_path(rhs->args[0], var, *path)) {
						base_ok = true;
					} else if (rhs->args[0] && rhs->args[0]->kind == EX_STRUCT_SET) {
						base_ok = record_nested_update(rhs->args[0], var, path, node);
					}
					if (base_ok) {
						const std::string &fname = rhs->field_or_callee;
						path->push_back(fname);
						record_nested_update(rhs->args[1], var, path, &node->children[fname]);
						path->pop_back();
						return true;
					}
				}
				if (rhs->kind == EX_SLICE_SET && rhs->args.size() == 3) {
					ExprPtr base = rhs->args[0];
					while (base && base->kind == EX_SLICE_SET && base->args.size() == 3) {
						base = base->args[0];
					}
					if (expr_matches_path(base, var, *path)) {
						node->slice_elem_only = true;
						return true;
					}
				}
				node->whole_written = true;
				return false;
			};
		std::function<void(const std::vector<StmtPtr> &, LoopWriteInfo *)> analyze_loop_writes =
			[&](const std::vector<StmtPtr> &list, LoopWriteInfo *info) {
				for (size_t i = 0; i < list.size(); i++) {
					const StmtPtr &st_i = list[i];
					if (!st_i) continue;
					switch (st_i->kind) {
					case ST_ASSIGN: {
						const std::string &tv = st_i->target_var;
						if (tv.empty()) break;
						std::vector<std::string> path;
						record_nested_update(st_i->expr, tv, &path, &info->vars[tv]);
						break;
					}
					case ST_HAVOC:
					case ST_SORT:
						if (!st_i->target_var.empty()) info->vars[st_i->target_var].whole_written = true;
						break;
					case ST_CALL: {
						const Func *cf = prog.find_func(st_i->callee);
						for (size_t ri = 0; ri < st_i->call_rets.size(); ri++) {
							if (!st_i->call_rets[ri].empty()) info->vars[st_i->call_rets[ri]].whole_written = true;
						}
						std::unordered_set<std::string> field_framed_vars;
						if (cf && !cf->is_pure) {
							for (size_t pi = 0; pi < cf->params.size() && pi < st_i->call_args.size(); pi++) {
								const Param &cp = cf->params[pi];
								if (!st_i->call_args[pi] || st_i->call_args[pi]->kind != EX_VAR || st_i->call_args[pi]->name.empty()) continue;
								const std::string &cv = st_i->call_args[pi]->name;
								bool whole_m = str_vec_contains(cf->modifies, cp.name) || str_vec_contains(cf->grows, cp.name);
								std::unordered_set<std::string> mf;
								for (size_t mfi = 0; mfi < cf->modifies_fields.size(); mfi++) {
									if (cf->modifies_fields[mfi].first == cp.name) mf.insert(cf->modifies_fields[mfi].second);
								}
								if (!mf.empty() && !whole_m) {
									FieldWriteNode &vn = info->vars[cv];
									for (std::unordered_set<std::string>::const_iterator fit = mf.begin(); fit != mf.end(); ++fit) {
										vn.children[*fit].whole_written = true;
									}
									field_framed_vars.insert(cv);
								} else if (cp.is_mut_ref || whole_m) {
									info->vars[cv].whole_written = true;
								} else if (unwrap_ref(cp.type).kind == TY_SLICE && cp.mutates_slice) {
									info->vars[cv].slice_elem_only = true;
								}
							}
						}
						for (size_t mi = 0; mi < st_i->modified_vars.size(); mi++) {
							if (!st_i->modified_vars[mi].empty() && field_framed_vars.count(st_i->modified_vars[mi]) == 0) {
								info->vars[st_i->modified_vars[mi]].whole_written = true;
							}
						}
						break;
					}
					case ST_SEQ:
					case ST_BRANCH:
					case ST_NONDET_BRANCH:
					case ST_OOM_CHECK:
					case ST_LOOP:
						analyze_loop_writes(st_i->body, info);
						analyze_loop_writes(st_i->else_body, info);
						break;
					default:
						break;
					}
				}
			};

		LoopWriteInfo write_info;
		analyze_loop_writes(s->body, &write_info);
		VarEnv pre_loop_env = st->var_env;

		std::function<void(SymState *, const ExprPtr &, const ExprPtr &, const Type &, const FieldWriteNode &)> apply_loop_frame_node =
			[&](SymState *dst, const ExprPtr &pre_v, const ExprPtr &new_v, const Type &mt, const FieldWriteNode &node) {
				if (!pre_v || !new_v || node.whole_written) return;
				const Type &ut = unwrap_ref(mt.kind != TY_UNIT ? mt : new_v->type);
				if (ut.kind == TY_STRUCT && !node.children.empty()) {
					const StructDef *sd = prog.find_struct(ut.name);
					if (sd) {
						for (size_t fi = 0; fi < sd->fields.size(); fi++) {
							const FieldDef &fd = sd->fields[fi];
							std::unordered_map<std::string, FieldWriteNode>::const_iterator cit = node.children.find(fd.name);
							if (cit == node.children.end()) {
								if (!is_field_needed_for_frame(sd->name, fd.name)) continue;
								ExprPtr nf = make_struct_get(new_v, fd.name, fd.type, eff_pos);
								ExprPtr pf = make_struct_get(pre_v, fd.name, fd.type, eff_pos);
								dst->add_assume(make_binary(BOP_EQ, nf, pf, Type::make_bool(), false, eff_pos));
							} else if (!cit->second.whole_written) {
								ExprPtr nf = make_struct_get(new_v, fd.name, fd.type, eff_pos);
								ExprPtr pf = make_struct_get(pre_v, fd.name, fd.type, eff_pos);
								apply_loop_frame_node(dst, pf, nf, fd.type, cit->second);
							}
						}
					}
				} else if ((ut.kind == TY_SLICE || ut.kind == TY_DYN_ARRAY) && node.slice_elem_only) {
					dst->add_assume(make_binary(BOP_EQ, make_slice_len(new_v, eff_pos), make_slice_len(pre_v, eff_pos), Type::make_bool(), false, eff_pos));
					if (ut.kind == TY_DYN_ARRAY) {
						dst->add_assume(make_binary(BOP_EQ, make_slice_cap(new_v, eff_pos), make_slice_cap(pre_v, eff_pos), Type::make_bool(), false, eff_pos));
					}
				}
			};
		auto apply_loop_frame = [&](SymState *dst, const std::string &mv, const Type &mt, const ExprPtr &new_v) {
			if (!new_v) return;
			std::unordered_map<std::string, FieldWriteNode>::const_iterator wit = write_info.vars.find(mv);
			if (wit == write_info.vars.end() || wit->second.whole_written) return;
			VarEnv::const_iterator pit = pre_loop_env.find(mv);
			if (pit == pre_loop_env.end() || !pit->second) return;
			apply_loop_frame_node(dst, pit->second, new_v, mt, wit->second);
		};

		SymState step_st = *st;
		step_st.local_assumes.clear();
		step_st.returned = false;
		step_st.broken = false;
		step_st.continued = false;

		for (size_t i = 0; i < mod_vars.size(); i++) {
			const std::string &mv = mod_vars[i];
			ExprPtr hv = havoc_var(&step_st, mv, mod_types[mv], "loop_", eff_pos);
			apply_loop_frame(&step_st, mv, mod_types[mv], hv);
		}

		for (size_t i = 0; i < s->invariants.size(); i++) {
			if (!s->invariants[i]) continue;
			step_st.add_assume(subst_expr(s->invariants[i], step_st.var_env, old_env));
		}

		ExprPtr cond_step = s->expr ? subst_expr(s->expr, step_st.var_env, old_env) : make_bool(true, eff_pos);
		if (!is_lit_false(cond_step)) {
			step_st.add_assume(cond_step);

			std::vector<ExprPtr> dec_before;
			dec_before.reserve(s->decreases.size());
			for (size_t i = 0; i < s->decreases.size(); i++) {
				ExprPtr db = subst_expr(s->decreases[i], step_st.var_env, old_env);
				dec_before.push_back(db);
				if (db) {
					Obligation ob;
					ob.kind = OB_DECREASES;
					ob.proc_name = proc_display_name();
					ob.pos = eff_pos;
					ob.label = "loop decreases non-negative: " + expr_to_string(s->decreases[i]);
					emit_vc(ob, make_ge_zero(db, eff_pos), step_st);
				}
			}

			exec_seq(&step_st, s->body);

			if (!step_st.returned && !step_st.broken) {
				for (size_t i = 0; i < s->invariants.size(); i++) {
					if (!s->invariants[i]) continue;
					ExprPtr goal = subst_expr(s->invariants[i], step_st.var_env, old_env);
					Obligation ob;
					ob.kind = OB_LOOP_INV_STEP;
					ob.proc_name = proc_display_name();
					ob.pos = eff_pos;
					ob.label = "loop invariant preserved: " + expr_to_string(s->invariants[i]);
					emit_vc(ob, goal, step_st);
				}

				if (!s->decreases.empty()) {
					std::vector<ExprPtr> dec_after;
					dec_after.reserve(s->decreases.size());
					for (size_t i = 0; i < s->decreases.size(); i++) {
						dec_after.push_back(subst_expr(s->decreases[i], step_st.var_env, old_env));
					}

					ExprPtr lex_dec = make_bool(false, eff_pos);
					for (size_t idx = s->decreases.size(); idx > 0; idx--) {
						size_t i = idx - 1;
						ExprPtr lt_i = make_strictly_less(dec_after[i], dec_before[i], eff_pos);
						ExprPtr ge0_i = make_ge_zero(dec_after[i], eff_pos);
						ExprPtr step_i = is_lit_true(ge0_i)
							? lt_i
							: make_binary(BOP_AND, lt_i, ge0_i, Type::make_bool(), false, eff_pos);
						if (is_lit_false(lex_dec)) {
							lex_dec = step_i;
						} else {
							ExprPtr eq_i = make_binary(BOP_EQ, dec_after[i], dec_before[i], Type::make_bool(), false, eff_pos);
							ExprPtr eq_and_rest = make_binary(BOP_AND, eq_i, lex_dec, Type::make_bool(), false, eff_pos);
							lex_dec = make_binary(BOP_OR, step_i, eq_and_rest, Type::make_bool(), false, eff_pos);
						}
					}

					ExprPtr dec_goal = lex_dec;
					if (!s->break_var.empty()) {
						VarEnv::const_iterator bit = step_st.var_env.find(s->break_var);
						if (bit != step_st.var_env.end() && bit->second) {
							ExprPtr not_broken = make_unary(UOP_NOT, bit->second, Type::make_bool(), eff_pos);
							dec_goal = make_binary(BOP_IMPLIES, not_broken, lex_dec, Type::make_bool(), false, eff_pos);
						}
					}

					Obligation ob;
					ob.kind = OB_DECREASES;
					ob.proc_name = proc_display_name();
					ob.pos = eff_pos;
					ob.label = "loop decreases strictly: " + expr_to_string(s->decreases[0]);
					emit_vc(ob, dec_goal, step_st);
				}
			}
		}

		for (size_t i = 0; i < mod_vars.size(); i++) {
			const std::string &mv = mod_vars[i];
			ExprPtr hv = havoc_var(st, mv, mod_types[mv], "post_", eff_pos);
			apply_loop_frame(st, mv, mod_types[mv], hv);
		}
		for (size_t i = 0; i < s->invariants.size(); i++) {
			if (!s->invariants[i]) continue;
			st->add_assume(subst_expr(s->invariants[i], st->var_env, old_env));
		}
		ExprPtr cond_post = s->expr ? subst_expr(s->expr, st->var_env, old_env) : make_bool(true, eff_pos);
		if (!step_st.broken) {
			st->add_assume(make_unary(UOP_NOT, cond_post, Type::make_bool(), eff_pos));
		}
		if (!s->else_body.empty()) {
			exec_seq(st, s->else_body);
		}
	}

	void exec_call(SymState *st, const StmtPtr &s) {
		SourcePos eff_pos = s->pos.file.empty() ? fn.pos : s->pos;
		std::vector<ExprPtr> eval_args;
		eval_args.reserve(s->call_args.size());
		for (size_t i = 0; i < s->call_args.size(); i++) {
			eval_args.push_back(subst_expr(s->call_args[i], st->var_env, old_env));
		}

		const Func *callee = prog.find_func(s->callee);
		if (!callee) {
			for (size_t i = 0; i < s->call_rets.size(); i++) {
				if (s->call_rets[i].empty()) continue;
				Type hint = (s->call_rets.size() == 1 && s->target_type.kind != TY_UNIT)
					? s->target_type
					: Type::make_unit();
				Type rt = resolve_var_type(*st, s->call_rets[i], hint);
				havoc_var(st, s->call_rets[i], hint, "call_", eff_pos);
				if (rt.kind == TY_REF) {
					havoc_var(st, s->call_rets[i] + "$is_nil", Type::make_bool(), "call_nil_", eff_pos);
				}
			}
			for (size_t i = 0; i < s->modified_vars.size(); i++) {
				if (s->modified_vars[i].empty()) continue;
				havoc_var(st, s->modified_vars[i], Type::make_unit(), "call_", eff_pos);
			}
			return;
		}

		VarEnv callee_pre_env;
		for (size_t i = 0; i < callee->params.size() && i < eval_args.size(); i++) {
			if (!callee->params[i].name.empty() && eval_args[i]) {
				callee_pre_env[callee->params[i].name] = eval_args[i];
				if (callee->params[i].type.kind == TY_REF) {
					std::string pnil = callee->params[i].name + "$is_nil";
					if (s->call_args[i] && s->call_args[i]->kind == EX_VAR && !s->call_args[i]->name.empty()) {
						std::string anil = s->call_args[i]->name + "$is_nil";
						VarEnv::const_iterator nit = st->var_env.find(anil);
						if (nit != st->var_env.end() && nit->second) {
							callee_pre_env[pnil] = nit->second;
						} else if (s->call_args[i]->type.kind == TY_REF) {
							ExprPtr nv = make_var(anil, Type::make_bool(), eff_pos);
							callee_pre_env[pnil] = nv;
						} else {
							callee_pre_env[pnil] = make_bool(false, eff_pos);
						}
					} else {
						callee_pre_env[pnil] = make_bool(false, eff_pos);
					}
				}
			}
		}

		for (size_t i = 0; i < callee->preconditions.size(); i++) {
			if (!callee->preconditions[i]) continue;
			ExprPtr goal = subst_expr(callee->preconditions[i], callee_pre_env, callee_pre_env);
			Obligation ob;
			ob.kind = OB_PRE;
			ob.proc_name = proc_display_name();
			ob.pos = eff_pos;
			ob.label = "precondition of " + s->callee + ": " + expr_to_string(callee->preconditions[i]);
			emit_vc(ob, goal, *st);
		}

		for (size_t i = 0; i < callee->params.size() && i < eval_args.size(); i++) {
			if (!callee->params[i].refinement || !eval_args[i]) continue;
			VarEnv renv = callee_pre_env;
			renv["it"] = eval_args[i];
			if (!callee->params[i].name.empty()) {
				renv[callee->params[i].name] = eval_args[i];
			}
			ExprPtr goal = subst_expr(callee->params[i].refinement, renv, callee_pre_env);
			Obligation ob;
			ob.kind = OB_TYPE_REFINE;
			ob.proc_name = proc_display_name();
			ob.pos = eff_pos;
			ob.label = "argument refinement for " + callee->params[i].name + " in call to " + s->callee;
			emit_vc(ob, goal, *st);
		}

		if (s->callee == fn.name) {
			if (!fn.decreases.empty()) {
				std::vector<ExprPtr> dec_entry;
				std::vector<ExprPtr> dec_rec;
				dec_entry.reserve(fn.decreases.size());
				dec_rec.reserve(fn.decreases.size());
				for (size_t di = 0; di < fn.decreases.size(); di++) {
					ExprPtr de = subst_expr(fn.decreases[di], old_env, old_env);
					ExprPtr dr = subst_expr(fn.decreases[di], callee_pre_env, callee_pre_env);
					dec_entry.push_back(de);
					dec_rec.push_back(dr);
					if (de) {
						Obligation ob;
						ob.kind = OB_DECREASES;
						ob.proc_name = proc_display_name();
						ob.pos = eff_pos;
						ob.label = "recursive decreases non-negative: " + expr_to_string(fn.decreases[di]);
						emit_vc(ob, make_ge_zero(de, eff_pos), *st);
					}
				}
				ExprPtr lex_dec = make_bool(false, eff_pos);
				for (size_t idx = fn.decreases.size(); idx > 0; idx--) {
					size_t di = idx - 1;
					ExprPtr lt_i = make_strictly_less(dec_rec[di], dec_entry[di], eff_pos);
					ExprPtr ge0_i = make_ge_zero(dec_rec[di], eff_pos);
					ExprPtr step_i = is_lit_true(ge0_i)
						? lt_i
						: make_binary(BOP_AND, lt_i, ge0_i, Type::make_bool(), false, eff_pos);
					if (is_lit_false(lex_dec)) {
						lex_dec = step_i;
					} else {
						ExprPtr eq_i = make_binary(BOP_EQ, dec_rec[di], dec_entry[di], Type::make_bool(), false, eff_pos);
						lex_dec = make_binary(BOP_OR, step_i, make_binary(BOP_AND, eq_i, lex_dec, Type::make_bool(), false, eff_pos), Type::make_bool(), false, eff_pos);
					}
				}
				Obligation ob;
				ob.kind = OB_DECREASES;
				ob.proc_name = proc_display_name();
				ob.pos = eff_pos;
				ob.label = "recursive call decreases strictly: " + expr_to_string(fn.decreases[0]);
				emit_vc(ob, lex_dec, *st);
			}
		}

		if (callee->is_pure_ghost_spec() && callee->spec_body && !s->call_rets.empty() && !s->call_rets[0].empty()) {
			Type rt = !callee->returns.empty() ? callee->returns[0].type : callee->spec_body->type;
			ExprPtr call_e = make_spec_call(s->callee, eval_args, rt, eff_pos);
			ExprPtr ssa = make_fresh_var(s->call_rets[0], "s", rt, eff_pos);
			st->add_assume(make_binary(BOP_EQ, ssa, call_e, Type::make_bool(), false, eff_pos));
			st->var_env[s->call_rets[0]] = ssa;
			st->var_types[s->call_rets[0]] = rt;
			return;
		}

		VarEnv callee_post_env = callee_pre_env;
		std::unordered_set<std::string> havoced_caller_vars;

		for (size_t i = 0; i < callee->params.size() && i < s->call_args.size(); i++) {
			const Param &cp = callee->params[i];
			bool whole_mut = str_vec_contains(callee->modifies, cp.name) || str_vec_contains(callee->grows, cp.name);
			std::unordered_set<std::string> field_muts;
			for (size_t mfi = 0; mfi < callee->modifies_fields.size(); mfi++) {
				if (callee->modifies_fields[mfi].first == cp.name) {
					field_muts.insert(callee->modifies_fields[mfi].second);
				}
			}
			bool is_slice_param = (unwrap_ref(cp.type).kind == TY_SLICE);
			bool is_slice_mut = is_slice_param && cp.mutates_slice;
			bool is_mut = !callee->is_pure && (cp.is_mut_ref || whole_mut || !field_muts.empty() || is_slice_mut);
			if (!is_mut) continue;
			ExprPtr pre_arg = (i < eval_args.size()) ? eval_args[i] : nullptr;
			ExprPtr fv = nullptr;
			if (s->call_args[i] && s->call_args[i]->kind == EX_VAR && !s->call_args[i]->name.empty()) {
				const std::string &caller_var = s->call_args[i]->name;
				fv = havoc_var(st, caller_var, cp.type, "mut_", eff_pos);
				havoced_caller_vars.insert(caller_var);
				if (!cp.name.empty()) {
					callee_post_env[cp.name] = fv;
				}
			} else if (!cp.name.empty()) {
				bool used_in_post = str_vec_contains(callee->grows, cp.name);
				if (!used_in_post && !callee->postconditions.empty()) {
					used_in_post = true;
				}
				if (!used_in_post && !callee->grows_exprs.empty()) {
					used_in_post = true;
				}
				if (!used_in_post) {
					for (size_t ri = 0; ri < callee->returns.size(); ri++) {
						if (callee->returns[ri].refinement) {
							used_in_post = true;
							break;
						}
					}
				}
				if (used_in_post) {
					fv = make_fresh_var(cp.name, "mut_", cp.type, eff_pos);
					assume_type_invariants(st, fv, cp.type, 0);
					callee_post_env[cp.name] = fv;
				}
			}
			if (fv && !field_muts.empty() && !whole_mut && pre_arg && unwrap_ref(cp.type).kind == TY_STRUCT) {
				const StructDef *sd = prog.find_struct(unwrap_ref(cp.type).name);
				if (sd) {
					for (size_t fi = 0; fi < sd->fields.size(); fi++) {
						const FieldDef &fd = sd->fields[fi];
						if (field_muts.count(fd.name) > 0) continue;
						if (!is_field_needed_for_frame(sd->name, fd.name)) continue;
						ExprPtr nf = make_struct_get(fv, fd.name, fd.type, eff_pos);
						ExprPtr pf = make_struct_get(pre_arg, fd.name, fd.type, eff_pos);
						st->add_assume(make_binary(BOP_EQ, nf, pf, Type::make_bool(), false, eff_pos));
					}
				}
			}
			if (fv && is_slice_param && !whole_mut && pre_arg) {
				st->add_assume(make_binary(BOP_EQ, make_slice_len(fv, eff_pos), make_slice_len(pre_arg, eff_pos), Type::make_bool(), false, eff_pos));
				if (cp.refinement) {
					VarEnv renv = callee_post_env;
					renv["it"] = fv;
					if (!cp.name.empty()) renv[cp.name] = fv;
					st->add_assume(subst_expr(cp.refinement, renv, callee_pre_env));
				}
			}
		}

		for (size_t i = 0; i < s->modified_vars.size(); i++) {
			const std::string &mv = s->modified_vars[i];
			if (mv.empty() || havoced_caller_vars.count(mv) > 0) continue;
			havoc_var(st, mv, Type::make_unit(), "mod_", eff_pos);
			havoced_caller_vars.insert(mv);
		}

		size_t n_rets = s->call_rets.size() > callee->returns.size()
			? s->call_rets.size()
			: callee->returns.size();
		for (size_t i = 0; i < n_rets; i++) {
			std::string rname = (i < s->call_rets.size()) ? s->call_rets[i] : std::string();
			Type rt = (i < callee->returns.size()) ? callee->returns[i].type : Type::make_unit();
			if (rt.kind == TY_UNIT && s->call_rets.size() == 1 && s->target_type.kind != TY_UNIT) {
				rt = s->target_type;
			}
			ExprPtr rv = nullptr;
			if (!rname.empty()) {
				rv = havoc_var(st, rname, rt, "ret_", eff_pos);
			} else {
				Type eff_rt = rt.kind == TY_UNIT ? Type::make_bv(64, false) : rt;
				std::string base = (i < callee->returns.size() && !callee->returns[i].name.empty())
					? callee->returns[i].name
					: std::string("ret");
				rv = make_fresh_var(base, "_discard_", eff_rt, eff_pos);
				assume_type_invariants(st, rv, eff_rt, 0);
			}
			if (i < callee->returns.size()) {
				const Param &cr = callee->returns[i];
				if (!cr.name.empty()) {
					callee_post_env[cr.name] = rv;
				}
				if (rt.kind == TY_REF) {
					ExprPtr rnil = !rname.empty()
						? havoc_var(st, rname + "$is_nil", Type::make_bool(), "ret_nil_", eff_pos)
						: make_fresh_var(cr.name + "$is_nil", "_discard_nil_", Type::make_bool(), eff_pos);
					if (!cr.name.empty()) {
						callee_post_env[cr.name + "$is_nil"] = rnil;
					}
				}
				if (cr.refinement) {
					VarEnv renv = callee_post_env;
					renv["it"] = rv;
					if (!cr.name.empty()) renv[cr.name] = rv;
					st->add_assume(subst_expr(cr.refinement, renv, callee_pre_env));
				}
			}
		}

		if (callee->is_pure && callee->returns.size() == 1 &&
		    !s->call_rets.empty() && !s->call_rets[0].empty() &&
		    eval_args.size() == callee->params.size()) {
			VarEnv::const_iterator rit = st->var_env.find(s->call_rets[0]);
			if (rit != st->var_env.end() && rit->second) {
				ExprPtr call_e = make_spec_call(s->callee, eval_args, callee->returns[0].type, eff_pos);
				st->add_assume(make_binary(BOP_EQ, rit->second, call_e, Type::make_bool(), false, eff_pos));
			}
		}

		auto assume_grows_pair = [&](const ExprPtr &before, const ExprPtr &after) {
			if (!before || !after) return;
			const Type &gt = unwrap_ref(after->type);
			if (gt.kind != TY_SLICE && gt.kind != TY_DYN_ARRAY && gt.kind != TY_FIXED_ARRAY) return;
			ExprPtr len_before = make_slice_len(before, eff_pos);
			ExprPtr len_after = make_slice_len(after, eff_pos);
			st->add_assume(make_binary(BOP_SGE, len_after, len_before, Type::make_bool(), false, eff_pos));
			if (gt.elem) {
				std::string idx_name = "__grows_i";
				ExprPtr idx_v = make_var(idx_name, Type::make_bv(64, true), eff_pos);
				ExprPtr elem_before = make_slice_get(before, idx_v, *gt.elem, eff_pos);
				ExprPtr elem_after = make_slice_get(after, idx_v, *gt.elem, eff_pos);
				ExprPtr eq = make_binary(BOP_EQ, elem_after, elem_before, Type::make_bool(), false, eff_pos);
				ExprPtr q = std::make_shared<Expr>();
				q->kind = EX_FORALL;
				q->type = Type::make_bool();
				q->binder = idx_name;
				q->binder_type = Type::make_bv(64, true);
				q->is_range_quant = true;
				q->range_inclusive = false;
				q->pos = eff_pos;
				q->args.push_back(make_bv(0, 0, 64, true, eff_pos));
				q->args.push_back(len_before);
				q->args.push_back(eq);
				st->add_assume(q);
			}
		};
		if (!callee->grows_exprs.empty()) {
			for (size_t i = 0; i < callee->grows_exprs.size(); i++) {
				if (!callee->grows_exprs[i]) continue;
				ExprPtr before = subst_expr(callee->grows_exprs[i], callee_pre_env, callee_pre_env);
				ExprPtr after = subst_expr(callee->grows_exprs[i], callee_post_env, callee_pre_env);
				assume_grows_pair(before, after);
			}
		} else {
			for (size_t i = 0; i < callee->grows.size(); i++) {
				const std::string &gname = callee->grows[i];
				VarEnv::const_iterator bi = callee_pre_env.find(gname);
				VarEnv::const_iterator ai = callee_post_env.find(gname);
				if (bi != callee_pre_env.end() && ai != callee_post_env.end()) {
					assume_grows_pair(bi->second, ai->second);
				}
			}
		}

		for (size_t i = 0; i < callee->postconditions.size(); i++) {
			if (!callee->postconditions[i]) continue;
			st->add_assume(subst_expr(callee->postconditions[i], callee_post_env, callee_pre_env));
		}
	}

	void exec_stmt(SymState *st, const StmtPtr &s) {
		if (!s || st->is_exited()) return;
		SourcePos eff_pos = s->pos.file.empty() ? fn.pos : s->pos;

		switch (s->kind) {
		case ST_SEQ:
			exec_seq(st, s->body);
			break;
		case ST_ASSIGN: {
			ExprPtr rhs = subst_expr(s->expr, st->var_env, old_env);
			if (rhs && !s->target_var.empty()) {
				Type tt = s->target_type.kind != TY_UNIT ? s->target_type : rhs->type;
				ExprPtr ssa = make_fresh_var(s->target_var, "s", tt, eff_pos);
				st->add_assume(make_binary(BOP_EQ, ssa, rhs, Type::make_bool(), false, eff_pos));
				st->var_env[s->target_var] = ssa;
				st->var_types[s->target_var] = tt;
				if (tt.kind == TY_REF) {
					ExprPtr nil_rhs = make_bool(false, eff_pos);
					if (s->expr && s->expr->kind == EX_VAR && !s->expr->name.empty() && s->expr->type.kind == TY_REF) {
						std::string anil = s->expr->name + "$is_nil";
						VarEnv::const_iterator nit = st->var_env.find(anil);
						if (nit != st->var_env.end() && nit->second) {
							nil_rhs = nit->second;
						} else {
							nil_rhs = make_var(anil, Type::make_bool(), eff_pos);
						}
					}
					std::string tnil = s->target_var + "$is_nil";
					ExprPtr nssa = make_fresh_var(tnil, "s", Type::make_bool(), eff_pos);
					st->add_assume(make_binary(BOP_EQ, nssa, nil_rhs, Type::make_bool(), false, eff_pos));
					st->var_env[tnil] = nssa;
					st->var_types[tnil] = Type::make_bool();
				}
			}
			break;
		}
		case ST_HAVOC:
			if (!s->target_var.empty()) {
				Type rt = resolve_var_type(*st, s->target_var, s->target_type);
				havoc_var(st, s->target_var, s->target_type, "h", eff_pos);
				if (rt.kind == TY_REF) {
					havoc_var(st, s->target_var + "$is_nil", Type::make_bool(), "h_nil_", eff_pos);
				}
			}
			break;
		case ST_SORT:
			if (!s->target_var.empty()) {
				ExprPtr old_v = nullptr;
				VarEnv::const_iterator it = st->var_env.find(s->target_var);
				if (it != st->var_env.end()) {
					old_v = it->second;
				}
				ExprPtr lo_e = s->sort_lo ? subst_expr(s->sort_lo, st->var_env, old_env) : make_bv(0, 0, 64, true, eff_pos);
				ExprPtr hi_e = s->sort_hi ? subst_expr(s->sort_hi, st->var_env, old_env) : (old_v ? make_slice_len(old_v, eff_pos) : make_bv(0, 0, 64, true, eff_pos));
				ExprPtr new_v = havoc_var(st, s->target_var, s->target_type, "sorted", eff_pos);
				if (old_v && new_v) {
					ExprPtr old_len = make_slice_len(old_v, eff_pos);
					ExprPtr new_len = make_slice_len(new_v, eff_pos);
					st->add_assume(make_binary(BOP_EQ, new_len, old_len, Type::make_bool(), false, eff_pos));

					const Type &st_t = unwrap_ref(new_v->type);
					if (st_t.elem) {
						const Type &elem_t = *st_t.elem;
						if (s->sort_lo) {
							ExprPtr qi = make_var("__sort_pre_i", Type::make_bv(64, true), eff_pos);
							ExprPtr q = std::make_shared<Expr>();
							q->kind = EX_FORALL;
							q->type = Type::make_bool();
							q->binder = "__sort_pre_i";
							q->binder_type = Type::make_bv(64, true);
							q->is_range_quant = true;
							q->range_inclusive = false;
							q->pos = eff_pos;
							q->args.push_back(make_bv(0, 0, 64, true, eff_pos));
							q->args.push_back(lo_e);
							q->args.push_back(make_binary(BOP_EQ, make_slice_get(new_v, qi, elem_t, eff_pos), make_slice_get(old_v, qi, elem_t, eff_pos), Type::make_bool(), false, eff_pos));
							st->add_assume(q);
						}
						if (s->sort_hi) {
							ExprPtr qi = make_var("__sort_post_i", Type::make_bv(64, true), eff_pos);
							ExprPtr q = std::make_shared<Expr>();
							q->kind = EX_FORALL;
							q->type = Type::make_bool();
							q->binder = "__sort_post_i";
							q->binder_type = Type::make_bv(64, true);
							q->is_range_quant = true;
							q->range_inclusive = false;
							q->pos = eff_pos;
							q->args.push_back(hi_e);
							q->args.push_back(old_len);
							q->args.push_back(make_binary(BOP_EQ, make_slice_get(new_v, qi, elem_t, eff_pos), make_slice_get(old_v, qi, elem_t, eff_pos), Type::make_bool(), false, eff_pos));
							st->add_assume(q);
						}

						Type key_t = elem_t;
						bool can_order = false;
						if (!s->sort_field.empty()) {
							const Type &uet = unwrap_ref(elem_t);
							if (uet.kind == TY_STRUCT) {
								const StructDef *sd = prog.find_struct(uet.name);
								if (sd) {
									for (size_t f = 0; f < sd->fields.size(); f++) {
										if (sd->fields[f].name == s->sort_field) {
											key_t = sd->fields[f].type;
											can_order = (key_t.kind == TY_BV || key_t.kind == TY_ENUM || key_t.kind == TY_MATH_INT);
											break;
										}
									}
								}
							}
						} else {
							can_order = (key_t.kind == TY_BV || key_t.kind == TY_ENUM || key_t.kind == TY_MATH_INT);
						}

						if (can_order) {
							ExprPtr si = make_var("__si", Type::make_bv(64, true), eff_pos);
							ExprPtr sj = make_var("__sj", Type::make_bv(64, true), eff_pos);
							ExprPtr ei = make_slice_get(new_v, si, elem_t, eff_pos);
							ExprPtr ej = make_slice_get(new_v, sj, elem_t, eff_pos);
							ExprPtr ki = s->sort_field.empty() ? ei : make_struct_get(ei, s->sort_field, key_t, eff_pos);
							ExprPtr kj = s->sort_field.empty() ? ej : make_struct_get(ej, s->sort_field, key_t, eff_pos);
							BinaryOp ord_op;
							if (key_t.kind == TY_MATH_INT) {
								ord_op = s->sort_descending ? BOP_INT_GE : BOP_INT_LE;
							} else if (key_t.is_signed) {
								ord_op = s->sort_descending ? BOP_SGE : BOP_SLE;
							} else {
								ord_op = s->sort_descending ? BOP_UGE : BOP_ULE;
							}
							ExprPtr imp = make_binary(
								BOP_IMPLIES,
								make_binary(BOP_SLT, si, sj, Type::make_bool(), false, eff_pos),
								make_binary(ord_op, ki, kj, Type::make_bool(), false, eff_pos),
								Type::make_bool(),
								false,
								eff_pos
							);
							ExprPtr inner_q = std::make_shared<Expr>();
							inner_q->kind = EX_FORALL;
							inner_q->type = Type::make_bool();
							inner_q->binder = "__sj";
							inner_q->binder_type = Type::make_bv(64, true);
							inner_q->is_range_quant = true;
							inner_q->range_inclusive = false;
							inner_q->pos = eff_pos;
							inner_q->args.push_back(lo_e);
							inner_q->args.push_back(hi_e);
							inner_q->args.push_back(imp);

							ExprPtr outer_q = std::make_shared<Expr>();
							outer_q->kind = EX_FORALL;
							outer_q->type = Type::make_bool();
							outer_q->binder = "__si";
							outer_q->binder_type = Type::make_bv(64, true);
							outer_q->is_range_quant = true;
							outer_q->range_inclusive = false;
							outer_q->pos = eff_pos;
							outer_q->args.push_back(lo_e);
							outer_q->args.push_back(hi_e);
							outer_q->args.push_back(inner_q);
							st->add_assume(outer_q);
						}

						Type perm_t = Type::make_slice(Type::make_bv(64, true));
						ExprPtr perm = make_fresh_var("sort_perm", "_", perm_t, eff_pos);
						ExprPtr inv_perm = make_fresh_var("sort_inv", "_", perm_t, eff_pos);
						st->add_assume(make_binary(BOP_EQ, make_slice_len(perm, eff_pos), old_len, Type::make_bool(), false, eff_pos));
						st->add_assume(make_binary(BOP_EQ, make_slice_len(inv_perm, eff_pos), old_len, Type::make_bool(), false, eff_pos));

						{
							ExprPtr pi = make_var("__sp", Type::make_bv(64, true), eff_pos);
							ExprPtr p_idx = make_slice_get(perm, pi, Type::make_bv(64, true), eff_pos);
							ExprPtr in_rng = make_binary(
								BOP_AND,
								make_binary(BOP_SGE, p_idx, lo_e, Type::make_bool(), false, eff_pos),
								make_binary(BOP_SLT, p_idx, hi_e, Type::make_bool(), false, eff_pos),
								Type::make_bool(),
								false,
								eff_pos
							);
							ExprPtr eq_elem = make_binary(
								BOP_EQ,
								make_slice_get(new_v, pi, elem_t, eff_pos),
								make_slice_get(old_v, p_idx, elem_t, eff_pos),
								Type::make_bool(),
								false,
								eff_pos
							);
							ExprPtr bij = make_binary(
								BOP_EQ,
								make_slice_get(inv_perm, p_idx, Type::make_bv(64, true), eff_pos),
								pi,
								Type::make_bool(),
								false,
								eff_pos
							);
							ExprPtr pq = std::make_shared<Expr>();
							pq->kind = EX_FORALL;
							pq->type = Type::make_bool();
							pq->binder = "__sp";
							pq->binder_type = Type::make_bv(64, true);
							pq->is_range_quant = true;
							pq->range_inclusive = false;
							pq->pos = eff_pos;
							pq->args.push_back(lo_e);
							pq->args.push_back(hi_e);
							pq->args.push_back(make_binary(BOP_AND, in_rng, make_binary(BOP_AND, eq_elem, bij, Type::make_bool(), false, eff_pos), Type::make_bool(), false, eff_pos));
							st->add_assume(pq);
						}
						{
							ExprPtr qi = make_var("__sq", Type::make_bv(64, true), eff_pos);
							ExprPtr q_idx = make_slice_get(inv_perm, qi, Type::make_bv(64, true), eff_pos);
							ExprPtr in_rng = make_binary(
								BOP_AND,
								make_binary(BOP_SGE, q_idx, lo_e, Type::make_bool(), false, eff_pos),
								make_binary(BOP_SLT, q_idx, hi_e, Type::make_bool(), false, eff_pos),
								Type::make_bool(),
								false,
								eff_pos
							);
							ExprPtr eq_elem = make_binary(
								BOP_EQ,
								make_slice_get(old_v, qi, elem_t, eff_pos),
								make_slice_get(new_v, q_idx, elem_t, eff_pos),
								Type::make_bool(),
								false,
								eff_pos
							);
							ExprPtr bij = make_binary(
								BOP_EQ,
								make_slice_get(perm, q_idx, Type::make_bv(64, true), eff_pos),
								qi,
								Type::make_bool(),
								false,
								eff_pos
							);
							ExprPtr qq = std::make_shared<Expr>();
							qq->kind = EX_FORALL;
							qq->type = Type::make_bool();
							qq->binder = "__sq";
							qq->binder_type = Type::make_bv(64, true);
							qq->is_range_quant = true;
							qq->range_inclusive = false;
							qq->pos = eff_pos;
							qq->args.push_back(lo_e);
							qq->args.push_back(hi_e);
							qq->args.push_back(make_binary(BOP_AND, in_rng, make_binary(BOP_AND, eq_elem, bij, Type::make_bool(), false, eff_pos), Type::make_bool(), false, eff_pos));
							st->add_assume(qq);
						}
					}
				}
			}
			break;
		case ST_ASSUME: {
			ExprPtr a = subst_expr(s->expr, st->var_env, old_env);
			if (a) {
				st->add_assume(a);
			}
			break;
		}
		case ST_ASSERT: {
			ExprPtr raw_goal = s->obligation.formula ? s->obligation.formula : s->expr;
			if (raw_goal) {
				ExprPtr goal = subst_expr(raw_goal, st->var_env, old_env);
				Obligation ob = s->obligation;
				if (ob.pos.file.empty()) ob.pos = eff_pos;
				if (ob.proc_name.empty()) ob.proc_name = proc_display_name();
				if (ob.label.empty()) ob.label = expr_to_string(raw_goal);
				emit_vc(ob, goal, *st);
				st->add_assume(goal);
			}
			break;
		}
		case ST_BRANCH: {
			ExprPtr cond = subst_expr(s->expr, st->var_env, old_env);
			exec_branch(st, cond, s->body, s->else_body, eff_pos);
			break;
		}
		case ST_NONDET_BRANCH: {
			ExprPtr cond = make_fresh_var("nondet", "_", Type::make_bool(), eff_pos);
			exec_branch(st, cond, s->body, s->else_body, eff_pos);
			break;
		}
		case ST_OOM_CHECK: {
			ExprPtr cond = make_fresh_var("oom_ok", "_", Type::make_bool(), eff_pos);
			exec_branch(st, cond, s->body, s->else_body, eff_pos);
			break;
		}
		case ST_LOOP:
			exec_loop(st, s);
			break;
		case ST_CALL:
			exec_call(st, s);
			break;
		case ST_REVEAL:
			if (!s->callee.empty() && !str_vec_contains(st->revealed_funcs, s->callee)) {
				st->revealed_funcs.push_back(s->callee);
			}
			break;
		case ST_RETURN: {
			ExprPtr ret_val = nullptr;
			if (s->expr) {
				ExprPtr rhs = subst_expr(s->expr, st->var_env, old_env);
				std::string rname = s->target_var;
				Type rtype = s->target_type;
				if (rname.empty() && !fn.returns.empty()) {
					rname = fn.returns[0].name;
					if (rtype.kind == TY_UNIT) rtype = fn.returns[0].type;
				}
				if (rtype.kind == TY_UNIT && rhs) {
					rtype = rhs->type;
				}
				if (!rname.empty() && rhs) {
					ExprPtr ssa = make_fresh_var(rname, "ret", rtype, eff_pos);
					st->add_assume(make_binary(BOP_EQ, ssa, rhs, Type::make_bool(), false, eff_pos));
					st->var_env[rname] = ssa;
					st->var_types[rname] = rtype;
					ret_val = ssa;
				} else {
					ret_val = rhs;
				}
			}
			check_postconditions(*st, eff_pos, ret_val);
			st->returned = true;
			break;
		}
		}
	}

	void exec_seq(SymState *st, const std::vector<StmtPtr> &stmts) {
		for (size_t i = 0; i < stmts.size(); i++) {
			if (st->is_exited()) break;
			exec_stmt(st, stmts[i]);
		}
	}

	void check_spec_body_termination(const SymState &st, const ExprPtr &e) {
		if (!e) return;
		if (e->kind == EX_ITE && e->args.size() >= 3) {
			check_spec_body_termination(st, e->args[0]);
			ExprPtr cond = subst_expr(e->args[0], st.var_env, old_env);
			SymState st_t = st;
			if (cond) st_t.add_assume(cond);
			check_spec_body_termination(st_t, e->args[1]);
			SymState st_f = st;
			if (cond) st_f.add_assume(make_unary(UOP_NOT, cond, Type::make_bool(), e->pos));
			check_spec_body_termination(st_f, e->args[2]);
			return;
		}
		if (e->kind == EX_BINARY && e->args.size() >= 2) {
			if (e->bop == BOP_AND || e->bop == BOP_IMPLIES) {
				check_spec_body_termination(st, e->args[0]);
				ExprPtr lhs = subst_expr(e->args[0], st.var_env, old_env);
				SymState st_r = st;
				if (lhs) st_r.add_assume(lhs);
				check_spec_body_termination(st_r, e->args[1]);
				return;
			}
			if (e->bop == BOP_OR) {
				check_spec_body_termination(st, e->args[0]);
				ExprPtr lhs = subst_expr(e->args[0], st.var_env, old_env);
				SymState st_r = st;
				if (lhs) st_r.add_assume(make_unary(UOP_NOT, lhs, Type::make_bool(), e->pos));
				check_spec_body_termination(st_r, e->args[1]);
				return;
			}
		}
		for (size_t i = 0; i < e->args.size(); i++) {
			check_spec_body_termination(st, e->args[i]);
		}
		if (e->kind == EX_SPEC_CALL && e->field_or_callee == fn.name) {
			SourcePos cpos = !e->pos.file.empty() ? e->pos : fn.pos;
			if (!fn.decreases.empty()) {
				VarEnv rec_env;
				for (size_t pi = 0; pi < fn.params.size() && pi < e->args.size(); pi++) {
					if (!fn.params[pi].name.empty()) {
						rec_env[fn.params[pi].name] = subst_expr(e->args[pi], st.var_env, old_env);
					}
				}
				std::vector<ExprPtr> dec_entry;
				std::vector<ExprPtr> dec_rec;
				dec_entry.reserve(fn.decreases.size());
				dec_rec.reserve(fn.decreases.size());
				for (size_t di = 0; di < fn.decreases.size(); di++) {
					ExprPtr de = subst_expr(fn.decreases[di], old_env, old_env);
					ExprPtr dr = subst_expr(fn.decreases[di], rec_env, rec_env);
					dec_entry.push_back(de);
					dec_rec.push_back(dr);
					if (de) {
						Obligation ob;
						ob.kind = OB_DECREASES;
						ob.pos = cpos;
						ob.proc_name = proc_display_name();
						ob.label = "recursive decreases non-negative: " + expr_to_string(fn.decreases[di]);
						emit_vc(ob, make_ge_zero(de, cpos), st);
					}
				}
				ExprPtr lex_dec = make_bool(false, cpos);
				for (size_t idx = fn.decreases.size(); idx > 0; idx--) {
					size_t di = idx - 1;
					ExprPtr lt_i = make_strictly_less(dec_rec[di], dec_entry[di], cpos);
					ExprPtr ge0_i = make_ge_zero(dec_rec[di], cpos);
					ExprPtr step_i = is_lit_true(ge0_i)
						? lt_i
						: make_binary(BOP_AND, lt_i, ge0_i, Type::make_bool(), false, cpos);
					if (is_lit_false(lex_dec)) {
						lex_dec = step_i;
					} else {
						ExprPtr eq_i = make_binary(BOP_EQ, dec_rec[di], dec_entry[di], Type::make_bool(), false, cpos);
						lex_dec = make_binary(BOP_OR, step_i, make_binary(BOP_AND, eq_i, lex_dec, Type::make_bool(), false, cpos), Type::make_bool(), false, cpos);
					}
				}
				{
					Obligation ob;
					ob.kind = OB_DECREASES;
					ob.pos = cpos;
					ob.proc_name = proc_display_name();
					ob.label = "recursive call decreases strictly: " + expr_to_string(fn.decreases[0]);
					emit_vc(ob, lex_dec, st);
				}
			} else {
				Obligation ob;
				ob.kind = OB_DECREASES;
				ob.pos = cpos;
				ob.proc_name = proc_display_name();
				ob.label = "recursive @(pure) procedure requires #decreases termination measure";
				emit_vc(ob, make_bool(false, cpos), st);
			}
		}
	}

	void run() {
		init_fn_read_fields();
		SymState st;

		for (size_t i = 0; i < fn.params.size(); i++) {
			const Param &p = fn.params[i];
			if (p.name.empty()) continue;
			declare_var(p.name, p.type);
			ExprPtr pv = make_var(p.name, p.type, fn.pos);
			st.var_env[p.name] = pv;
			st.var_types[p.name] = p.type;
			old_env[p.name] = pv;
			if (p.type.kind == TY_REF) {
				std::string pnil = p.name + "$is_nil";
				declare_var(pnil, Type::make_bool());
				ExprPtr nv = make_var(pnil, Type::make_bool(), fn.pos);
				st.var_env[pnil] = nv;
				st.var_types[pnil] = Type::make_bool();
				old_env[pnil] = nv;
			}
		}

		for (size_t i = 0; i < fn.returns.size(); i++) {
			const Param &r = fn.returns[i];
			if (r.name.empty()) continue;
			if (st.var_env.find(r.name) == st.var_env.end()) {
				declare_var(r.name, r.type);
				ExprPtr rv = make_var(r.name, r.type, fn.pos);
				st.var_env[r.name] = rv;
				st.var_types[r.name] = r.type;
			}
		}

		for (size_t i = 0; i < fn.params.size(); i++) {
			const Param &p = fn.params[i];
			if (p.name.empty()) continue;
			ExprPtr pv = st.var_env[p.name];
			assume_type_invariants(&st, pv, p.type, 0);
			if (p.refinement) {
				VarEnv renv = st.var_env;
				renv["it"] = pv;
				renv[p.name] = pv;
				st.add_assume(subst_expr(p.refinement, renv, old_env));
			}
		}

		for (size_t i = 0; i < fn.preconditions.size(); i++) {
			if (!fn.preconditions[i]) continue;
			st.add_assume(subst_expr(fn.preconditions[i], st.var_env, old_env));
		}

		if (fn.is_pure_ghost_spec()) {
			if (fn.spec_body) {
				check_spec_body_termination(st, fn.spec_body);
			}
			return;
		}

		if (fn.body) {
			exec_stmt(&st, fn.body);
		}

		if (!st.returned) {
			check_postconditions(st, fn.pos, nullptr);
		}
	}
};

} // namespace vcgen_impl

void generate_vcs(
	const Program &prog,
	const Func &fn,
	std::vector<VC> *out
) {
	if (!out) {
		return;
	}
	if (fn.is_trusted || !fn.is_target) {
		return;
	}
	if (fn.is_pure_ghost_spec() && !fn.spec_body) {
		return;
	}
	vcgen_impl::VcGenerator gen(prog, fn, out);
	gen.run();
}

} // namespace vir
} // namespace odin_verify
