#include "vir.hpp"
#include "cache.hpp"

#include <algorithm>
#include <stdint.h>
#include <stdio.h>
#include <string>
#include <unordered_set>
#include <vector>

namespace odin_verify {
namespace vir {
namespace vir_impl {

static std::string u128_to_str(U128 v) {
	char buf[64];
	if (v.hi == 0) {
		snprintf(buf, sizeof(buf), "%llu", (unsigned long long)v.lo);
		return std::string(buf);
	}
	snprintf(buf, sizeof(buf), "0x%llx%016llx", (unsigned long long)v.hi, (unsigned long long)v.lo);
	return std::string(buf);
}

static const char *unary_op_str(UnaryOp op) {
	switch (op) {
	case UOP_NOT:      return "!";
	case UOP_BV_NOT:   return "~";
	case UOP_NEG:      return "-";
	case UOP_CLZ:      return "clz";
	case UOP_CTZ:      return "ctz";
	case UOP_POPCOUNT: return "popcount";
	case UOP_ABS:      return "abs";
	case UOP_BITREV:   return "bitrev";
	case UOP_BSWAP:    return "bswap";
	}
	return "?uop";
}

static const char *binary_op_str(BinaryOp op) {
	switch (op) {
	case BOP_AND:         return "&&";
	case BOP_OR:          return "||";
	case BOP_IMPLIES:     return "==>";
	case BOP_EQ:          return "==";
	case BOP_NE:          return "!=";
	case BOP_ADD:         return "+";
	case BOP_SUB:         return "-";
	case BOP_MUL:         return "*";
	case BOP_UDIV:        return "/u";
	case BOP_SDIV:        return "/s";
	case BOP_UREM:        return "%u";
	case BOP_SREM:        return "%s";
	case BOP_BIT_AND:     return "&";
	case BOP_BIT_OR:      return "|";
	case BOP_BIT_XOR:     return "~";
	case BOP_BIT_AND_NOT: return "&~";
	case BOP_SHL:         return "<<";
	case BOP_LSHR:        return ">>u";
	case BOP_ASHR:        return ">>s";
	case BOP_ULT:         return "<u";
	case BOP_ULE:         return "<=u";
	case BOP_UGT:         return ">u";
	case BOP_UGE:         return ">=u";
	case BOP_SLT:         return "<s";
	case BOP_SLE:         return "<=s";
	case BOP_SGT:         return ">s";
	case BOP_SGE:         return ">=s";
	case BOP_INT_ADD:     return "+int";
	case BOP_INT_SUB:     return "-int";
	case BOP_INT_MUL:     return "*int";
	case BOP_INT_DIV:     return "/int";
	case BOP_INT_MOD:     return "%int";
	case BOP_INT_LT:      return "<int";
	case BOP_INT_LE:      return "<=int";
	case BOP_INT_GT:      return ">int";
	case BOP_INT_GE:      return ">=int";
	}
	return "?bop";
}

static const char *overflow_op_str(OverflowOp op) {
	switch (op) {
	case OVF_ADD:  return "add";
	case OVF_SUB:  return "sub";
	case OVF_MUL:  return "mul";
	case OVF_NEG:  return "neg";
	case OVF_SDIV: return "sdiv";
	}
	return "unknown";
}

static void append_u64(std::string *out, uint64_t v) {
	char buf[32];
	snprintf(buf, sizeof(buf), "%llu", (unsigned long long)v);
	out->append(buf);
}

static void append_i64(std::string *out, int64_t v) {
	char buf[32];
	snprintf(buf, sizeof(buf), "%lld", (long long)v);
	out->append(buf);
}

static void append_str(std::string *out, const std::string &s) {
	append_u64(out, (uint64_t)s.size());
	out->push_back(':');
	out->append(s);
	out->push_back(';');
}

static void append_bool(std::string *out, bool b) {
	out->push_back(b ? '1' : '0');
	out->push_back(';');
}

static void canon_type(const Type &t, std::string *out) {
	out->append("T(");
	append_u64(out, (uint64_t)t.kind);
	out->push_back(',');
	append_u64(out, (uint64_t)t.bv_width);
	out->push_back(',');
	append_bool(out, t.is_signed);
	append_str(out, t.name);
	append_u64(out, t.array_len);
	out->push_back(',');
	append_i64(out, t.bit_set_lo);
	out->push_back(',');
	append_i64(out, t.bit_set_hi);
	out->push_back(',');
	if (t.key) {
		canon_type(*t.key, out);
	} else {
		out->push_back('_');
	}
	out->push_back(',');
	if (t.elem) {
		canon_type(*t.elem, out);
	} else {
		out->push_back('_');
	}
	out->push_back(')');
}

static void canon_expr(const ExprPtr &e, std::string *out) {
	if (!e) {
		out->append("E(null)");
		return;
	}
	out->append("E(");
	append_u64(out, (uint64_t)e->kind);
	out->push_back(',');
	canon_type(e->type, out);
	out->push_back(',');
	switch (e->kind) {
	case EX_BOOL_LIT:
		append_bool(out, e->bool_val);
		break;
	case EX_BV_LIT:
		append_u64(out, e->bv_val.hi);
		out->push_back(':');
		append_u64(out, e->bv_val.lo);
		break;
	case EX_INT_LIT:
		append_str(out, e->int_str);
		break;
	case EX_VAR:
		append_str(out, e->name);
		break;
	case EX_UNARY:
		append_u64(out, (uint64_t)e->uop);
		break;
	case EX_BINARY:
		append_u64(out, (uint64_t)e->bop);
		out->push_back(',');
		append_bool(out, e->wrapping);
		break;
	case EX_NO_OVERFLOW:
		append_u64(out, (uint64_t)e->ovf_op);
		out->push_back(',');
		append_bool(out, e->is_signed_op);
		break;
	case EX_STRUCT_MK:
		append_u64(out, (uint64_t)e->field_names.size());
		out->push_back('[');
		for (size_t i = 0; i < e->field_names.size(); i++) {
			append_str(out, e->field_names[i]);
		}
		out->push_back(']');
		break;
	case EX_STRUCT_GET:
	case EX_STRUCT_SET:
	case EX_SPEC_CALL:
		append_str(out, e->field_or_callee);
		break;
	case EX_FORALL:
	case EX_EXISTS:
		append_str(out, e->binder);
		canon_type(e->binder_type, out);
		append_bool(out, e->is_range_quant);
		append_bool(out, e->range_inclusive);
		break;
	case EX_UNION_MK:
	case EX_UNION_GET:
		append_i64(out, (int64_t)e->union_tag);
		break;
	case EX_ANY:
	case EX_LEN_CONST:
		append_u64(out, e->max_len);
		out->push_back(',');
		append_u64(out, e->bv_val.hi);
		out->push_back(':');
		append_u64(out, e->bv_val.lo);
		break;
	case EX_SLICE_MK:
		out->push_back(',');
		append_bool(out, e->bool_val);
		break;
	case EX_OLD:
	case EX_ITE:
	case EX_CAST:
	case EX_MATH_INT:
	case EX_SLICE_LEN:
	case EX_SLICE_GET:
	case EX_SLICE_SET:
	case EX_SLICE_SUB:
	case EX_SLICE_CAP:
	case EX_MAP_MK:
	case EX_MAP_LEN:
	case EX_MAP_HAS:
	case EX_MAP_GET:
	case EX_MAP_SET:
	case EX_MAP_DEL:
	case EX_BITSET_IN:
	case EX_UNION_TAG:
		break;
	}
	out->push_back('[');
	append_u64(out, (uint64_t)e->args.size());
	out->push_back(':');
	for (size_t i = 0; i < e->args.size(); i++) {
		canon_expr(e->args[i], out);
	}
	if (!e->triggers.empty()) {
		out->append("T[");
		append_u64(out, (uint64_t)e->triggers.size());
		out->push_back(':');
		for (size_t i = 0; i < e->triggers.size(); i++) {
			out->push_back('(');
			for (size_t j = 0; j < e->triggers[i].size(); j++) {
				canon_expr(e->triggers[i][j], out);
			}
			out->push_back(')');
		}
		out->push_back(']');
	}
	out->append("])");
}

static void canon_obligation(const Obligation &ob, std::string *out) {
	out->append("OB(");
	append_u64(out, (uint64_t)ob.kind);
	out->push_back(',');
	append_str(out, ob.label);
	canon_expr(ob.formula, out);
	out->push_back(')');
}

static void canon_stmt(const StmtPtr &s, std::string *out) {
	if (!s) {
		out->append("S(null)");
		return;
	}
	out->append("S(");
	append_u64(out, (uint64_t)s->kind);
	out->push_back(',');
	append_str(out, s->target_var);
	canon_type(s->target_type, out);
	canon_expr(s->expr, out);
	if (s->kind == ST_ASSERT) {
		canon_obligation(s->obligation, out);
	}
	out->append("B[");
	append_u64(out, (uint64_t)s->body.size());
	out->push_back(':');
	for (size_t i = 0; i < s->body.size(); i++) {
		canon_stmt(s->body[i], out);
	}
	out->append("]E[");
	append_u64(out, (uint64_t)s->else_body.size());
	out->push_back(':');
	for (size_t i = 0; i < s->else_body.size(); i++) {
		canon_stmt(s->else_body[i], out);
	}
	out->append("]I[");
	append_u64(out, (uint64_t)s->invariants.size());
	out->push_back(':');
	for (size_t i = 0; i < s->invariants.size(); i++) {
		canon_expr(s->invariants[i], out);
	}
	out->append("]D[");
	append_u64(out, (uint64_t)s->decreases.size());
	out->push_back(':');
	for (size_t i = 0; i < s->decreases.size(); i++) {
		canon_expr(s->decreases[i], out);
	}
	out->append("]M[");
	append_u64(out, (uint64_t)s->modified_vars.size());
	out->push_back(':');
	for (size_t i = 0; i < s->modified_vars.size(); i++) {
		append_str(out, s->modified_vars[i]);
	}
	out->append("]C(");
	append_str(out, s->callee);
	append_bool(out, s->is_trusted_call);
	append_u64(out, (uint64_t)s->call_args.size());
	out->push_back(':');
	for (size_t i = 0; i < s->call_args.size(); i++) {
		canon_expr(s->call_args[i], out);
	}
	append_u64(out, (uint64_t)s->call_rets.size());
	out->push_back(':');
	for (size_t i = 0; i < s->call_rets.size(); i++) {
		append_str(out, s->call_rets[i]);
	}
	if (s->kind == ST_SORT) {
		append_str(out, s->sort_field);
		append_bool(out, s->sort_descending);
		canon_expr(s->sort_lo, out);
		canon_expr(s->sort_hi, out);
	}
	out->append("))");
}

static void canon_param(const Param &p, std::string *out) {
	out->append("P(");
	append_str(out, p.name);
	canon_type(p.type, out);
	append_bool(out, p.is_mut_ref);
	append_bool(out, p.is_ghost);
	append_bool(out, p.mutates_slice);
	canon_expr(p.refinement, out);
	out->push_back(')');
}

struct DepCollector {
	const Program &prog;
	std::unordered_set<std::string> structs;
	std::unordered_set<std::string> enums;
	std::unordered_set<std::string> unions;
	std::unordered_set<std::string> callees;
	std::unordered_set<std::string> spec_callees;
	std::unordered_set<std::string> expanded_specs;

	explicit DepCollector(const Program &p) : prog(p) {}

	void visit_type(const Type &t) {
		switch (t.kind) {
		case TY_STRUCT:
			if (!t.name.empty() && structs.insert(t.name).second) {
				const StructDef *sd = prog.find_struct(t.name);
				if (sd) {
					for (size_t i = 0; i < sd->fields.size(); i++) {
						visit_type(sd->fields[i].type);
						visit_expr(sd->fields[i].refinement);
					}
					for (size_t i = 0; i < sd->invariants.size(); i++) {
						visit_expr(sd->invariants[i]);
					}
				}
			}
			break;
		case TY_ENUM:
			if (!t.name.empty()) {
				enums.insert(t.name);
			}
			break;
		case TY_UNION:
			if (!t.name.empty() && unions.insert(t.name).second) {
				const UnionDef *ud = prog.find_union(t.name);
				if (ud) {
					for (size_t i = 0; i < ud->variants.size(); i++) {
						visit_type(ud->variants[i]);
					}
				}
			}
			break;
		case TY_SLICE:
		case TY_DYN_ARRAY:
		case TY_FIXED_ARRAY:
		case TY_REF:
			if (t.elem) {
				visit_type(*t.elem);
			}
			break;
		case TY_MAP:
			if (t.key) visit_type(*t.key);
			if (t.elem) visit_type(*t.elem);
			break;
		case TY_BOOL:
		case TY_BV:
		case TY_MATH_INT:
		case TY_BIT_SET:
		case TY_FLOAT:
		case TY_UNIT:
			break;
		}
	}

	void visit_callee(const std::string &name, bool via_spec_call) {
		if (name.empty()) return;
		callees.insert(name);
		if (via_spec_call) {
			spec_callees.insert(name);
		}
		const Func *f = prog.find_func(name);
		if (f && f->spec_body && (f->is_pure || via_spec_call) && expanded_specs.insert(name).second) {
			for (size_t i = 0; i < f->params.size(); i++) {
				visit_type(f->params[i].type);
				visit_expr(f->params[i].refinement);
			}
			for (size_t i = 0; i < f->returns.size(); i++) {
				visit_type(f->returns[i].type);
				visit_expr(f->returns[i].refinement);
			}
			visit_expr(f->spec_body);
		}
	}

	void visit_expr(const ExprPtr &e) {
		if (!e) return;
		visit_type(e->type);
		if (e->kind == EX_FORALL || e->kind == EX_EXISTS) {
			visit_type(e->binder_type);
		}
		if (e->kind == EX_SPEC_CALL) {
			visit_callee(e->field_or_callee, true);
		}
		for (size_t i = 0; i < e->args.size(); i++) {
			visit_expr(e->args[i]);
		}
		for (size_t i = 0; i < e->triggers.size(); i++) {
			for (size_t j = 0; j < e->triggers[i].size(); j++) {
				visit_expr(e->triggers[i][j]);
			}
		}
	}

	void visit_stmt(const StmtPtr &s) {
		if (!s) return;
		visit_type(s->target_type);
		visit_expr(s->expr);
		if (s->kind == ST_ASSERT) {
			visit_expr(s->obligation.formula);
		}
		if (s->kind == ST_CALL || s->kind == ST_REVEAL) {
			visit_callee(s->callee, s->kind == ST_REVEAL);
		}
		for (size_t i = 0; i < s->body.size(); i++) {
			visit_stmt(s->body[i]);
		}
		for (size_t i = 0; i < s->else_body.size(); i++) {
			visit_stmt(s->else_body[i]);
		}
		for (size_t i = 0; i < s->invariants.size(); i++) {
			visit_expr(s->invariants[i]);
		}
		for (size_t i = 0; i < s->decreases.size(); i++) {
			visit_expr(s->decreases[i]);
		}
		for (size_t i = 0; i < s->call_args.size(); i++) {
			visit_expr(s->call_args[i]);
		}
	}
};

static std::vector<std::string> sorted_set(const std::unordered_set<std::string> &s) {
	std::vector<std::string> v(s.begin(), s.end());
	std::sort(v.begin(), v.end());
	return v;
}

static void canon_struct_def(const StructDef &sd, std::string *out) {
	out->append("SD(");
	append_str(out, sd.name);
	append_str(out, sd.binder);
	append_u64(out, (uint64_t)sd.fields.size());
	out->push_back('[');
	for (size_t i = 0; i < sd.fields.size(); i++) {
		append_str(out, sd.fields[i].name);
		canon_type(sd.fields[i].type, out);
		append_bool(out, sd.fields[i].is_ghost);
		canon_expr(sd.fields[i].refinement, out);
	}
	out->append("]I[");
	append_u64(out, (uint64_t)sd.invariants.size());
	out->push_back(':');
	for (size_t i = 0; i < sd.invariants.size(); i++) {
		canon_expr(sd.invariants[i], out);
	}
	out->append("])");
}

static void canon_enum_def(const EnumDef &ed, std::string *out) {
	out->append("ED(");
	append_str(out, ed.name);
	append_u64(out, (uint64_t)ed.bv_width);
	out->push_back(',');
	append_bool(out, ed.is_signed);
	append_u64(out, (uint64_t)ed.variants.size());
	out->push_back('[');
	for (size_t i = 0; i < ed.variants.size(); i++) {
		append_str(out, ed.variants[i].name);
		append_i64(out, ed.variants[i].value);
		out->push_back(';');
	}
	out->append("])");
}

static void canon_union_def(const UnionDef &ud, std::string *out) {
	out->append("UD(");
	append_str(out, ud.name);
	append_u64(out, (uint64_t)ud.variants.size());
	out->push_back('[');
	for (size_t i = 0; i < ud.variants.size(); i++) {
		canon_type(ud.variants[i], out);
		if (i < ud.variant_refinements.size()) {
			canon_expr(ud.variant_refinements[i], out);
		}
	}
	out->append("])");
}

} // namespace vir_impl

const char *obligation_kind_name(ObligationKind k) {
	switch (k) {
	case OB_PRE:           return "precondition";
	case OB_POST:          return "postcondition";
	case OB_LOOP_INV_INIT: return "loop-invariant-init";
	case OB_LOOP_INV_STEP: return "loop-invariant-step";
	case OB_DECREASES:     return "termination";
	case OB_OVERFLOW:      return "overflow";
	case OB_UNDERFLOW:     return "underflow";
	case OB_DIV_ZERO:      return "div-by-zero";
	case OB_SHIFT_BOUNDS:  return "shift-bounds";
	case OB_SLICE_BOUNDS:  return "slice-bounds";
	case OB_STRUCT_INV:    return "struct-invariant";
	case OB_TYPE_REFINE:   return "type-refinement";
	case OB_UNION_TAG:     return "union-tag";
	case OB_ENUM_VALID:    return "enum-validity";
	case OB_ASSERT:        return "assert";
	case OB_ALIASING:      return "aliasing";
	}
	return "unknown";
}

std::string type_to_string(const Type &t) {
	char buf[96];
	switch (t.kind) {
	case TY_BOOL:
		return "bool";
	case TY_BV:
		snprintf(buf, sizeof(buf), "%c%u", t.is_signed ? 'i' : 'u', t.bv_width);
		return std::string(buf);
	case TY_MATH_INT:
		return "int";
	case TY_ENUM:
		snprintf(buf, sizeof(buf), "<%c%u>", t.is_signed ? 'i' : 'u', t.bv_width);
		return (t.name.empty() ? std::string("enum") : t.name) + std::string(buf);
	case TY_STRUCT:
		return t.name.empty() ? std::string("struct{}") : t.name;
	case TY_UNION:
		return t.name.empty() ? std::string("union{}") : t.name;
	case TY_SLICE:
		return "[]" + (t.elem ? type_to_string(*t.elem) : std::string("unit"));
	case TY_DYN_ARRAY:
		return "[dynamic]" + (t.elem ? type_to_string(*t.elem) : std::string("unit"));
	case TY_FIXED_ARRAY:
		snprintf(buf, sizeof(buf), "[%llu]", (unsigned long long)t.array_len);
		return std::string(buf) + (t.elem ? type_to_string(*t.elem) : std::string("unit"));
	case TY_MAP:
		return "map[" + (t.key ? type_to_string(*t.key) : std::string("unit")) + "]" +
			(t.elem ? type_to_string(*t.elem) : std::string("unit"));
	case TY_BIT_SET:
		snprintf(
			buf,
			sizeof(buf),
			"bit_set[%lld..=%lld;u%u]",
			(long long)t.bit_set_lo,
			(long long)t.bit_set_hi,
			t.bv_width
		);
		return std::string(buf);
	case TY_FLOAT:
		snprintf(buf, sizeof(buf), "f%u", t.bv_width);
		return std::string(buf);
	case TY_REF:
		return "&" + (t.elem ? type_to_string(*t.elem) : std::string("unit"));
	case TY_UNIT:
		return "unit";
	}
	return "unknown";
}

std::string expr_to_string(const ExprPtr &e) {
	if (!e) {
		return "<null>";
	}
	char buf[96];
	switch (e->kind) {
	case EX_BOOL_LIT:
		return e->bool_val ? "true" : "false";
	case EX_BV_LIT:
		return vir_impl::u128_to_str(e->bv_val);
	case EX_INT_LIT:
		return e->int_str.empty() ? std::string("0") : e->int_str;
	case EX_VAR:
		return e->name;
	case EX_OLD:
		return "#old(" + (e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0])) + ")";
	case EX_UNARY: {
		std::string a = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		if (e->uop == UOP_NOT || e->uop == UOP_BV_NOT || e->uop == UOP_NEG) {
			return std::string("(") + vir_impl::unary_op_str(e->uop) + a + ")";
		}
		return std::string(vir_impl::unary_op_str(e->uop)) + "(" + a + ")";
	}
	case EX_BINARY: {
		std::string a = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string b = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		return "(" + a + " " + vir_impl::binary_op_str(e->bop) + " " + b + ")";
	}
	case EX_ITE: {
		std::string c = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string t = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		std::string f = e->args.size() > 2 ? expr_to_string(e->args[2]) : std::string("<null>");
		return "(" + c + " ? " + t + " : " + f + ")";
	}
	case EX_CAST: {
		std::string a = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "cast(" + type_to_string(e->type) + ")(" + a + ")";
	}
	case EX_MATH_INT: {
		std::string a = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "#int(" + a + ")";
	}
	case EX_STRUCT_MK: {
		std::string out = type_to_string(e->type) + "{";
		for (size_t i = 0; i < e->args.size(); i++) {
			if (i > 0) out += ", ";
			if (i < e->field_names.size() && !e->field_names[i].empty()) {
				out += e->field_names[i] + " = ";
			}
			out += expr_to_string(e->args[i]);
		}
		out += "}";
		return out;
	}
	case EX_STRUCT_GET: {
		std::string base = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return base + "." + e->field_or_callee;
	}
	case EX_STRUCT_SET: {
		std::string base = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string val = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		return base + "{" + e->field_or_callee + " = " + val + "}";
	}
	case EX_SLICE_LEN: {
		std::string s = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "len(" + s + ")";
	}
	case EX_SLICE_CAP: {
		std::string s = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "cap(" + s + ")";
	}
	case EX_SLICE_GET: {
		std::string s = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string i = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		return s + "[" + i + "]";
	}
	case EX_SLICE_SET: {
		std::string s = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string i = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		std::string v = e->args.size() > 2 ? expr_to_string(e->args[2]) : std::string("<null>");
		return s + "[" + i + " = " + v + "]";
	}
	case EX_SLICE_SUB: {
		std::string s = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string lo = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		std::string hi = e->args.size() > 2 ? expr_to_string(e->args[2]) : std::string("<null>");
		return s + "[" + lo + ":" + hi + "]";
	}
	case EX_SLICE_MK: {
		std::string out = "[";
		for (size_t i = 0; i < e->args.size(); i++) {
			if (i > 0) out += ", ";
			out += expr_to_string(e->args[i]);
		}
		out += "]";
		return out;
	}
	case EX_MAP_MK:
		return "map{}";
	case EX_MAP_LEN: {
		std::string m = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "len(" + m + ")";
	}
	case EX_MAP_HAS: {
		std::string m = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string k = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		return "(" + k + " in " + m + ")";
	}
	case EX_MAP_GET: {
		std::string m = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string k = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		return m + "[" + k + "]";
	}
	case EX_MAP_SET: {
		std::string m = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string k = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		std::string v = e->args.size() > 2 ? expr_to_string(e->args[2]) : std::string("<null>");
		return m + "[" + k + " = " + v + "]";
	}
	case EX_MAP_DEL: {
		std::string m = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string k = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		return "delete_key(" + m + ", " + k + ")";
	}
	case EX_BITSET_IN: {
		std::string a = e->args.size() > 0 ? expr_to_string(e->args[0]) : std::string("<null>");
		std::string b = e->args.size() > 1 ? expr_to_string(e->args[1]) : std::string("<null>");
		return "(" + a + " in " + b + ")";
	}
	case EX_FORALL:
	case EX_EXISTS: {
		std::string kw = (e->kind == EX_FORALL) ? "#forall(" : "#exists(";
		if (e->is_range_quant && e->args.size() >= 3) {
			return kw + e->binder + " in " + expr_to_string(e->args[0]) +
				(e->range_inclusive ? "..=" : "..<") + expr_to_string(e->args[1]) +
				", " + expr_to_string(e->args[2]) + ")";
		}
		std::string body = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return kw + e->binder + ": " + type_to_string(e->binder_type) + ", " + body + ")";
	}
	case EX_SPEC_CALL: {
		std::string out = e->field_or_callee + "(";
		for (size_t i = 0; i < e->args.size(); i++) {
			if (i > 0) out += ", ";
			out += expr_to_string(e->args[i]);
		}
		out += ")";
		return out;
	}
	case EX_NO_OVERFLOW: {
		std::string out = std::string("no_overflow_") + vir_impl::overflow_op_str(e->ovf_op) +
			(e->is_signed_op ? "_s(" : "_u(");
		for (size_t i = 0; i < e->args.size(); i++) {
			if (i > 0) out += ", ";
			out += expr_to_string(e->args[i]);
		}
		out += ")";
		return out;
	}
	case EX_UNION_MK: {
		snprintf(buf, sizeof(buf), "%d", e->union_tag);
		std::string p = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "union_mk(" + type_to_string(e->type) + ", tag=" + std::string(buf) + ", " + p + ")";
	}
	case EX_UNION_TAG: {
		std::string u = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "union_tag(" + u + ")";
	}
	case EX_UNION_GET: {
		snprintf(buf, sizeof(buf), "%d", e->union_tag);
		std::string u = e->args.empty() ? std::string("<null>") : expr_to_string(e->args[0]);
		return "union_get(" + u + ", tag=" + std::string(buf) + ")";
	}
	case EX_ANY: {
		if (e->max_len > 0) {
			snprintf(buf, sizeof(buf), "%llu", (unsigned long long)e->max_len);
			return "#any(" + type_to_string(e->type) + ", max_len=" + std::string(buf) + ")";
		}
		return "#any(" + type_to_string(e->type) + ")";
	}
	case EX_LEN_CONST: {
		uint64_t lv = e->max_len != 0 ? e->max_len : e->bv_val.lo;
		snprintf(buf, sizeof(buf), "%llu", (unsigned long long)lv);
		return std::string(buf);
	}
	}
	return "<expr>";
}

std::string hash_func_contract(const Func &fn) {
	std::string buf;
	buf.reserve(512);
	buf.append("CONTRACT_V2|");
	vir_impl::append_str(&buf, fn.name);
	vir_impl::append_str(&buf, fn.qualified_name);

	buf.append("PARAMS[");
	vir_impl::append_u64(&buf, (uint64_t)fn.params.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.params.size(); i++) {
		vir_impl::canon_param(fn.params[i], &buf);
	}
	buf.append("]RETS[");
	vir_impl::append_u64(&buf, (uint64_t)fn.returns.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.returns.size(); i++) {
		vir_impl::canon_param(fn.returns[i], &buf);
	}
	buf.append("]PRE[");
	vir_impl::append_u64(&buf, (uint64_t)fn.preconditions.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.preconditions.size(); i++) {
		vir_impl::canon_expr(fn.preconditions[i], &buf);
	}
	buf.append("]POST[");
	vir_impl::append_u64(&buf, (uint64_t)fn.postconditions.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.postconditions.size(); i++) {
		vir_impl::canon_expr(fn.postconditions[i], &buf);
	}
	buf.append("]MOD[");
	vir_impl::append_u64(&buf, (uint64_t)fn.modifies.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.modifies.size(); i++) {
		vir_impl::append_str(&buf, fn.modifies[i]);
	}
	buf.append("]GROWS[");
	vir_impl::append_u64(&buf, (uint64_t)fn.grows.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.grows.size(); i++) {
		vir_impl::append_str(&buf, fn.grows[i]);
	}
	buf.append("]GROWS_E[");
	vir_impl::append_u64(&buf, (uint64_t)fn.grows_exprs.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.grows_exprs.size(); i++) {
		vir_impl::canon_expr(fn.grows_exprs[i], &buf);
	}
	buf.append("]DEC[");
	vir_impl::append_u64(&buf, (uint64_t)fn.decreases.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.decreases.size(); i++) {
		vir_impl::canon_expr(fn.decreases[i], &buf);
	}
	buf.append("]MF[");
	vir_impl::append_u64(&buf, (uint64_t)fn.modifies_fields.size());
	buf.push_back(':');
	for (size_t i = 0; i < fn.modifies_fields.size(); i++) {
		vir_impl::append_str(&buf, fn.modifies_fields[i].first);
		vir_impl::append_str(&buf, fn.modifies_fields[i].second);
	}
	buf.append("]FLAGS(");
	vir_impl::append_bool(&buf, fn.is_wrapping);
	vir_impl::append_bool(&buf, fn.is_no_overflow);
	vir_impl::append_bool(&buf, fn.is_trusted);
	vir_impl::append_bool(&buf, fn.is_pure);
	vir_impl::append_bool(&buf, fn.is_ghost);
	vir_impl::append_bool(&buf, fn.is_opaque);
	vir_impl::append_bool(&buf, fn.check_oom);
	vir_impl::append_u64(&buf, (uint64_t)fn.fuel);
	buf.push_back(')');

	if (fn.is_pure_ghost_spec()) {
		buf.append("SPEC_BODY(");
		vir_impl::canon_expr(fn.spec_body, &buf);
		buf.push_back(')');
	}

	return sha256_hex(buf);
}

std::string hash_func_body(const Program &prog, const Func &fn) {
	std::string buf;
	buf.reserve(1024);
	buf.append("BODY_V2|");
	vir_impl::append_bool(&buf, fn.has_body);
	vir_impl::canon_stmt(fn.body, &buf);
	buf.append("|SPEC|");
	vir_impl::canon_expr(fn.spec_body, &buf);

	vir_impl::DepCollector deps(prog);
	for (size_t i = 0; i < fn.params.size(); i++) {
		deps.visit_type(fn.params[i].type);
		deps.visit_expr(fn.params[i].refinement);
	}
	for (size_t i = 0; i < fn.returns.size(); i++) {
		deps.visit_type(fn.returns[i].type);
		deps.visit_expr(fn.returns[i].refinement);
	}
	for (size_t i = 0; i < fn.preconditions.size(); i++) {
		deps.visit_expr(fn.preconditions[i]);
	}
	for (size_t i = 0; i < fn.postconditions.size(); i++) {
		deps.visit_expr(fn.postconditions[i]);
	}
	for (size_t i = 0; i < fn.decreases.size(); i++) {
		deps.visit_expr(fn.decreases[i]);
	}
	deps.visit_stmt(fn.body);
	deps.visit_expr(fn.spec_body);

	std::vector<std::string> struct_names = vir_impl::sorted_set(deps.structs);
	buf.append("|STRUCTS[");
	vir_impl::append_u64(&buf, (uint64_t)struct_names.size());
	buf.push_back(':');
	for (size_t i = 0; i < struct_names.size(); i++) {
		const StructDef *sd = prog.find_struct(struct_names[i]);
		if (sd) {
			vir_impl::canon_struct_def(*sd, &buf);
		} else {
			vir_impl::append_str(&buf, struct_names[i]);
		}
	}

	std::vector<std::string> enum_names = vir_impl::sorted_set(deps.enums);
	buf.append("]|ENUMS[");
	vir_impl::append_u64(&buf, (uint64_t)enum_names.size());
	buf.push_back(':');
	for (size_t i = 0; i < enum_names.size(); i++) {
		const EnumDef *ed = prog.find_enum(enum_names[i]);
		if (ed) {
			vir_impl::canon_enum_def(*ed, &buf);
		} else {
			vir_impl::append_str(&buf, enum_names[i]);
		}
	}

	std::vector<std::string> union_names = vir_impl::sorted_set(deps.unions);
	buf.append("]|UNIONS[");
	vir_impl::append_u64(&buf, (uint64_t)union_names.size());
	buf.push_back(':');
	for (size_t i = 0; i < union_names.size(); i++) {
		const UnionDef *ud = prog.find_union(union_names[i]);
		if (ud) {
			vir_impl::canon_union_def(*ud, &buf);
		} else {
			vir_impl::append_str(&buf, union_names[i]);
		}
	}

	std::vector<std::string> callee_names = vir_impl::sorted_set(deps.callees);
	buf.append("]|CALLEES[");
	vir_impl::append_u64(&buf, (uint64_t)callee_names.size());
	buf.push_back(':');
	for (size_t i = 0; i < callee_names.size(); i++) {
		vir_impl::append_str(&buf, callee_names[i]);
		const Func *callee = prog.find_func(callee_names[i]);
		if (callee) {
			vir_impl::append_str(&buf, hash_func_contract(*callee));
			if (deps.spec_callees.count(callee_names[i]) > 0 && callee->spec_body && !callee->is_pure_ghost_spec()) {
				buf.append("PURE_SPEC(");
				vir_impl::canon_expr(callee->spec_body, &buf);
				buf.push_back(')');
			}
		} else {
			vir_impl::append_str(&buf, "<external>");
		}
	}
	buf.push_back(']');

	return sha256_hex(buf);
}

} // namespace vir
} // namespace odin_verify
