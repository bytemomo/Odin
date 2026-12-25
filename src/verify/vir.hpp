#ifndef ODIN_VERIFY_VIR_HPP
#define ODIN_VERIFY_VIR_HPP

#include <stdint.h>
#include <stddef.h>
#include <string>
#include <vector>
#include <memory>
#include <unordered_map>

namespace odin_verify {
namespace vir {

struct SourcePos {
	std::string file;
	int         line;
	int         col;
	SourcePos() : line(0), col(0) {}
	SourcePos(std::string f, int l, int c) : file(std::move(f)), line(l), col(c) {}
};

enum TypeKind {
	TY_BOOL = 0,
	TY_BV,
	TY_MATH_INT,
	TY_ENUM,
	TY_STRUCT,
	TY_UNION,
	TY_SLICE,
	TY_DYN_ARRAY,
	TY_FIXED_ARRAY,
	TY_MAP,
	TY_BIT_SET,
	TY_FLOAT,
	TY_REF,
	TY_UNIT,
};

struct Type {
	TypeKind    kind;
	uint32_t    bv_width;
	bool        is_signed;
	std::string name;
	std::shared_ptr<Type> key;
	std::shared_ptr<Type> elem;
	uint64_t    array_len;
	int64_t     bit_set_lo;
	int64_t     bit_set_hi;

	Type() : kind(TY_UNIT), bv_width(0), is_signed(false), array_len(0), bit_set_lo(0), bit_set_hi(0) {}

	static Type make_unit() { Type t; t.kind = TY_UNIT; return t; }
	static Type make_bool() { Type t; t.kind = TY_BOOL; return t; }
	static Type make_math_int() { Type t; t.kind = TY_MATH_INT; return t; }
	static Type make_bv(uint32_t width, bool is_signed) {
		Type t; t.kind = TY_BV; t.bv_width = width; t.is_signed = is_signed; return t;
	}
	static Type make_enum(std::string name, uint32_t width, bool is_signed) {
		Type t; t.kind = TY_ENUM; t.name = std::move(name); t.bv_width = width; t.is_signed = is_signed; return t;
	}
	static Type make_struct(std::string name) {
		Type t; t.kind = TY_STRUCT; t.name = std::move(name); return t;
	}
	static Type make_union(std::string name) {
		Type t; t.kind = TY_UNION; t.name = std::move(name); return t;
	}
	static Type make_slice(const Type &elem_t) {
		Type t; t.kind = TY_SLICE; t.elem = std::make_shared<Type>(elem_t); return t;
	}
	static Type make_dyn_array(const Type &elem_t) {
		Type t; t.kind = TY_DYN_ARRAY; t.elem = std::make_shared<Type>(elem_t); return t;
	}
	static Type make_fixed_array(const Type &elem_t, uint64_t len) {
		Type t; t.kind = TY_FIXED_ARRAY; t.elem = std::make_shared<Type>(elem_t); t.array_len = len; return t;
	}
	static Type make_map(const Type &key_t, const Type &val_t) {
		Type t; t.kind = TY_MAP; t.key = std::make_shared<Type>(key_t); t.elem = std::make_shared<Type>(val_t); return t;
	}
	static Type make_bit_set(uint32_t width, int64_t lo, int64_t hi) {
		Type t; t.kind = TY_BIT_SET; t.bv_width = width; t.bit_set_lo = lo; t.bit_set_hi = hi; return t;
	}
	static Type make_float(uint32_t width) {
		Type t; t.kind = TY_FLOAT; t.bv_width = width; return t;
	}
	static Type make_ref(const Type &inner) {
		Type t; t.kind = TY_REF; t.elem = std::make_shared<Type>(inner); return t;
	}

	bool equals(const Type &o) const {
		if (kind != o.kind) return false;
		if (bv_width != o.bv_width || is_signed != o.is_signed) return false;
		if (name != o.name || array_len != o.array_len) return false;
		if (bit_set_lo != o.bit_set_lo || bit_set_hi != o.bit_set_hi) return false;
		if ((bool)key != (bool)o.key) return false;
		if (key && !key->equals(*o.key)) return false;
		if ((bool)elem != (bool)o.elem) return false;
		if (elem && !elem->equals(*o.elem)) return false;
		return true;
	}
};

struct U128 {
	uint64_t lo;
	uint64_t hi;
	U128() : lo(0), hi(0) {}
	U128(uint64_t l) : lo(l), hi(0) {}
	U128(uint64_t h, uint64_t l) : lo(l), hi(h) {}
	bool is_zero() const { return lo == 0 && hi == 0; }
	bool operator==(const U128 &o) const { return lo == o.lo && hi == o.hi; }
	bool operator!=(const U128 &o) const { return !(*this == o); }
};

enum ExprKind {
	EX_BOOL_LIT = 0,
	EX_BV_LIT,
	EX_INT_LIT,
	EX_VAR,
	EX_OLD,
	EX_UNARY,
	EX_BINARY,
	EX_ITE,
	EX_CAST,
	EX_MATH_INT,
	EX_STRUCT_MK,
	EX_STRUCT_GET,
	EX_STRUCT_SET,
	EX_SLICE_LEN,
	EX_SLICE_GET,
	EX_SLICE_SET,
	EX_SLICE_SUB,
	EX_SLICE_MK,
	EX_SLICE_CAP,
	EX_MAP_MK,
	EX_MAP_LEN,
	EX_MAP_HAS,
	EX_MAP_GET,
	EX_MAP_SET,
	EX_MAP_DEL,
	EX_BITSET_IN,
	EX_FORALL,
	EX_EXISTS,
	EX_SPEC_CALL,
	EX_NO_OVERFLOW,
	EX_UNION_MK,
	EX_UNION_TAG,
	EX_UNION_GET,
	EX_ANY,
	EX_LEN_CONST,
};

enum UnaryOp {
	UOP_NOT = 0,
	UOP_BV_NOT,
	UOP_NEG,
	UOP_CLZ,
	UOP_CTZ,
	UOP_POPCOUNT,
	UOP_ABS,
	UOP_BITREV,
	UOP_BSWAP,
};

enum BinaryOp {
	BOP_AND = 0,
	BOP_OR,
	BOP_IMPLIES,
	BOP_EQ,
	BOP_NE,
	BOP_ADD,
	BOP_SUB,
	BOP_MUL,
	BOP_UDIV,
	BOP_SDIV,
	BOP_UREM,
	BOP_SREM,
	BOP_BIT_AND,
	BOP_BIT_OR,
	BOP_BIT_XOR,
	BOP_BIT_AND_NOT,
	BOP_SHL,
	BOP_LSHR,
	BOP_ASHR,
	BOP_ULT,
	BOP_ULE,
	BOP_UGT,
	BOP_UGE,
	BOP_SLT,
	BOP_SLE,
	BOP_SGT,
	BOP_SGE,
	BOP_INT_ADD,
	BOP_INT_SUB,
	BOP_INT_MUL,
	BOP_INT_DIV,
	BOP_INT_MOD,
	BOP_INT_LT,
	BOP_INT_LE,
	BOP_INT_GT,
	BOP_INT_GE,
};

enum OverflowOp {
	OVF_ADD = 0,
	OVF_SUB,
	OVF_MUL,
	OVF_NEG,
	OVF_SDIV,
};

struct Expr;
typedef std::shared_ptr<Expr> ExprPtr;

struct Expr {
	ExprKind    kind;
	Type        type;
	SourcePos   pos;

	bool        bool_val;
	U128        bv_val;
	std::string int_str;
	std::string name;
	std::string field_or_callee;
	std::vector<std::string> field_names;

	UnaryOp     uop;
	BinaryOp    bop;
	OverflowOp  ovf_op;
	bool        is_signed_op;
	bool        wrapping;

	std::string binder;
	Type        binder_type;
	bool        is_range_quant;
	bool        range_inclusive;

	std::vector<ExprPtr> args;
	std::vector<std::vector<ExprPtr>> triggers;
	uint64_t    max_len;
	int         union_tag;

	Expr()
		: kind(EX_BOOL_LIT), bool_val(false), uop(UOP_NOT), bop(BOP_AND),
		  ovf_op(OVF_ADD), is_signed_op(false), wrapping(false),
		  is_range_quant(false), range_inclusive(false), max_len(0), union_tag(0) {}
};

inline ExprPtr make_bool(bool v, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_BOOL_LIT; e->type = Type::make_bool(); e->bool_val = v; e->pos = pos;
	return e;
}
inline ExprPtr make_bv(uint64_t hi, uint64_t lo, uint32_t width, bool is_signed, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_BV_LIT; e->type = Type::make_bv(width, is_signed); e->bv_val = U128(hi, lo); e->pos = pos;
	return e;
}
inline ExprPtr make_int_lit(const std::string &dec, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_INT_LIT; e->type = Type::make_math_int(); e->int_str = dec; e->pos = pos;
	return e;
}
inline ExprPtr make_var(const std::string &name, const Type &t, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_VAR; e->name = name; e->type = t; e->pos = pos;
	return e;
}
inline ExprPtr make_old(const ExprPtr &inner, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_OLD; e->type = inner->type; e->args.push_back(inner); e->pos = pos;
	return e;
}
inline ExprPtr make_unary(UnaryOp op, const ExprPtr &a, const Type &t, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_UNARY; e->uop = op; e->type = t; e->args.push_back(a); e->pos = pos;
	return e;
}
inline ExprPtr make_binary(BinaryOp op, const ExprPtr &a, const ExprPtr &b, const Type &t, bool wrapping = false, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_BINARY; e->bop = op; e->type = t; e->wrapping = wrapping;
	e->args.push_back(a); e->args.push_back(b); e->pos = pos;
	return e;
}
inline ExprPtr make_ite(const ExprPtr &cond, const ExprPtr &t_expr, const ExprPtr &f_expr, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_ITE; e->type = t_expr->type;
	e->args.push_back(cond); e->args.push_back(t_expr); e->args.push_back(f_expr); e->pos = pos;
	return e;
}
inline ExprPtr make_cast(const ExprPtr &a, const Type &dst, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_CAST; e->type = dst; e->args.push_back(a); e->pos = pos;
	return e;
}
inline ExprPtr make_math_int(const ExprPtr &a, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_MATH_INT; e->type = Type::make_math_int(); e->args.push_back(a); e->pos = pos;
	return e;
}
inline ExprPtr make_no_overflow(OverflowOp op, const ExprPtr &a, const ExprPtr &b, bool is_signed, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_NO_OVERFLOW; e->ovf_op = op; e->is_signed_op = is_signed; e->type = Type::make_bool();
	e->args.push_back(a);
	if (b) e->args.push_back(b);
	e->pos = pos;
	return e;
}
inline ExprPtr make_struct_mk(const Type &st_type, const std::vector<std::string> &fnames, const std::vector<ExprPtr> &fvals, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_STRUCT_MK; e->type = st_type; e->field_names = fnames; e->args = fvals; e->pos = pos;
	return e;
}
inline ExprPtr make_struct_get(const ExprPtr &base, const std::string &field, const Type &ftype, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_STRUCT_GET; e->type = ftype; e->field_or_callee = field; e->args.push_back(base); e->pos = pos;
	return e;
}
inline ExprPtr make_struct_set(const ExprPtr &base, const std::string &field, const ExprPtr &val, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_STRUCT_SET; e->type = base->type; e->field_or_callee = field;
	e->args.push_back(base); e->args.push_back(val); e->pos = pos;
	return e;
}
inline ExprPtr make_slice_len(const ExprPtr &s, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_SLICE_LEN; e->type = Type::make_bv(64, true); e->args.push_back(s); e->pos = pos;
	return e;
}
inline ExprPtr make_slice_cap(const ExprPtr &s, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_SLICE_CAP; e->type = Type::make_bv(64, true); e->args.push_back(s); e->pos = pos;
	return e;
}
inline ExprPtr make_slice_get(const ExprPtr &s, const ExprPtr &idx, const Type &elem_t, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_SLICE_GET; e->type = elem_t; e->args.push_back(s); e->args.push_back(idx); e->pos = pos;
	return e;
}
inline ExprPtr make_slice_set(const ExprPtr &s, const ExprPtr &idx, const ExprPtr &val, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_SLICE_SET; e->type = s->type; e->args.push_back(s); e->args.push_back(idx); e->args.push_back(val); e->pos = pos;
	return e;
}
inline ExprPtr make_slice_sub(const ExprPtr &s, const ExprPtr &lo, const ExprPtr &hi, const Type &slice_t, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_SLICE_SUB; e->type = slice_t; e->args.push_back(s); e->args.push_back(lo); e->args.push_back(hi); e->pos = pos;
	return e;
}
inline ExprPtr make_map_mk(const Type &map_t, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_MAP_MK; e->type = map_t; e->pos = pos;
	return e;
}
inline ExprPtr make_map_len(const ExprPtr &m, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_MAP_LEN; e->type = Type::make_bv(64, true); e->args.push_back(m); e->pos = pos;
	return e;
}
inline ExprPtr make_map_has(const ExprPtr &m, const ExprPtr &k, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_MAP_HAS; e->type = Type::make_bool(); e->args.push_back(m); e->args.push_back(k); e->pos = pos;
	return e;
}
inline ExprPtr make_map_get(const ExprPtr &m, const ExprPtr &k, const Type &val_t, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_MAP_GET; e->type = val_t; e->args.push_back(m); e->args.push_back(k); e->pos = pos;
	return e;
}
inline ExprPtr make_map_set(const ExprPtr &m, const ExprPtr &k, const ExprPtr &v, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_MAP_SET; e->type = m->type; e->args.push_back(m); e->args.push_back(k); e->args.push_back(v); e->pos = pos;
	return e;
}
inline ExprPtr make_map_del(const ExprPtr &m, const ExprPtr &k, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_MAP_DEL; e->type = m->type; e->args.push_back(m); e->args.push_back(k); e->pos = pos;
	return e;
}
inline ExprPtr make_spec_call(const std::string &callee, const std::vector<ExprPtr> &args, const Type &ret_t, const SourcePos &pos = SourcePos()) {
	ExprPtr e = std::make_shared<Expr>();
	e->kind = EX_SPEC_CALL; e->field_or_callee = callee; e->args = args; e->type = ret_t; e->pos = pos;
	return e;
}

enum ObligationKind {
	OB_PRE = 0,
	OB_POST,
	OB_LOOP_INV_INIT,
	OB_LOOP_INV_STEP,
	OB_DECREASES,
	OB_OVERFLOW,
	OB_UNDERFLOW,
	OB_DIV_ZERO,
	OB_SHIFT_BOUNDS,
	OB_SLICE_BOUNDS,
	OB_STRUCT_INV,
	OB_TYPE_REFINE,
	OB_UNION_TAG,
	OB_ENUM_VALID,
	OB_ASSERT,
	OB_ALIASING,
};

const char *obligation_kind_name(ObligationKind k);

struct Obligation {
	ObligationKind kind;
	SourcePos      pos;
	std::string    label;
	std::string    proc_name;
	ExprPtr        formula;
	std::vector<std::string> tracked_vars;

	Obligation() : kind(OB_ASSERT) {}
};

enum StmtKind {
	ST_ASSIGN = 0,
	ST_ASSUME,
	ST_ASSERT,
	ST_HAVOC,
	ST_SEQ,
	ST_BRANCH,
	ST_LOOP,
	ST_CALL,
	ST_RETURN,
	ST_NONDET_BRANCH,
	ST_OOM_CHECK,
	ST_SORT,
	ST_REVEAL,
};

struct Stmt;
typedef std::shared_ptr<Stmt> StmtPtr;

struct Stmt {
	StmtKind    kind;
	SourcePos   pos;
	std::string target_var;
	Type        target_type;
	ExprPtr     expr;
	Obligation  obligation;
	std::vector<StmtPtr> body;
	std::vector<StmtPtr> else_body;
	std::vector<ExprPtr> invariants;
	std::vector<ExprPtr> decreases;
	std::vector<std::string> modified_vars;
	std::string callee;
	std::vector<ExprPtr> call_args;
	std::vector<std::string> call_rets;
	std::string break_var;
	bool        is_trusted_call;
	std::string sort_field;
	bool        sort_descending;
	ExprPtr     sort_lo;
	ExprPtr     sort_hi;

	Stmt() : kind(ST_SEQ), is_trusted_call(false), sort_descending(false) {}
};

struct Param {
	std::string name;
	Type        type;
	bool        is_mut_ref;
	bool        is_ghost;
	bool        mutates_slice;
	ExprPtr     refinement;
	Param() : is_mut_ref(false), is_ghost(false), mutates_slice(false) {}
};

struct FieldDef {
	std::string name;
	Type        type;
	bool        is_ghost;
	ExprPtr     refinement;
	FieldDef() : is_ghost(false) {}
};

struct StructDef {
	std::string           name;
	std::vector<FieldDef> fields;
	std::vector<ExprPtr>  invariants;
	std::string           binder;
};

struct EnumVariant {
	std::string name;
	int64_t     value;
	EnumVariant() : value(0) {}
};

struct EnumDef {
	std::string              name;
	uint32_t                 bv_width;
	bool                     is_signed;
	std::vector<EnumVariant> variants;
	EnumDef() : bv_width(64), is_signed(false) {}
};

struct UnionDef {
	std::string           name;
	std::vector<Type>     variants;
	std::vector<ExprPtr>  variant_refinements;
};

struct Func {
	std::string              name;
	std::string              qualified_name;
	SourcePos                pos;
	std::vector<Param>       params;
	std::vector<Param>       returns;
	std::vector<ExprPtr>     preconditions;
	std::vector<ExprPtr>     postconditions;
	std::vector<std::string> modifies;
	std::vector<std::pair<std::string, std::string>> modifies_fields;
	std::vector<std::string> grows;
	std::vector<ExprPtr>     grows_exprs;
	std::vector<ExprPtr>     decreases;
	bool                     is_wrapping;
	bool                     is_no_overflow;
	bool                     is_trusted;
	bool                     is_pure;
	bool                     is_ghost;
	bool                     is_opaque;
	bool                     is_target;
	bool                     is_strict;
	bool                     check_oom;
	bool                     has_body;
	uint32_t                 fuel;
	StmtPtr                  body;
	ExprPtr                  spec_body;

	Func()
		: is_wrapping(false), is_no_overflow(false), is_trusted(false),
		  is_pure(false), is_ghost(false), is_opaque(false), is_target(false), is_strict(false),
		  check_oom(false), has_body(false), fuel(2) {}

	bool is_pure_ghost_spec() const {
		return is_ghost && is_pure && postconditions.empty() && decreases.empty();
	}
};

struct Program {
	std::vector<StructDef> structs;
	std::vector<EnumDef>   enums;
	std::vector<UnionDef>  unions;
	std::vector<Func>      funcs;
	std::unordered_map<std::string, size_t> struct_index;
	std::unordered_map<std::string, size_t> enum_index;
	std::unordered_map<std::string, size_t> union_index;
	std::unordered_map<std::string, size_t> func_index;

	const StructDef *find_struct(const std::string &n) const {
		std::unordered_map<std::string, size_t>::const_iterator it = struct_index.find(n);
		return it == struct_index.end() ? nullptr : &structs[it->second];
	}
	const EnumDef *find_enum(const std::string &n) const {
		std::unordered_map<std::string, size_t>::const_iterator it = enum_index.find(n);
		return it == enum_index.end() ? nullptr : &enums[it->second];
	}
	const UnionDef *find_union(const std::string &n) const {
		std::unordered_map<std::string, size_t>::const_iterator it = union_index.find(n);
		return it == union_index.end() ? nullptr : &unions[it->second];
	}
	const Func *find_func(const std::string &n) const {
		std::unordered_map<std::string, size_t>::const_iterator it = func_index.find(n);
		return it == func_index.end() ? nullptr : &funcs[it->second];
	}
};

struct VC {
	Obligation               obligation;
	std::vector<std::pair<std::string, Type>> env;
	std::vector<ExprPtr>     assumptions;
	ExprPtr                  goal;
	std::vector<std::string> revealed_funcs;
};

struct CounterexampleBinding {
	std::string name;
	std::string formatted_value;
	Type        type;
};

enum CheckStatus {
	CHECK_PROVED = 0,
	CHECK_REFUTED,
	CHECK_UNKNOWN,
	CHECK_ERROR,
};

struct CheckResult {
	CheckStatus status;
	Obligation  obligation;
	std::string message;
	std::vector<CounterexampleBinding> model;
	std::vector<std::string> trace;
	uint64_t    elapsed_ms;
	uint64_t    states_explored;
	bool        from_cache;

	CheckResult() : status(CHECK_PROVED), elapsed_ms(0), states_explored(0), from_cache(false) {}
};

std::string expr_to_string(const ExprPtr &e);
std::string type_to_string(const Type &t);
std::string hash_func_contract(const Func &fn);
std::string hash_func_body(const Program &prog, const Func &fn);

} // namespace vir
} // namespace odin_verify

#endif
