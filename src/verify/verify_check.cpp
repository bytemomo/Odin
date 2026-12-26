gb_internal Scope *verify_make_temp_scope(Scope *parent) {
	Scope *s = permanent_alloc_item<Scope>();
	s->parent = parent;
	s->flags = ScopeFlag_ContextDefined;
	return s;
}

gb_internal Entity *verify_insert_binder(Scope *scope, Token tok, Type *type) {
	if (tok.kind != Token_Ident || tok.string.len == 0 || tok.string == "_") {
		return nullptr;
	}
	u32 hash = 0;
	InternedString interned = string_interner_insert(tok.string, 0, &hash);
	Entity *e = alloc_entity_variable(scope, tok, type, EntityState_Resolved);
	e->interned_name.store(interned, std::memory_order_relaxed);
	e->interned_name_hash.store(hash, std::memory_order_relaxed);
	e->flags |= EntityFlag_Used;
	scope_insert(scope, e);
	return e;
}

gb_internal void verify_init_isolated_decl(DeclInfo *d, Scope *scope) {
	d->scope = scope;
}

gb_internal void verify_destroy_isolated_decl(DeclInfo *d) {
	gb_unused(d);
}

gb_internal bool verify_is_pure_builtin(BuiltinProcId id) {
	if (id > BuiltinProc__atomic_begin && id < BuiltinProc__atomic_end) {
		return id == BuiltinProc_atomic_type_is_lock_free;
	}
	switch (id) {
	case BuiltinProc_alloca:
	case BuiltinProc_trap:
	case BuiltinProc_debug_trap:
	case BuiltinProc_mem_copy:
	case BuiltinProc_mem_copy_non_overlapping:
	case BuiltinProc_mem_zero:
	case BuiltinProc_mem_zero_volatile:
	case BuiltinProc_volatile_store:
	case BuiltinProc_unaligned_store:
	case BuiltinProc_non_temporal_store:
	case BuiltinProc_syscall:
	case BuiltinProc_syscall_bsd:
	case BuiltinProc_wasm_memory_grow:
	case BuiltinProc_valgrind_client_request:
	case BuiltinProc_c_va_start:
	case BuiltinProc_c_va_end:
	case BuiltinProc_c_va_copy:
	case BuiltinProc_c_va_arg:
	case BuiltinProc_objc_send:
	case BuiltinProc_soa_copy_from_slice:
	case BuiltinProc_simd_scatter:
	case BuiltinProc_simd_masked_store:
	case BuiltinProc_simd_masked_compress_store:
		return false;
	default:
		return true;
	}
}

gb_internal bool verify_attrs_have_name(Array<Ast *> const &attributes, String target);

gb_internal bool verify_is_pure_callee(Entity *e) {
	if (e == nullptr) {
		return false;
	}
	if (e->kind == Entity_Builtin) {
		return verify_is_pure_builtin(cast(BuiltinProcId)e->Builtin.id);
	}
	if (e->kind != Entity_Procedure) {
		return false;
	}
	VerifyClauseList *cl = verify_get_entity_clauses(e);
	if (cl != nullptr && cl->is_pure) {
		return true;
	}
	if (e->decl_info != nullptr && e->decl_info->proc_lit != nullptr) {
		Ast *pl = e->decl_info->proc_lit;
		VerifyClauseList *acl = verify_get_ast_clauses(pl);
		if (acl != nullptr && acl->is_pure) {
			return true;
		}
	}
	if (e->decl_info != nullptr && verify_file_enabled(e->file) &&
	    verify_attrs_have_name(e->decl_info->attributes, str_lit("pure"))) {
		return true;
	}
	return false;
}

gb_internal void verify_check_purity_expr(Ast *node) {
	if (node == nullptr) {
		return;
	}
	VerifyExprNode *vn = verify_get_ast_expr(node);
	if (vn != nullptr) {
		verify_check_purity_expr(vn->range_lo);
		verify_check_purity_expr(vn->range_hi);
		verify_check_purity_expr(vn->arg0);
		verify_check_purity_expr(vn->arg1);
		verify_check_purity_expr(vn->max_len_expr);
		return;
	}
	switch (node->kind) {
	case Ast_ParenExpr:
		verify_check_purity_expr(node->ParenExpr.expr);
		break;
	case Ast_UnaryExpr:
		verify_check_purity_expr(node->UnaryExpr.expr);
		break;
	case Ast_BinaryExpr:
		verify_check_purity_expr(node->BinaryExpr.left);
		verify_check_purity_expr(node->BinaryExpr.right);
		break;
	case Ast_SelectorExpr:
		verify_check_purity_expr(node->SelectorExpr.expr);
		break;
	case Ast_IndexExpr:
		verify_check_purity_expr(node->IndexExpr.expr);
		verify_check_purity_expr(node->IndexExpr.index);
		break;
	case Ast_SliceExpr:
		verify_check_purity_expr(node->SliceExpr.expr);
		verify_check_purity_expr(node->SliceExpr.low);
		verify_check_purity_expr(node->SliceExpr.high);
		break;
	case Ast_DerefExpr:
		verify_check_purity_expr(node->DerefExpr.expr);
		break;
	case Ast_TypeCast:
		verify_check_purity_expr(node->TypeCast.expr);
		break;
	case Ast_AutoCast:
		verify_check_purity_expr(node->AutoCast.expr);
		break;
	case Ast_TernaryIfExpr:
		verify_check_purity_expr(node->TernaryIfExpr.cond);
		verify_check_purity_expr(node->TernaryIfExpr.x);
		verify_check_purity_expr(node->TernaryIfExpr.y);
		break;
	case Ast_TernaryWhenExpr:
		verify_check_purity_expr(node->TernaryWhenExpr.cond);
		verify_check_purity_expr(node->TernaryWhenExpr.x);
		verify_check_purity_expr(node->TernaryWhenExpr.y);
		break;
	case Ast_OrElseExpr:
		verify_check_purity_expr(node->OrElseExpr.x);
		verify_check_purity_expr(node->OrElseExpr.y);
		break;
	case Ast_CompoundLit:
		for (Ast *elem : node->CompoundLit.elems) {
			if (elem != nullptr && elem->kind == Ast_FieldValue) {
				verify_check_purity_expr(elem->FieldValue.value);
			} else {
				verify_check_purity_expr(elem);
			}
		}
		break;
	case Ast_CallExpr: {
		Ast *proc = unparen_expr(node->CallExpr.proc);
		if (proc != nullptr && proc->tav.mode != Addressing_Type && proc->tav.mode != Addressing_Invalid) {
			if (proc->kind == Ast_BasicDirective && verify_get_ast_expr(proc) != nullptr) {
				verify_check_purity_expr(proc);
			} else if (proc->tav.mode == Addressing_Builtin) {
				Entity *be = entity_of_node(proc);
				if (be != nullptr && be->kind == Entity_Builtin) {
					if (!verify_is_pure_builtin(cast(BuiltinProcId)be->Builtin.id)) {
						error(node, "Impure builtin '%.*s' cannot be called inside a verification clause", LIT(be->token.string));
					}
				}
			} else {
				Entity *callee = entity_of_node(proc);
				if (callee != nullptr && !verify_is_pure_callee(callee)) {
					error(node, "Impure procedure '%.*s' cannot be called inside a verification clause; mark it '@(pure)' or '@(ghost, pure)'", LIT(callee->token.string));
				}
			}
		}
		for (Ast *arg : node->CallExpr.args) {
			if (arg != nullptr && arg->kind == Ast_FieldValue) {
				verify_check_purity_expr(arg->FieldValue.value);
			} else {
				verify_check_purity_expr(arg);
			}
		}
		break;
	}
	}
}

gb_internal void verify_check_bool_clause_expr(CheckerContext *ctx, Ast *expr, char const *label, bool check_purity) {
	if (expr == nullptr) {
		return;
	}
	Operand o = {};
	check_expr_base(ctx, &o, expr, nullptr);
	if (o.mode != Addressing_Invalid && o.type != nullptr && !is_type_boolean(o.type)) {
		gbString ts = type_to_string(o.type);
		error(expr, "Expected boolean expression in %s, got '%s'", label, ts);
		gb_string_free(ts);
	}
	if (check_purity) {
		verify_check_purity_expr(expr);
	}
}

gb_internal void verify_check_int_clause_expr(CheckerContext *ctx, Ast *expr, char const *label) {
	if (expr == nullptr) {
		return;
	}
	Operand o = {};
	check_expr_base(ctx, &o, expr, nullptr);
	if (o.mode != Addressing_Invalid && o.type != nullptr && !is_type_integer(o.type)) {
		gbString ts = type_to_string(o.type);
		error(expr, "Expected integer expression in %s, got '%s'", label, ts);
		gb_string_free(ts);
	}
}

gb_internal Entity *verify_scope_lookup_str(Scope *s, String name) {
	if (s == nullptr || name.len == 0) return nullptr;
	u32 hash = 0;
	InternedString interned = string_interner_insert(name, 0, &hash);
	return scope_lookup(s, interned, hash);
}

gb_internal bool verify_is_in_proc_sig(CheckerContext *c) {
	return c != nullptr && c->scope != nullptr && (c->scope->flags & ScopeFlag_Proc) != 0 && c->curr_proc_decl == nullptr;
}

gb_internal bool verify_is_in_struct_fields(CheckerContext *c) {
	return c != nullptr && c->scope != nullptr && c->scope->node != nullptr && c->scope->node->kind == Ast_StructType;
}

gb_internal bool verify_expr_calls_slice_proc(CheckerContext *c, Ast *node, String binder_name, Type *elem_t) {
	if (c == nullptr || node == nullptr || c->scope == nullptr) return false;
	VerifyExprNode *vn = verify_get_ast_expr(node);
	if (vn != nullptr) {
		return verify_expr_calls_slice_proc(c, vn->arg0, binder_name, elem_t) ||
		       verify_expr_calls_slice_proc(c, vn->arg1, binder_name, elem_t);
	}
	switch (node->kind) {
	case Ast_ParenExpr:
		return verify_expr_calls_slice_proc(c, node->ParenExpr.expr, binder_name, elem_t);
	case Ast_UnaryExpr:
		return verify_expr_calls_slice_proc(c, node->UnaryExpr.expr, binder_name, elem_t);
	case Ast_BinaryExpr:
		return verify_expr_calls_slice_proc(c, node->BinaryExpr.left, binder_name, elem_t) ||
		       verify_expr_calls_slice_proc(c, node->BinaryExpr.right, binder_name, elem_t);
	case Ast_CallExpr: {
		Ast *p = unparen_expr(node->CallExpr.proc);
		Entity *pe = nullptr;
		if (p != nullptr && p->kind == Ast_Ident) {
			pe = verify_scope_lookup_str(c->scope, p->Ident.token.string);
		} else if (p != nullptr && p->kind == Ast_SelectorExpr && p->SelectorExpr.expr != nullptr &&
		           p->SelectorExpr.selector != nullptr && p->SelectorExpr.selector->kind == Ast_Ident) {
			Ast *lhs = unparen_expr(p->SelectorExpr.expr);
			if (lhs != nullptr && lhs->kind == Ast_Ident) {
				Entity *imp = verify_scope_lookup_str(c->scope, lhs->Ident.token.string);
				if (imp != nullptr && imp->kind == Entity_ImportName && imp->ImportName.scope != nullptr) {
					pe = verify_scope_lookup_str(imp->ImportName.scope, p->SelectorExpr.selector->Ident.token.string);
				}
			}
		}
		if (pe != nullptr && pe->kind == Entity_Procedure) {
			Type *pt = pe->type != nullptr ? base_type(pe->type) : nullptr;
			if (pt != nullptr && pt->kind == Type_Proc && pt->Proc.params != nullptr) {
				for (isize ai = 0; ai < node->CallExpr.args.count && ai < pt->Proc.params->Tuple.variables.count; ai++) {
					Ast *arg = unparen_expr(node->CallExpr.args[ai]);
					if (arg != nullptr && arg->kind == Ast_Ident && arg->Ident.token.string == binder_name) {
						Type *want = base_type(pt->Proc.params->Tuple.variables[ai]->type);
						Type *ebt = elem_t != nullptr ? base_type(elem_t) : nullptr;
						if (want != nullptr &&
						    (want->kind == Type_Slice || want->kind == Type_DynamicArray || want->kind == Type_Array) &&
						    (ebt == nullptr || ebt->kind != want->kind)) {
							return true;
						}
					}
				}
			} else if (pe->decl_info != nullptr && pe->decl_info->proc_lit != nullptr &&
			           pe->decl_info->proc_lit->kind == Ast_ProcLit &&
			           pe->decl_info->proc_lit->ProcLit.type != nullptr &&
			           pe->decl_info->proc_lit->ProcLit.type->kind == Ast_ProcType &&
			           pe->decl_info->proc_lit->ProcLit.type->ProcType.params != nullptr) {
				Ast *fl = pe->decl_info->proc_lit->ProcLit.type->ProcType.params;
				isize pi = 0;
				for (Ast *fld : fl->FieldList.list) {
					if (fld == nullptr || fld->kind != Ast_Field) continue;
					isize n = fld->Field.names.count > 0 ? fld->Field.names.count : 1;
					Ast *ft = fld->Field.type != nullptr ? unparen_expr(fld->Field.type) : nullptr;
					for (isize k = 0; k < n; k++, pi++) {
						if (pi < node->CallExpr.args.count && ft != nullptr) {
							Ast *arg = unparen_expr(node->CallExpr.args[pi]);
							if (arg != nullptr && arg->kind == Ast_Ident && arg->Ident.token.string == binder_name) {
								Type *ebt = elem_t != nullptr ? base_type(elem_t) : nullptr;
								if ((ft->kind == Ast_ArrayType || ft->kind == Ast_DynamicArrayType) &&
								    (ebt == nullptr || (ebt->kind != Type_Slice && ebt->kind != Type_DynamicArray && ebt->kind != Type_Array))) {
									return true;
								}
							}
						}
					}
				}
			}
		}
		for (Ast *arg : node->CallExpr.args) {
			if (verify_expr_calls_slice_proc(c, arg, binder_name, elem_t)) return true;
		}
		return false;
	}
	}
	return false;
}

gb_internal bool verify_maybe_hoist_call_to_slice(CheckerContext *c, Ast *elem_node, Type *elem_t) {
	Ast *arr = verify_get_slice_parent(elem_node);
	if (arr == nullptr) return false;
	VerifyClauseList *ecl = verify_get_ast_clauses(elem_node);
	if (ecl == nullptr) return false;
	for (VerifyClause const &item : ecl->items) {
		if (item.kind != VerifyClause_Refine) continue;
		String binder_name = item.binder.kind == Token_Ident ? item.binder.string : str_lit("it");
		if (verify_expr_calls_slice_proc(c, item.expr, binder_name, elem_t)) {
			verify_set_ast_clauses(elem_node, nullptr);
			verify_set_ast_clauses(arr, ecl);
			return true;
		}
	}
	return false;
}

gb_internal void verify_check_type_refinement_in_ctx(CheckerContext *c, Ast *type_node, Type *t, Token extra_binder) {
	if (c == nullptr || type_node == nullptr || t == nullptr || t == t_invalid) {
		return;
	}
	if (type_node->kind == Ast_StructType) {
		return;
	}
	VerifyClauseList *cl = verify_get_ast_clauses(type_node);
	if (cl == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	bool *already = map_get(&global_verify_state.ast_refinement_checked, type_node);
	if (already != nullptr && *already) {
		mutex_unlock(&global_verify_state.mutex);
		return;
	}
	map_set(&global_verify_state.ast_refinement_checked, type_node, true);
	mutex_unlock(&global_verify_state.mutex);

	for (VerifyClause const &item : cl->items) {
		if (item.kind != VerifyClause_Refine) {
			continue;
		}
		Scope *rscope = verify_make_temp_scope(c->scope);
		Token binder_tok = item.binder;
		if (binder_tok.kind != Token_Ident) {
			binder_tok.kind = Token_Ident;
			binder_tok.string = str_lit("it");
			binder_tok.pos = item.token.pos;
		}
		verify_insert_binder(rscope, binder_tok, t);
		if (extra_binder.kind == Token_Ident && extra_binder.string.len > 0 &&
		    extra_binder.string != "_" && extra_binder.string != binder_tok.string) {
			verify_insert_binder(rscope, extra_binder, t);
		}

		DeclInfo dummy = {};
		verify_init_isolated_decl(&dummy, rscope);
		CheckerContext rctx = *c;
		rctx.scope = rscope;
		rctx.decl = &dummy;
		rctx.curr_proc_decl = nullptr;
		verify_check_bool_clause_expr(&rctx, item.expr, "type refinement", true);
		verify_destroy_isolated_decl(&dummy);
	}
}

gb_internal void verify_check_attach_type_refinement(CheckerContext *c, Ast *type_node, Type *t) {
	if (c == nullptr || type_node == nullptr || t == nullptr || t == t_invalid) {
		return;
	}
	if (type_node->kind == Ast_StructType) {
		return;
	}
	if (verify_maybe_hoist_call_to_slice(c, type_node, t)) {
		return;
	}
	if (verify_is_in_proc_sig(c) || verify_is_in_struct_fields(c)) {
		return;
	}
	Token no_extra = {};
	verify_check_type_refinement_in_ctx(c, type_node, t, no_extra);
}

gb_internal void verify_check_attach_dep_type(CheckerContext *c, Ast *type_node, Type *t) {
	if (c == nullptr || type_node == nullptr || t == nullptr || t == t_invalid) {
		return;
	}
	VerifyDepType *dt = verify_get_ast_dep_type(type_node);
	if (dt == nullptr) {
		return;
	}
	verify_set_type_dep_type(t, dt);

	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	bool *already = map_get(&global_verify_state.ast_refinement_checked, type_node);
	if (already != nullptr && *already) {
		mutex_unlock(&global_verify_state.mutex);
		return;
	}
	map_set(&global_verify_state.ast_refinement_checked, type_node, true);
	mutex_unlock(&global_verify_state.mutex);

	bool any_untyped_param = dt->is_type_parametric;
	for (isize i = 0; i < dt->params.count; i++) {
		if (dt->params[i].type_expr != nullptr) {
			dt->params[i].checked_type = check_type(c, dt->params[i].type_expr);
		} else {
			any_untyped_param = true;
		}
	}

	if (dt->clauses == nullptr || any_untyped_param) {
		return;
	}

	for (VerifyClause const &item : dt->clauses->items) {
		if (item.kind != VerifyClause_Refine) {
			continue;
		}
		Scope *rscope = verify_make_temp_scope(c->scope);
		Token binder_tok = item.binder;
		if (binder_tok.kind != Token_Ident) {
			binder_tok.kind = Token_Ident;
			binder_tok.string = str_lit("it");
			binder_tok.pos = item.token.pos;
		}
		verify_insert_binder(rscope, binder_tok, t);
		for (isize i = 0; i < dt->params.count; i++) {
			Type *pt = dt->params[i].checked_type;
			if (pt != nullptr && pt != t_invalid) {
				verify_insert_binder(rscope, dt->params[i].name, pt);
			}
		}

		DeclInfo dummy = {};
		verify_init_isolated_decl(&dummy, rscope);
		CheckerContext rctx = *c;
		rctx.scope = rscope;
		rctx.decl = &dummy;
		rctx.curr_proc_decl = nullptr;
		verify_check_bool_clause_expr(&rctx, item.expr, "dependent type refinement", true);
		verify_destroy_isolated_decl(&dummy);
	}
}

gb_internal Entity *verify_lookup_type_entity_quiet(CheckerContext *c, Ast *expr) {
	Ast *u = unparen_expr(expr);
	if (u == nullptr || c == nullptr || c->scope == nullptr) {
		return nullptr;
	}
	if (u->kind == Ast_Ident) {
		Entity *e = verify_scope_lookup_str(c->scope, u->Ident.token.string);
		if (e != nullptr && e->kind == Entity_TypeName) {
			return e;
		}
		return nullptr;
	}
	if (u->kind == Ast_SelectorExpr && u->SelectorExpr.expr != nullptr &&
	    u->SelectorExpr.selector != nullptr && u->SelectorExpr.selector->kind == Ast_Ident) {
		Ast *lhs = unparen_expr(u->SelectorExpr.expr);
		if (lhs != nullptr && lhs->kind == Ast_Ident) {
			Entity *pkg_e = verify_scope_lookup_str(c->scope, lhs->Ident.token.string);
			if (pkg_e != nullptr && pkg_e->kind == Entity_ImportName && pkg_e->ImportName.scope != nullptr) {
				Entity *e = verify_scope_lookup_str(pkg_e->ImportName.scope, u->SelectorExpr.selector->Ident.token.string);
				if (e != nullptr && e->kind == Entity_TypeName) {
					return e;
				}
			}
		}
	}
	return nullptr;
}

gb_internal Ast *verify_subst_type_ast_rec(Ast *node, AstFile *f, Array<VerifyDepParam> const &params, Array<Ast *> const &args) {
	if (node == nullptr) return nullptr;
	if (node->kind == Ast_Ident) {
		for (isize i = 0; i < params.count && i < args.count; i++) {
			if (params[i].is_type_param && node->Ident.token.string == params[i].name.string) {
				return clone_ast(args[i], f);
			}
		}
	}
	Ast *n = clone_ast(node, f);
	if (n == nullptr) return nullptr;
	switch (n->kind) {
	case Ast_ParenExpr:
		n->ParenExpr.expr = verify_subst_type_ast_rec(node->ParenExpr.expr, f, params, args);
		break;
	case Ast_PointerType:
		n->PointerType.type = verify_subst_type_ast_rec(node->PointerType.type, f, params, args);
		break;
	case Ast_MultiPointerType:
		n->MultiPointerType.type = verify_subst_type_ast_rec(node->MultiPointerType.type, f, params, args);
		break;
	case Ast_ArrayType:
		n->ArrayType.count = verify_subst_type_ast_rec(node->ArrayType.count, f, params, args);
		n->ArrayType.elem = verify_subst_type_ast_rec(node->ArrayType.elem, f, params, args);
		break;
	case Ast_DynamicArrayType:
		n->DynamicArrayType.elem = verify_subst_type_ast_rec(node->DynamicArrayType.elem, f, params, args);
		break;
	case Ast_MapType:
		n->MapType.key = verify_subst_type_ast_rec(node->MapType.key, f, params, args);
		n->MapType.value = verify_subst_type_ast_rec(node->MapType.value, f, params, args);
		break;
	case Ast_DistinctType:
		n->DistinctType.type = verify_subst_type_ast_rec(node->DistinctType.type, f, params, args);
		break;
	case Ast_CallExpr:
		n->CallExpr.proc = verify_subst_type_ast_rec(node->CallExpr.proc, f, params, args);
		for (isize i = 0; i < node->CallExpr.args.count; i++) {
			n->CallExpr.args[i] = verify_subst_type_ast_rec(node->CallExpr.args[i], f, params, args);
		}
		break;
	}
	return n;
}

gb_internal void verify_check_dep_type_inst_args(CheckerContext *ctx, Ast *call_node, VerifyDepTypeInst *inst) {
	if (ctx == nullptr || inst == nullptr || inst->dep_type == nullptr || inst->args_checked) {
		return;
	}
	inst->args_checked = true;
	VerifyDepType *dt = inst->dep_type;
	if (inst->args.count != dt->params.count) {
		error(call_node, "Dependent type '%.*s' expects %td arguments, got %td",
		      LIT(inst->type_entity->token.string), dt->params.count, inst->args.count);
		return;
	}
	array_init(&inst->arg_types, permanent_allocator(), inst->args.count);
	bool need_inst_clause_check = dt->is_type_parametric;
	for (isize i = 0; i < inst->args.count; i++) {
		inst->arg_types[i] = nullptr;
		if (dt->params[i].is_type_param) {
			continue;
		}
		if (dt->params[i].type_expr == nullptr) {
			need_inst_clause_check = true;
		}
		Ast *arg = inst->args[i];
		if (arg == nullptr) continue;
		Operand o = {};
		check_expr_base(ctx, &o, arg, dt->params[i].checked_type);
		verify_check_purity_expr(arg);
		if (o.mode != Addressing_Invalid && o.type != nullptr) {
			inst->arg_types[i] = o.type;
		}
		if (o.mode != Addressing_Invalid && o.type != nullptr && dt->params[i].checked_type != nullptr &&
		    dt->params[i].checked_type != t_invalid) {
			Type *want = dt->params[i].checked_type;
			Type *got = o.type;
			if (!are_types_identical(got, want)) {
				bool compat = false;
				if (is_type_pointer(want) && are_types_identical(got, type_deref(want))) {
					compat = true;
				} else if (is_type_pointer(got) && are_types_identical(type_deref(got), want)) {
					compat = true;
				}
				if (!compat) {
					check_assignment(ctx, &o, want, str_lit("dependent type argument"));
				}
			}
		}
	}

	if (need_inst_clause_check && dt->clauses != nullptr && inst->resolved_type != nullptr && inst->resolved_type != t_invalid) {
		AstFile *clone_file = dt->decl_file != nullptr ? dt->decl_file : ctx->file;
		VerifyClauseList *icl = permanent_alloc_item<VerifyClauseList>();
		array_init(&icl->items, permanent_allocator(), 0, dt->clauses->items.count);
		Scope *base_scope = (inst->type_entity != nullptr && inst->type_entity->scope != nullptr)
			? inst->type_entity->scope
			: ctx->scope;

		for (VerifyClause const &src_item : dt->clauses->items) {
			if (src_item.kind != VerifyClause_Refine || src_item.expr == nullptr) continue;
			VerifyClause citem = src_item;
			citem.expr = clone_ast(src_item.expr, clone_file);
			array_add(&icl->items, citem);

			Scope *rscope = verify_make_temp_scope(base_scope);
			Token binder_tok = citem.binder;
			if (binder_tok.kind != Token_Ident) {
				binder_tok.kind = Token_Ident;
				binder_tok.string = str_lit("it");
				binder_tok.pos = citem.token.pos;
			}
			verify_insert_binder(rscope, binder_tok, inst->resolved_type);
			for (isize pi = 0; pi < dt->params.count; pi++) {
				if (dt->params[pi].is_type_param) continue;
				Type *pt = (pi < inst->arg_types.count && inst->arg_types[pi] != nullptr)
					? inst->arg_types[pi]
					: dt->params[pi].checked_type;
				if (pt != nullptr && pt != t_invalid) {
					verify_insert_binder(rscope, dt->params[pi].name, pt);
				}
			}

			DeclInfo dummy = {};
			verify_init_isolated_decl(&dummy, rscope);
			CheckerContext rctx = *ctx;
			rctx.scope = rscope;
			rctx.decl = &dummy;
			rctx.curr_proc_decl = nullptr;
			verify_check_bool_clause_expr(&rctx, citem.expr, "dependent type refinement", true);
			verify_destroy_isolated_decl(&dummy);
		}
		inst->inst_clauses = icl;
	}
}

gb_internal bool verify_check_dep_type_inst(CheckerContext *c, Ast *call_node, Type **type_out, Type *named_type) {
	if (c == nullptr || call_node == nullptr || call_node->kind != Ast_CallExpr) {
		return false;
	}
	if (!verify_file_enabled(c->file)) {
		return false;
	}
	Entity *ent = verify_lookup_type_entity_quiet(c, call_node->CallExpr.proc);
	if (ent == nullptr) {
		return false;
	}
	VerifyDepType *dt = verify_get_entity_dep_type(ent);
	if (dt == nullptr && ent->type != nullptr) {
		dt = verify_get_type_dep_type(ent->type);
	}
	if (dt == nullptr) {
		return false;
	}
	if (ent->state.load() != EntityState_Resolved) {
		check_entity_decl(c, ent, nullptr, nullptr);
	}
	if (ent->type == nullptr || ent->type == t_invalid) {
		return false;
	}

	VerifyDepTypeInst *inst = verify_get_ast_dep_type_inst(call_node);
	if (inst == nullptr) {
		inst = permanent_alloc_item<VerifyDepTypeInst>();
		inst->dep_type = dt;
		inst->type_entity = ent;
		inst->args_checked = false;
		array_init(&inst->args, permanent_allocator(), 0, call_node->CallExpr.args.count);
		for (Ast *a : call_node->CallExpr.args) {
			array_add(&inst->args, a);
		}
		verify_set_ast_dep_type_inst(call_node, inst);
	}

	if (dt->is_type_parametric && dt->rhs_template != nullptr) {
		if (inst->args.count != dt->params.count) {
			error(call_node, "Dependent type '%.*s' expects %td arguments, got %td",
			      LIT(ent->token.string), dt->params.count, inst->args.count);
			*type_out = t_invalid;
			return true;
		}
		if (inst->resolved_type_ast == nullptr) {
			Ast *subst_ast = verify_subst_type_ast_rec(dt->rhs_template, c->file, dt->params, inst->args);
			if (subst_ast != nullptr) {
				verify_set_ast_clauses(subst_ast, nullptr);
			}
			inst->resolved_type_ast = subst_ast;
		}
		Type *rt = inst->resolved_type;
		if (rt == nullptr) {
			rt = check_type_expr(c, inst->resolved_type_ast, named_type);
			inst->resolved_type = rt;
		}
		*type_out = rt != nullptr ? rt : t_invalid;
		set_base_type(named_type, *type_out);
	} else {
		inst->resolved_type = ent->type;
		*type_out = ent->type;
		set_base_type(named_type, *type_out);
	}

	if (!verify_is_in_proc_sig(c) && !verify_is_in_struct_fields(c)) {
		verify_check_dep_type_inst_args(c, call_node, inst);
	}
	return true;
}

gb_internal void verify_check_type_ast_deferred(CheckerContext *ctx, Ast *type_ast, Type *t, Token extra_binder) {
	if (ctx == nullptr || type_ast == nullptr || t == nullptr || t == t_invalid) {
		return;
	}
	Ast *u = unparen_expr(type_ast);
	if (u == nullptr) return;
	VerifyDepTypeInst *inst = verify_get_ast_dep_type_inst(u);
	if (inst != nullptr) {
		verify_check_dep_type_inst_args(ctx, u, inst);
		if (inst->resolved_type_ast != nullptr && inst->resolved_type != nullptr) {
			Token no_extra = {};
			verify_check_type_ast_deferred(ctx, inst->resolved_type_ast, inst->resolved_type, no_extra);
		}
	}
	if (verify_get_ast_clauses(u) != nullptr) {
		verify_check_type_refinement_in_ctx(ctx, u, t, extra_binder);
	}
	Type *bt = base_type(t);
	Token no_extra = {};
	if (u->kind == Ast_ArrayType && u->ArrayType.elem != nullptr && bt != nullptr) {
		Type *et = bt->kind == Type_Slice ? bt->Slice.elem : (bt->kind == Type_Array ? bt->Array.elem : nullptr);
		if (et != nullptr) {
			if (verify_maybe_hoist_call_to_slice(ctx, u->ArrayType.elem, et)) {
				verify_check_type_refinement_in_ctx(ctx, u, t, extra_binder);
			} else {
				verify_check_type_ast_deferred(ctx, u->ArrayType.elem, et, no_extra);
			}
		}
	} else if (u->kind == Ast_DynamicArrayType && u->DynamicArrayType.elem != nullptr && bt != nullptr && bt->kind == Type_DynamicArray) {
		if (verify_maybe_hoist_call_to_slice(ctx, u->DynamicArrayType.elem, bt->DynamicArray.elem)) {
			verify_check_type_refinement_in_ctx(ctx, u, t, extra_binder);
		} else {
			verify_check_type_ast_deferred(ctx, u->DynamicArrayType.elem, bt->DynamicArray.elem, no_extra);
		}
	} else if (u->kind == Ast_PointerType && u->PointerType.type != nullptr && bt != nullptr && bt->kind == Type_Pointer) {
		verify_check_type_ast_deferred(ctx, u->PointerType.type, bt->Pointer.elem, no_extra);
	} else if (u->kind == Ast_MapType && bt != nullptr && bt->kind == Type_Map) {
		if (u->MapType.key != nullptr) verify_check_type_ast_deferred(ctx, u->MapType.key, bt->Map.key, no_extra);
		if (u->MapType.value != nullptr) verify_check_type_ast_deferred(ctx, u->MapType.value, bt->Map.value, no_extra);
	}
}

gb_internal bool verify_type_ast_has_deferred_checks(Ast *type_ast) {
	if (type_ast == nullptr) return false;
	Ast *u = unparen_expr(type_ast);
	if (u == nullptr) return false;
	if (verify_get_ast_dep_type_inst(u) != nullptr || verify_get_ast_clauses(u) != nullptr) {
		return true;
	}
	if (u->kind == Ast_ArrayType) return verify_type_ast_has_deferred_checks(u->ArrayType.elem);
	if (u->kind == Ast_DynamicArrayType) return verify_type_ast_has_deferred_checks(u->DynamicArrayType.elem);
	if (u->kind == Ast_PointerType) return verify_type_ast_has_deferred_checks(u->PointerType.type);
	if (u->kind == Ast_MapType) {
		return verify_type_ast_has_deferred_checks(u->MapType.key) ||
		       verify_type_ast_has_deferred_checks(u->MapType.value);
	}
	return false;
}

gb_internal void verify_check_field_list_types(CheckerContext *ctx, Ast *field_list, Type *tuple_type) {
	if (ctx == nullptr || field_list == nullptr || field_list->kind != Ast_FieldList) {
		return;
	}
	isize var_idx = 0;
	for (Ast *fld : field_list->FieldList.list) {
		if (fld == nullptr || fld->kind != Ast_Field) continue;
		isize count = fld->Field.names.count > 0 ? fld->Field.names.count : 1;
		for (isize k = 0; k < count; k++) {
			Entity *ve = (tuple_type != nullptr && tuple_type->kind == Type_Tuple && var_idx < tuple_type->Tuple.variables.count)
				? tuple_type->Tuple.variables[var_idx]
				: nullptr;
			var_idx++;
			if (fld->Field.type == nullptr || ve == nullptr) continue;
			verify_check_type_ast_deferred(ctx, fld->Field.type, ve->type, ve->token);
		}
	}
}

gb_internal void verify_check_struct_clauses(CheckerContext *c, Ast *struct_node, Type *t) {
	if (c == nullptr || struct_node == nullptr || t == nullptr || t == t_invalid) {
		return;
	}
	Scope *parent_scope = c->scope != nullptr && c->scope->parent != nullptr ? c->scope->parent : c->scope;

	if (struct_node->kind == Ast_StructType && t->kind == Type_Struct && !t->Struct.is_polymorphic) {
		Scope *fscope = verify_make_temp_scope(parent_scope);
		DeclInfo fdummy = {};
		verify_init_isolated_decl(&fdummy, fscope);
		CheckerContext fctx = *c;
		fctx.scope = fscope;
		fctx.decl = &fdummy;
		fctx.curr_proc_decl = nullptr;

		isize field_idx = 0;
		for (Ast *af : struct_node->StructType.fields) {
			if (af == nullptr || af->kind != Ast_Field) continue;
			isize n = af->Field.names.count > 0 ? af->Field.names.count : 1;
			for (isize k = 0; k < n; k++) {
				Entity *fe = field_idx < t->Struct.fields.count ? t->Struct.fields[field_idx] : nullptr;
				field_idx++;
				if (fe == nullptr) continue;
				if (af->Field.type != nullptr) {
					Token no_extra = {};
					verify_check_type_ast_deferred(&fctx, af->Field.type, fe->type, no_extra);
				}
				if (fe->kind == Entity_Variable && fe->token.kind == Token_Ident && fe->token.string.len > 0) {
					verify_insert_binder(fscope, fe->token, fe->type);
				}
			}
		}
		verify_destroy_isolated_decl(&fdummy);
	}

	VerifyClauseList *cl = verify_get_ast_clauses(struct_node);
	if (cl == nullptr) {
		return;
	}
	verify_set_type_clauses(t, cl);

	for (VerifyClause const &item : cl->items) {
		if (item.kind != VerifyClause_Refine && item.kind != VerifyClause_Inv) {
			continue;
		}
		Scope *sscope = verify_make_temp_scope(parent_scope);
		bool has_it_field = false;
		if (t->kind == Type_Struct) {
			for (Entity *field : t->Struct.fields) {
				if (field == nullptr || field->kind != Entity_Variable) {
					continue;
				}
				if (field->token.string == "it") {
					has_it_field = true;
				}
				verify_insert_binder(sscope, field->token, field->type);
			}
		}
		if (item.binder.kind == Token_Ident) {
			verify_insert_binder(sscope, item.binder, t);
		} else if (!has_it_field) {
			Token it_tok = {};
			it_tok.kind = Token_Ident;
			it_tok.string = str_lit("it");
			it_tok.pos = item.token.pos;
			verify_insert_binder(sscope, it_tok, t);
		}

		DeclInfo dummy = {};
		verify_init_isolated_decl(&dummy, sscope);
		CheckerContext sctx = *c;
		sctx.scope = sscope;
		sctx.decl = &dummy;
		sctx.curr_proc_decl = nullptr;
		verify_check_bool_clause_expr(&sctx, item.expr, "struct invariant", true);
		verify_destroy_isolated_decl(&dummy);
	}
}

gb_internal AstFile *verify_checker_file(CheckerContext *c) {
	if (c == nullptr) return nullptr;
	if (c->file != nullptr) return c->file;
	if (c->scope != nullptr) return c->scope->file;
	return nullptr;
}

gb_internal bool verify_extract_attr_elem(Ast *elem, String *name_out, Ast **value_out) {
	if (elem == nullptr) return false;
	*name_out = {};
	*value_out = nullptr;
	switch (elem->kind) {
	case Ast_Ident:
		*name_out = elem->Ident.token.string;
		return true;
	case Ast_Implicit:
		*name_out = elem->Implicit.string;
		return true;
	case Ast_FieldValue:
		if (elem->FieldValue.field != nullptr) {
			if (elem->FieldValue.field->kind == Ast_Ident) {
				*name_out = elem->FieldValue.field->Ident.token.string;
			} else if (elem->FieldValue.field->kind == Ast_Implicit) {
				*name_out = elem->FieldValue.field->Implicit.string;
			} else {
				return false;
			}
			*value_out = elem->FieldValue.value;
			return true;
		}
		return false;
	}
	return false;
}

gb_internal bool verify_check_proc_attribute(CheckerContext *c, Ast *elem, String name, Ast *value) {
	if (!verify_file_enabled(verify_checker_file(c))) {
		return false;
	}
	if (name == "pure" || name == "ghost" || name == "trusted" ||
	    name == "opaque" || name == "wrapping" || name == "no_overflow") {
		if (value != nullptr) {
			error(value, "Expected no value for '%.*s'", LIT(name));
		}
		return true;
	}
	if (name == "fuel") {
		if (value == nullptr) {
			error(elem, "'fuel' attribute requires a constant non-negative integer value, e.g. @(fuel=5)");
			return true;
		}
		ExactValue ev = check_decl_attribute_value(c, value);
		if (ev.kind != ExactValue_Integer) {
			error(value, "'fuel' attribute requires a constant non-negative integer");
		} else {
			i64 fv = exact_value_to_i64(ev);
			if (ev.value_integer.sign != 0 || ev.value_integer.used > 1 || fv < 0 || fv > 32) {
				error(value, "'fuel' attribute value must be between 0 and 32");
			}
		}
		return true;
	}
	return false;
}

gb_internal bool verify_check_var_attribute(CheckerContext *c, Ast *elem, String name, Ast *value) {
	if (!verify_file_enabled(verify_checker_file(c))) {
		return false;
	}
	if (name == "ghost") {
		if (value != nullptr) {
			error(value, "Expected no value for '%.*s'", LIT(name));
		}
		return true;
	}
	return false;
}

gb_internal bool verify_check_type_attribute(CheckerContext *c, Ast *elem, String name, Ast *value) {
	if (!verify_file_enabled(verify_checker_file(c))) {
		return false;
	}
	if (name == "ghost" || name == "wrapping" || name == "no_overflow" ||
	    name == "trusted" || name == "opaque") {
		if (value != nullptr) {
			error(value, "Expected no value for '%.*s'", LIT(name));
		}
		return true;
	}
	return false;
}

gb_internal bool verify_attrs_have_name(Array<Ast *> const &attributes, String target) {
	for (Ast *attr : attributes) {
		if (attr == nullptr || attr->kind != Ast_Attribute) continue;
		for (Ast *elem : attr->Attribute.elems) {
			String name = {};
			Ast *value = nullptr;
			if (verify_extract_attr_elem(elem, &name, &value) && name == target) {
				return true;
			}
		}
	}
	return false;
}

gb_internal void verify_apply_decl_attributes(AstFile *vf, Array<Ast *> const &attributes, VerifyClauseList **cl_inout, bool resolve_values) {
	if (!verify_file_enabled(vf) || attributes.count == 0) {
		return;
	}
	auto ensure_cl = [&]() -> VerifyClauseList * {
		if (*cl_inout == nullptr) {
			*cl_inout = permanent_alloc_item<VerifyClauseList>();
			array_init(&(*cl_inout)->items, permanent_allocator());
		}
		return *cl_inout;
	};
	Ast *conflict_elem = nullptr;
	for (Ast *attr : attributes) {
		if (attr == nullptr || attr->kind != Ast_Attribute) continue;
		for (Ast *elem : attr->Attribute.elems) {
			String name = {};
			Ast *value = nullptr;
			if (!verify_extract_attr_elem(elem, &name, &value)) continue;
			if (name == "pure") {
				ensure_cl()->is_pure = true;
			} else if (name == "ghost") {
				ensure_cl()->is_ghost = true;
			} else if (name == "trusted") {
				VerifyClauseList *cl = ensure_cl();
				cl->is_trusted = true;
				cl->trusted_token = ast_token(elem);
			} else if (name == "opaque") {
				ensure_cl()->is_opaque = true;
			} else if (name == "wrapping") {
				ensure_cl()->is_wrapping = true;
				conflict_elem = elem;
			} else if (name == "no_overflow") {
				ensure_cl()->is_no_overflow = true;
				conflict_elem = elem;
			} else if (name == "fuel") {
				VerifyClauseList *cl = ensure_cl();
				cl->has_fuel = true;
				if (resolve_values && value != nullptr && value->tav.mode == Addressing_Constant &&
				    value->tav.value().kind == ExactValue_Integer) {
					ExactValue ev = value->tav.value();
					i64 fv = exact_value_to_i64(ev);
					if (ev.value_integer.sign == 0 && ev.value_integer.used <= 1 && fv >= 0 && fv <= 32) {
						cl->fuel = (u32)fv;
					}
				}
			}
		}
	}
	if (resolve_values && *cl_inout != nullptr && (*cl_inout)->is_wrapping && (*cl_inout)->is_no_overflow && conflict_elem != nullptr) {
		error(conflict_elem, "Attributes '@(wrapping)' and '@(no_overflow)' cannot be used together");
	}
}

gb_internal void verify_check_type_decl_meta(CheckerContext *c, Entity *e, DeclInfo *decl, Type *base, Type *named) {
	VerifyClauseList *vcl = verify_get_type_clauses(base);
	AstFile *vf = (e != nullptr && e->file != nullptr) ? e->file : verify_checker_file(c);
	if (decl != nullptr && verify_file_enabled(vf)) {
		verify_apply_decl_attributes(vf, decl->attributes, &vcl, true);
	}
	if (vcl != nullptr) {
		verify_set_type_clauses(named, vcl);
		verify_set_entity_clauses(e, vcl);
		if (vcl->is_ghost) {
			verify_set_entity_ghost(e);
		}
	}
	if (VerifyDepType *vdt = verify_get_type_dep_type(base)) {
		verify_set_type_dep_type(named, vdt);
		verify_set_entity_dep_type(e, vdt);
	}
}

gb_internal void verify_check_local_var_meta(CheckerContext *c, Ast *node, Entity **entities, isize entity_count) {
	if (node == nullptr || node->kind != Ast_ValueDecl || !verify_file_enabled(verify_checker_file(c))) {
		return;
	}
	if (verify_attrs_have_name(node->ValueDecl.attributes, str_lit("ghost"))) {
		verify_set_ast_ghost(node);
		for (isize i = 0; i < entity_count; i++) {
			if (entities[i] != nullptr) {
				verify_set_entity_ghost(entities[i]);
			}
		}
	}
}

gb_internal void verify_check_global_var_meta(CheckerContext *c, Entity *e, DeclInfo *decl) {
	AstFile *vf = (e != nullptr && e->file != nullptr) ? e->file : verify_checker_file(c);
	if (e == nullptr || decl == nullptr || !verify_file_enabled(vf)) {
		return;
	}
	if (verify_attrs_have_name(decl->attributes, str_lit("ghost"))) {
		verify_set_entity_ghost(e);
	}
}

gb_internal void verify_check_proc_decl_meta(CheckerContext *c, Entity *e, DeclInfo *d) {
	if (e == nullptr || d == nullptr || d->proc_lit == nullptr) {
		return;
	}
	AstFile *vf = e->file != nullptr ? e->file : verify_checker_file(c);
	VerifyClauseList *cl = verify_get_ast_clauses(d->proc_lit);
	verify_apply_decl_attributes(vf, d->attributes, &cl, false);
	if (cl != nullptr) {
		verify_set_entity_clauses(e, cl);
		verify_set_ast_clauses(d->proc_lit, cl);
	}
	if (verify_is_ghost_ast(d->proc_lit) || (cl != nullptr && cl->is_ghost)) {
		verify_set_entity_ghost(e);
		verify_set_ast_ghost(d->proc_lit);
	}
}

gb_internal void verify_insert_tuple_binders(Scope *scope, Type *tuple_type) {
	if (tuple_type == nullptr || tuple_type->kind != Type_Tuple) {
		return;
	}
	for (Entity *v : tuple_type->Tuple.variables) {
		if (v == nullptr || v->kind != Entity_Variable) {
			continue;
		}
		if (v->token.kind == Token_Ident && v->token.string.len > 0 && v->token.string != "_") {
			verify_insert_binder(scope, v->token, v->type);
		}
	}
}

gb_internal void verify_check_proc_clauses(CheckerContext *c, Entity *e, DeclInfo *d) {
	if (c == nullptr || e == nullptr || d == nullptr || d->proc_lit == nullptr) {
		return;
	}
	Ast *proc_lit = d->proc_lit;
	AstFile *vf = e->file != nullptr ? e->file : verify_checker_file(c);
	VerifyClauseList *cl = verify_get_entity_clauses(e);
	if (cl == nullptr) {
		cl = verify_get_ast_clauses(proc_lit);
	}
	verify_apply_decl_attributes(vf, d->attributes, &cl, true);
	if (cl != nullptr) {
		verify_set_entity_clauses(e, cl);
		verify_set_ast_clauses(proc_lit, cl);
		if (cl->is_ghost) {
			verify_set_entity_ghost(e);
			verify_set_ast_ghost(proc_lit);
		}
	}

	Type *proc_type = e->type != nullptr ? base_type(e->type) : nullptr;
	if (proc_type == nullptr || proc_type->kind != Type_Proc) {
		return;
	}
	if (proc_type->Proc.is_polymorphic && !proc_type->Proc.is_poly_specialized) {
		return;
	}

	bool has_dep_types = false;
	if (proc_lit->kind == Ast_ProcLit && proc_lit->ProcLit.type != nullptr && proc_lit->ProcLit.type->kind == Ast_ProcType) {
		Ast *pt = proc_lit->ProcLit.type;
		auto scan_fl = [&](Ast *fl) {
			if (fl == nullptr || fl->kind != Ast_FieldList) return;
			for (Ast *fld : fl->FieldList.list) {
				if (fld != nullptr && fld->kind == Ast_Field && fld->Field.type != nullptr) {
					if (verify_type_ast_has_deferred_checks(fld->Field.type)) {
						has_dep_types = true;
					}
				}
			}
		};
		scan_fl(pt->ProcType.params);
		scan_fl(pt->ProcType.results);
	}
	if (cl == nullptr && !has_dep_types) {
		return;
	}

	Scope *pre_scope = verify_make_temp_scope(c->scope);
	verify_insert_tuple_binders(pre_scope, proc_type->Proc.params);

	Scope *post_scope = verify_make_temp_scope(c->scope);
	verify_insert_tuple_binders(post_scope, proc_type->Proc.params);
	verify_insert_tuple_binders(post_scope, proc_type->Proc.results);

	DeclInfo pre_dummy = {};
	verify_init_isolated_decl(&pre_dummy, pre_scope);
	DeclInfo post_dummy = {};
	verify_init_isolated_decl(&post_dummy, post_scope);
	CheckerContext pre_ctx = *c;
	pre_ctx.scope = pre_scope;
	pre_ctx.decl = &pre_dummy;
	pre_ctx.curr_proc_decl = nullptr;
	CheckerContext post_ctx = *c;
	post_ctx.scope = post_scope;
	post_ctx.decl = &post_dummy;
	post_ctx.curr_proc_decl = nullptr;

	if (has_dep_types) {
		Ast *pt = proc_lit->ProcLit.type;
		verify_check_field_list_types(&pre_ctx, pt->ProcType.params, proc_type->Proc.params);
		verify_check_field_list_types(&post_ctx, pt->ProcType.results, proc_type->Proc.results);
	}

	if (cl != nullptr) {
		for (VerifyClause const &item : cl->items) {
			switch (item.kind) {
			case VerifyClause_Pre:
				verify_check_bool_clause_expr(&pre_ctx, item.expr, "#pre clause", true);
				break;
			case VerifyClause_Post:
				verify_check_bool_clause_expr(&post_ctx, item.expr, "#post clause", true);
				break;
			case VerifyClause_Inv:
				verify_check_bool_clause_expr(&pre_ctx, item.expr, "#inv clause", true);
				break;
			case VerifyClause_Decreases:
				verify_check_int_clause_expr(&pre_ctx, item.expr, "#decreases clause");
				verify_check_purity_expr(item.expr);
				break;
			case VerifyClause_Mut:
			case VerifyClause_Grows: {
				if (item.expr != nullptr) {
					Operand o = {};
					check_expr_base(&pre_ctx, &o, item.expr, nullptr);
				}
				break;
			}
			case VerifyClause_Refine:
			case VerifyClause_Oom:
				break;
			}
		}
	}

	verify_destroy_isolated_decl(&pre_dummy);
	verify_destroy_isolated_decl(&post_dummy);
}

gb_internal void verify_clone_poly_proc_meta(CheckerContext *c, Entity *base_entity, Entity *spec_entity, Ast *proc_lit) {
	if (c == nullptr || base_entity == nullptr || spec_entity == nullptr || proc_lit == nullptr) {
		return;
	}
	if (!verify_file_enabled(base_entity->file)) {
		return;
	}
	VerifyClauseList *bcl = verify_get_entity_clauses(base_entity);
	VerifyClauseList *scl = verify_get_ast_clauses(proc_lit);
	if (bcl != nullptr) {
		if (scl == nullptr) {
			scl = permanent_alloc_item<VerifyClauseList>();
			array_init(&scl->items, permanent_allocator());
		}
		scl->is_wrapping    |= bcl->is_wrapping;
		scl->is_no_overflow |= bcl->is_no_overflow;
		scl->is_trusted     |= bcl->is_trusted;
		scl->is_pure        |= bcl->is_pure;
		scl->is_ghost       |= bcl->is_ghost;
		scl->is_opaque      |= bcl->is_opaque;
		if (bcl->is_trusted && scl->trusted_token.kind == Token_Invalid) {
			scl->trusted_token = bcl->trusted_token;
		}
		if (bcl->has_fuel && !scl->has_fuel) {
			scl->has_fuel = true;
			scl->fuel = bcl->fuel;
		}
		verify_set_entity_clauses(spec_entity, scl);
		verify_set_ast_clauses(proc_lit, scl);
	}
	if (verify_is_ghost_entity(base_entity) || (scl != nullptr && scl->is_ghost)) {
		verify_set_entity_ghost(spec_entity);
		verify_set_ast_ghost(proc_lit);
	}
	CheckerContext sctx = *c;
	sctx.file = base_entity->file;
	if (spec_entity->decl_info != nullptr && spec_entity->decl_info->proc != nullptr &&
	    spec_entity->decl_info->proc->gen_proc_type != nullptr &&
	    spec_entity->decl_info->proc->gen_proc_type->kind == Type_Proc &&
	    spec_entity->decl_info->proc->gen_proc_type->Proc.scope != nullptr) {
		sctx.scope = spec_entity->decl_info->proc->gen_proc_type->Proc.scope;
	}
	if (spec_entity->decl_info != nullptr) {
		verify_check_proc_clauses(&sctx, spec_entity, spec_entity->decl_info);
	}
}

gb_internal void verify_check_for_clauses(CheckerContext *c, Ast *for_node) {
	if (c == nullptr || for_node == nullptr) {
		return;
	}
	VerifyClauseList *cl = verify_get_ast_clauses(for_node);
	if (cl == nullptr) {
		return;
	}
	DeclInfo dummy = {};
	verify_init_isolated_decl(&dummy, c->scope);
	CheckerContext lctx = *c;
	lctx.decl = &dummy;
	for (VerifyClause const &item : cl->items) {
		switch (item.kind) {
		case VerifyClause_Inv:
			verify_check_bool_clause_expr(&lctx, item.expr, "loop #inv clause", true);
			break;
		case VerifyClause_Decreases:
			verify_check_int_clause_expr(&lctx, item.expr, "loop #decreases clause");
			verify_check_purity_expr(item.expr);
			break;
		default:
			error(item.token, "Clause '#%.*s' is not valid on a loop", LIT(item.token.string));
			break;
		}
	}
	verify_destroy_isolated_decl(&dummy);
}

gb_internal bool verify_check_verify_expr(CheckerContext *c, Ast *node, Operand *o, Type *type_hint) {
	VerifyExprNode *vn = verify_get_ast_expr(node);
	if (vn == nullptr) {
		return false;
	}
	switch (vn->kind) {
	case VerifyExpr_None:
		return false;

	case VerifyExpr_Implies: {
		Operand lhs = {};
		Operand rhs = {};
		check_expr_base(c, &lhs, vn->arg0, nullptr);
		check_expr_base(c, &rhs, vn->arg1, nullptr);
		if (lhs.mode != Addressing_Invalid && lhs.type != nullptr && !is_type_boolean(lhs.type)) {
			error(vn->arg0, "Left operand of '=>' must be boolean");
		}
		if (rhs.mode != Addressing_Invalid && rhs.type != nullptr && !is_type_boolean(rhs.type)) {
			error(vn->arg1, "Right operand of '=>' must be boolean");
		}
		o->mode = Addressing_Value;
		o->type = t_bool;
		o->expr = node;
		return true;
	}

	case VerifyExpr_Old: {
		Operand inner = {};
		check_expr_base(c, &inner, vn->arg0, type_hint);
		if (inner.mode == Addressing_Invalid || inner.type == nullptr) {
			o->mode = Addressing_Invalid;
			o->type = t_invalid;
		} else {
			o->mode = Addressing_Value;
			o->type = inner.type;
		}
		o->expr = node;
		return true;
	}

	case VerifyExpr_Int: {
		Operand inner = {};
		check_expr_base(c, &inner, vn->arg0, nullptr);
		if (inner.mode != Addressing_Invalid && inner.type != nullptr &&
		    !is_type_integer(inner.type)) {
			gbString ts = type_to_string(inner.type);
			error(vn->arg0, "'#int' expects an integer expression, got '%s'", ts);
			gb_string_free(ts);
		}
		mutex_lock(&global_verify_state.mutex);
		verify_state_ensure_init_locked();
		map_set(&global_verify_state.ast_math_int, node, true);
		mutex_unlock(&global_verify_state.mutex);
		o->mode = Addressing_Value;
		o->type = build_context.bedrock ? t_int : t_i128;
		o->expr = node;
		return true;
	}

	case VerifyExpr_Forall:
	case VerifyExpr_Exists: {
		Scope *qscope = verify_make_temp_scope(c->scope);
		Type *binder_type = t_int;
		if (vn->is_range_quant) {
			Operand lo = {};
			Operand hi = {};
			check_expr_base(c, &lo, vn->range_lo, nullptr);
			check_expr_base(c, &hi, vn->range_hi, nullptr);
			if (lo.mode != Addressing_Invalid && lo.type != nullptr && !is_type_integer(lo.type)) {
				error(vn->range_lo, "Quantifier range lower bound must be an integer");
			}
			if (hi.mode != Addressing_Invalid && hi.type != nullptr && !is_type_integer(hi.type)) {
				error(vn->range_hi, "Quantifier range upper bound must be an integer");
			}
			if (lo.type != nullptr && is_type_typed(lo.type) && is_type_integer(lo.type)) {
				binder_type = lo.type;
			} else if (hi.type != nullptr && is_type_typed(hi.type) && is_type_integer(hi.type)) {
				binder_type = hi.type;
			}
		} else {
			binder_type = check_type(c, vn->type_expr);
			if (binder_type == nullptr) {
				binder_type = t_invalid;
			}
		}
		verify_insert_binder(qscope, vn->binder, binder_type);

		CheckerContext qctx = *c;
		qctx.scope = qscope;
		for (Array<Ast *> const &grp : vn->triggers) {
			for (Ast *te : grp) {
				if (te == nullptr) continue;
				Operand to = {};
				check_expr_base(&qctx, &to, te, nullptr);
				verify_check_purity_expr(te);
			}
		}
		Operand body = {};
		check_expr_base(&qctx, &body, vn->arg0, nullptr);
		if (body.mode != Addressing_Invalid && body.type != nullptr && !is_type_boolean(body.type)) {
			error(vn->arg0, "Quantifier body must be boolean");
		}
		o->mode = Addressing_Value;
		o->type = t_bool;
		o->expr = node;
		return true;
	}

	case VerifyExpr_Reveal: {
		if (vn->arg0 != nullptr) {
			DeclInfo dummy = {};
			verify_init_isolated_decl(&dummy, c->scope);
			CheckerContext rctx = *c;
			rctx.decl = &dummy;
			Operand ro = {};
			check_expr_base(&rctx, &ro, vn->arg0, nullptr);
			verify_destroy_isolated_decl(&dummy);
			Entity *re = entity_of_node(unparen_expr(vn->arg0));
			if (re == nullptr || re->kind != Entity_Procedure) {
				error(vn->arg0, "#reveal expects a '@(pure)' procedure name");
			} else {
				VerifyClauseList *rcl = verify_get_entity_clauses(re);
				if (rcl == nullptr || !rcl->is_pure) {
					error(vn->arg0, "#reveal target '%.*s' must be a '@(pure)' procedure", LIT(re->token.string));
				}
			}
		}
		o->mode = Addressing_NoValue;
		o->type = t_invalid;
		o->expr = node;
		return true;
	}

	case VerifyExpr_Assert:
	case VerifyExpr_Assume: {
		DeclInfo dummy = {};
		verify_init_isolated_decl(&dummy, c->scope);
		CheckerContext actx = *c;
		actx.decl = &dummy;
		verify_check_bool_clause_expr(&actx, vn->arg0, vn->kind == VerifyExpr_Assert ? "#assert" : "#assume", true);
		verify_destroy_isolated_decl(&dummy);
		o->mode = Addressing_NoValue;
		o->type = t_invalid;
		o->expr = node;
		return true;
	}

	case VerifyExpr_Any: {
		Type *t = check_type(c, vn->type_expr);
		if (vn->max_len_expr != nullptr) {
			verify_check_int_clause_expr(c, vn->max_len_expr, "#any max_len");
		}
		if (t == nullptr || t == t_invalid) {
			o->mode = Addressing_Invalid;
			o->type = t_invalid;
		} else {
			o->mode = Addressing_Value;
			o->type = t;
		}
		o->expr = node;
		return true;
	}
	}
	return false;
}

gb_internal bool verify_is_math_int_ast(Ast *node) {
	if (node == nullptr) {
		return false;
	}
	node = unparen_expr(node);
	if (node == nullptr) {
		return false;
	}
	if (node->kind == Ast_UnaryExpr && (node->UnaryExpr.op.kind == Token_Add || node->UnaryExpr.op.kind == Token_Sub)) {
		return verify_is_math_int_ast(node->UnaryExpr.expr);
	}
	mutex_lock(&global_verify_state.mutex);
	bool found = false;
	if (global_verify_state.initialized) {
		bool *v = map_get(&global_verify_state.ast_math_int, node);
		found = (v != nullptr && *v);
	}
	mutex_unlock(&global_verify_state.mutex);
	return found;
}

gb_internal void verify_promote_math_int_binary(CheckerContext *c, Ast *node, TokenKind op, Operand *x, Operand *y) {
	gb_unused(c);
	if (x == nullptr || y == nullptr || x->type == nullptr || y->type == nullptr) {
		return;
	}
	bool x_mi = verify_is_math_int_ast(x->expr);
	bool y_mi = verify_is_math_int_ast(y->expr);
	if (!x_mi && !y_mi) {
		return;
	}
	if (!is_type_integer(x->type) || !is_type_integer(y->type)) {
		return;
	}
	Type *mi_type = build_context.bedrock ? t_int : t_i128;
	if (!are_types_identical(x->type, mi_type)) {
		x->type = mi_type;
		if (x->mode == Addressing_Constant) {
			x->mode = Addressing_Value;
		}
	}
	if (!are_types_identical(y->type, mi_type)) {
		y->type = mi_type;
		if (y->mode == Addressing_Constant) {
			y->mode = Addressing_Value;
		}
	}
	if (!token_is_comparison(op) && node != nullptr) {
		mutex_lock(&global_verify_state.mutex);
		verify_state_ensure_init_locked();
		map_set(&global_verify_state.ast_math_int, node, true);
		mutex_unlock(&global_verify_state.mutex);
	}
}

gb_internal bool verify_should_skip_vet_unused(Entity *e) {
	return verify_is_erased_entity(e);
}

gb_internal bool verify_should_skip_codegen_entity(Entity *e) {
	return verify_is_erased_entity(e);
}

gb_internal bool verify_should_skip_codegen_ast(Ast *node) {
	if (node == nullptr) {
		return false;
	}
	if (verify_is_ghost_ast(node)) {
		return true;
	}
	VerifyExprNode *vn = verify_get_ast_expr(node);
	if (vn != nullptr && (vn->kind == VerifyExpr_Assert || vn->kind == VerifyExpr_Assume || vn->kind == VerifyExpr_Reveal)) {
		return true;
	}
	if (node->kind == Ast_ExprStmt && node->ExprStmt.expr != nullptr) {
		VerifyExprNode *evn = verify_get_ast_expr(node->ExprStmt.expr);
		if (evn != nullptr && (evn->kind == VerifyExpr_Assert || evn->kind == VerifyExpr_Assume || evn->kind == VerifyExpr_Reveal)) {
			return true;
		}
	}
	return false;
}

gb_internal bool verify_should_skip_codegen_field(Entity *field) {
	return verify_is_ghost_entity(field);
}

gb_internal bool verify_is_assert_like_callee(Entity *e) {
	if (e == nullptr || e->kind != Entity_Procedure) {
		return false;
	}
	String name = e->token.string;
	if (name != "assert" && name != "assertf" && name != "ensure" && name != "panic" && name != "panicf") {
		return false;
	}
	if (e->pkg == nullptr) {
		return true;
	}
	String pkg = e->pkg->name;
	return pkg == "log" || pkg == "runtime" || pkg == "builtin" || pkg == "base";
}

gb_internal bool verify_lhs_writes_nonlocal_or_ptr(Ast *lhs, Scope *proc_scope) {
	Ast *cur = unparen_expr(lhs);
	while (cur != nullptr) {
		if (cur->kind == Ast_DerefExpr) {
			return true;
		}
		if (cur->kind == Ast_SelectorExpr) {
			Type *bt = type_of_expr(cur->SelectorExpr.expr);
			if (bt != nullptr && base_type(bt)->kind == Type_Pointer) {
				return true;
			}
			cur = unparen_expr(cur->SelectorExpr.expr);
			continue;
		}
		if (cur->kind == Ast_IndexExpr) {
			Type *bt = type_of_expr(cur->IndexExpr.expr);
			if (bt != nullptr) {
				Type *ubt = base_type(bt);
				if (ubt->kind == Type_Pointer || ubt->kind == Type_Slice || ubt->kind == Type_DynamicArray || ubt->kind == Type_MultiPointer) {
					return true;
				}
			}
			cur = unparen_expr(cur->IndexExpr.expr);
			continue;
		}
		if (cur->kind == Ast_Ident) {
			Entity *e = entity_of_node(cur);
			if (e != nullptr && e->kind == Entity_Variable && e->scope != nullptr) {
				if ((e->scope->flags & (ScopeFlag_Pkg | ScopeFlag_File | ScopeFlag_Global)) != 0) {
					return true;
				}
				if (proc_scope != nullptr) {
					bool inside_proc = false;
					for (Scope *s = e->scope; s != nullptr; s = s->parent) {
						if (s == proc_scope) {
							inside_proc = true;
							break;
						}
					}
					if (!inside_proc) {
						return true;
					}
				}
			}
			return false;
		}
		return false;
	}
	return false;
}

gb_internal bool verify_is_unsafe_ptr_type(Type *t) {
	if (t == nullptr) {
		return false;
	}
	Type *bt = base_type(t);
	if (bt == nullptr) {
		return false;
	}
	if (bt->kind == Type_Pointer || bt->kind == Type_MultiPointer) {
		return true;
	}
	if (bt->kind == Type_Basic && bt->Basic.kind == Basic_rawptr) {
		return true;
	}
	return false;
}

gb_internal void verify_walk_proc_body(Ast *node, bool check_ghost, bool check_pure, bool check_strict, Scope *proc_scope) {
	if (node == nullptr) {
		return;
	}
	if (verify_is_ghost_ast(node)) {
		return;
	}
	VerifyExprNode *vn = verify_get_ast_expr(node);
	if (vn != nullptr) {
		if (vn->kind == VerifyExpr_Assert || vn->kind == VerifyExpr_Assume || vn->kind == VerifyExpr_Reveal) {
			return;
		}
		return;
	}

	switch (node->kind) {
	case Ast_Ident: {
		if (check_ghost) {
			Entity *e = entity_of_node(node);
			if (e != nullptr && verify_is_ghost_entity(e)) {
				if (e->kind == Entity_Procedure) {
					error(node, "Ghost procedure '%.*s' cannot be referenced in non-ghost runtime code", LIT(e->token.string));
				} else {
					error(node, "Ghost variable '%.*s' cannot be used in non-ghost runtime code", LIT(e->token.string));
				}
			}
		}
		break;
	}
	case Ast_ParenExpr:
		verify_walk_proc_body(node->ParenExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_UnaryExpr:
		verify_walk_proc_body(node->UnaryExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_BinaryExpr:
		verify_walk_proc_body(node->BinaryExpr.left, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->BinaryExpr.right, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_SelectorExpr:
		verify_walk_proc_body(node->SelectorExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_IndexExpr:
		verify_walk_proc_body(node->IndexExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->IndexExpr.index, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_SliceExpr:
		verify_walk_proc_body(node->SliceExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->SliceExpr.low, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->SliceExpr.high, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_DerefExpr:
		verify_walk_proc_body(node->DerefExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_TypeCast:
		if (check_strict) {
			if (node->TypeCast.token.kind == Token_transmute) {
				error(node, "'transmute' is forbidden in '#+verify strict' files");
			} else if (verify_is_unsafe_ptr_type(type_of_expr(node)) || verify_is_unsafe_ptr_type(type_of_expr(node->TypeCast.expr))) {
				error(node, "Pointer or rawptr cast is forbidden in '#+verify strict' files");
			}
		}
		verify_walk_proc_body(node->TypeCast.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_AutoCast:
		if (check_strict && (verify_is_unsafe_ptr_type(type_of_expr(node)) || verify_is_unsafe_ptr_type(type_of_expr(node->AutoCast.expr)))) {
			error(node, "Pointer or rawptr cast is forbidden in '#+verify strict' files");
		}
		verify_walk_proc_body(node->AutoCast.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_TypeAssertion:
		verify_walk_proc_body(node->TypeAssertion.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_TernaryIfExpr:
		verify_walk_proc_body(node->TernaryIfExpr.cond, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->TernaryIfExpr.x, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->TernaryIfExpr.y, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_TernaryWhenExpr:
		verify_walk_proc_body(node->TernaryWhenExpr.x, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->TernaryWhenExpr.y, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_OrElseExpr:
		verify_walk_proc_body(node->OrElseExpr.x, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->OrElseExpr.y, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_OrReturnExpr:
		verify_walk_proc_body(node->OrReturnExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_OrBranchExpr:
		verify_walk_proc_body(node->OrBranchExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_TagExpr:
		verify_walk_proc_body(node->TagExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_Ellipsis:
		verify_walk_proc_body(node->Ellipsis.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_MatrixIndexExpr:
		verify_walk_proc_body(node->MatrixIndexExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->MatrixIndexExpr.row_index, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->MatrixIndexExpr.column_index, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_SelectorCallExpr:
		verify_walk_proc_body(node->SelectorCallExpr.expr, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->SelectorCallExpr.call, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_ProcLit: {
		VerifyClauseList *pcl = verify_get_ast_clauses(node);
		if (check_strict && pcl != nullptr && pcl->is_trusted) {
			if (pcl->trusted_token.kind != Token_Invalid) {
				error(pcl->trusted_token, "Attribute '@(trusted)' is forbidden in '#+verify strict' files");
			} else {
				error(node, "Attribute '@(trusted)' is forbidden in '#+verify strict' files");
			}
		}
		bool inner_pure = (pcl != nullptr && pcl->is_pure && !pcl->is_trusted);
		Scope *inner_scope = nullptr;
		if (node->ProcLit.type != nullptr && node->ProcLit.type->kind == Ast_ProcType) {
			inner_scope = node->ProcLit.type->ProcType.scope;
		}
		if (node->ProcLit.body != nullptr) {
			verify_walk_proc_body(node->ProcLit.body, check_ghost, inner_pure, check_strict, inner_scope);
		}
		break;
	}
	case Ast_CompoundLit:
		for (Ast *elem : node->CompoundLit.elems) {
			if (elem != nullptr && elem->kind == Ast_FieldValue) {
				verify_walk_proc_body(elem->FieldValue.value, check_ghost, check_pure, check_strict, proc_scope);
			} else {
				verify_walk_proc_body(elem, check_ghost, check_pure, check_strict, proc_scope);
			}
		}
		break;
	case Ast_CallExpr: {
		Ast *proc = unparen_expr(node->CallExpr.proc);
		if (check_strict && proc != nullptr && proc->tav.mode == Addressing_Type) {
			bool unsafe_ptr = verify_is_unsafe_ptr_type(type_of_expr(node)) || verify_is_unsafe_ptr_type(proc->tav.type);
			if (!unsafe_ptr && node->CallExpr.args.count >= 1) {
				unsafe_ptr = verify_is_unsafe_ptr_type(type_of_expr(node->CallExpr.args[0]));
			}
			if (unsafe_ptr) {
				error(node, "Pointer or rawptr cast is forbidden in '#+verify strict' files");
			}
		}
		if (proc != nullptr && proc->tav.mode != Addressing_Type && proc->tav.mode != Addressing_Invalid) {
			if (proc->kind != Ast_Ident) {
				verify_walk_proc_body(proc, check_ghost, check_pure, check_strict, proc_scope);
			}
			if (proc->tav.mode == Addressing_Builtin) {
				if (check_pure) {
					Entity *be = entity_of_node(proc);
					if (be != nullptr && be->kind == Entity_Builtin && !verify_is_pure_builtin(cast(BuiltinProcId)be->Builtin.id)) {
						error(node, "Impure builtin '%.*s' cannot be called inside a '@(pure)' procedure", LIT(be->token.string));
					}
				}
			} else {
				Entity *callee = entity_of_node(proc);
				if (check_ghost && callee != nullptr && verify_is_ghost_entity(callee)) {
					error(node, "Ghost procedure '%.*s' cannot be called in non-ghost runtime code", LIT(callee->token.string));
				}
				if (check_pure && callee == nullptr) {
					error(node, "Indirect procedure call cannot be used inside a '@(pure)' procedure");
				}
				if (check_pure && callee != nullptr && !verify_is_pure_callee(callee) && !verify_is_assert_like_callee(callee)) {
					error(node, "Impure procedure '%.*s' cannot be called inside a '@(pure)' procedure", LIT(callee->token.string));
				}
			}
		}
		for (Ast *arg : node->CallExpr.args) {
			if (arg != nullptr && arg->kind == Ast_FieldValue) {
				verify_walk_proc_body(arg->FieldValue.value, check_ghost, check_pure, check_strict, proc_scope);
			} else {
				verify_walk_proc_body(arg, check_ghost, check_pure, check_strict, proc_scope);
			}
		}
		break;
	}
	case Ast_BlockStmt:
		for (Ast *st : node->BlockStmt.stmts) {
			verify_walk_proc_body(st, check_ghost, check_pure, check_strict, proc_scope);
		}
		break;
	case Ast_ExprStmt:
		verify_walk_proc_body(node->ExprStmt.expr, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_ValueDecl:
		for (Ast *val : node->ValueDecl.values) {
			if (val != nullptr && (node->ValueDecl.is_mutable || val->kind != Ast_ProcLit)) {
				verify_walk_proc_body(val, check_ghost, check_pure, check_strict, proc_scope);
			}
		}
		break;
	case Ast_AssignStmt:
		for (Ast *lhs : node->AssignStmt.lhs) {
			if (is_blank_ident(lhs)) continue;
			if (check_pure && verify_lhs_writes_nonlocal_or_ptr(lhs, proc_scope)) {
				error(lhs, "Cannot mutate non-local or pointer memory inside a '@(pure)' procedure");
			}
			verify_walk_proc_body(lhs, check_ghost, check_pure, check_strict, proc_scope);
		}
		for (Ast *rhs : node->AssignStmt.rhs) {
			verify_walk_proc_body(rhs, check_ghost, check_pure, check_strict, proc_scope);
		}
		break;
	case Ast_IfStmt:
		verify_walk_proc_body(node->IfStmt.init, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->IfStmt.cond, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->IfStmt.body, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->IfStmt.else_stmt, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_WhenStmt:
		if (node->WhenStmt.is_cond_determined) {
			verify_walk_proc_body(node->WhenStmt.determined_cond ? node->WhenStmt.body : node->WhenStmt.else_stmt, check_ghost, check_pure, check_strict, proc_scope);
		} else {
			verify_walk_proc_body(node->WhenStmt.body, check_ghost, check_pure, check_strict, proc_scope);
			verify_walk_proc_body(node->WhenStmt.else_stmt, check_ghost, check_pure, check_strict, proc_scope);
		}
		break;
	case Ast_ForStmt:
		verify_walk_proc_body(node->ForStmt.init, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->ForStmt.cond, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->ForStmt.post, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->ForStmt.body, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_RangeStmt:
		verify_walk_proc_body(node->RangeStmt.init, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->RangeStmt.expr, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->RangeStmt.body, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_UnrollRangeStmt:
		verify_walk_proc_body(node->UnrollRangeStmt.init, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->UnrollRangeStmt.expr, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->UnrollRangeStmt.body, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_UsingStmt:
		for (Ast *item : node->UsingStmt.list) {
			verify_walk_proc_body(item, check_ghost, check_pure, check_strict, proc_scope);
		}
		break;
	case Ast_SwitchStmt:
		verify_walk_proc_body(node->SwitchStmt.init, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->SwitchStmt.tag, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->SwitchStmt.body, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_TypeSwitchStmt:
		verify_walk_proc_body(node->TypeSwitchStmt.tag, check_ghost, check_pure, check_strict, proc_scope);
		verify_walk_proc_body(node->TypeSwitchStmt.body, check_ghost, check_pure, check_strict, proc_scope);
		break;
	case Ast_CaseClause:
		for (Ast *item : node->CaseClause.list) {
			verify_walk_proc_body(item, check_ghost, check_pure, check_strict, proc_scope);
		}
		for (Ast *st : node->CaseClause.stmts) {
			verify_walk_proc_body(st, check_ghost, check_pure, check_strict, proc_scope);
		}
		break;
	case Ast_ReturnStmt:
		for (Ast *r : node->ReturnStmt.results) {
			verify_walk_proc_body(r, check_ghost, check_pure, check_strict, proc_scope);
		}
		break;
	case Ast_DeferStmt:
		verify_walk_proc_body(node->DeferStmt.stmt, check_ghost, check_pure, check_strict, proc_scope);
		break;
	}
}

gb_internal void verify_check_post_pass(Checker *c) {
	if (c == nullptr) {
		return;
	}
	bool any_verify = false;
	for (auto const &entry : c->info.files) {
		if (verify_file_enabled(entry.value)) {
			any_verify = true;
			break;
		}
	}
	if (!any_verify) {
		return;
	}

	for (Entity *e : c->info.entities) {
		if (e == nullptr) continue;
		if (e->file == nullptr || !verify_file_enabled(e->file)) continue;
		bool is_strict = verify_file_strict(e->file);
		if (e->kind == Entity_Variable || e->kind == Entity_Constant) {
			if (is_strict && !verify_is_ghost_entity(e) &&
			    e->scope != nullptr && (e->scope->flags & (ScopeFlag_Pkg | ScopeFlag_File | ScopeFlag_Global)) != 0 &&
			    e->decl_info != nullptr && e->decl_info->init_expr != nullptr) {
				verify_walk_proc_body(e->decl_info->init_expr, true, false, true, nullptr);
			}
			continue;
		}
		if (e->kind != Entity_Procedure) continue;
		auto check_proc_entity = [&](Entity *pe) {
			if (pe == nullptr || pe->kind != Entity_Procedure) return;
			Ast *pl = (pe->decl_info != nullptr) ? pe->decl_info->proc_lit : nullptr;
			VerifyClauseList *cl = verify_get_entity_clauses(pe);
			if (cl == nullptr && pl != nullptr) {
				cl = verify_get_ast_clauses(pl);
			}
			if (is_strict && cl != nullptr && cl->is_trusted) {
				if (cl->trusted_token.kind != Token_Invalid) {
					error(cl->trusted_token, "Attribute '@(trusted)' is forbidden in '#+verify strict' files");
				} else {
					error(pe->token, "Attribute '@(trusted)' is forbidden in '#+verify strict' files");
				}
			}
			if (pl == nullptr || pl->kind != Ast_ProcLit || pl->ProcLit.body == nullptr) return;

			bool is_erased = verify_is_erased_entity(pe);
			bool is_pure = (cl != nullptr && cl->is_pure && !cl->is_trusted);
			if (is_pure && cl != nullptr) {
				for (VerifyClause const &item : cl->items) {
					if (item.kind == VerifyClause_Mut || item.kind == VerifyClause_Grows) {
						error(item.token, "Clause '#%.*s' is not allowed on a '@(pure)' procedure", LIT(item.token.string));
					}
				}
			}

			bool check_ghost = !is_erased;
			if (!check_ghost && !is_pure && !is_strict) return;

			Scope *proc_scope = nullptr;
			if (pl->ProcLit.type != nullptr && pl->ProcLit.type->kind == Ast_ProcType) {
				proc_scope = pl->ProcLit.type->ProcType.scope;
			}
			verify_walk_proc_body(pl->ProcLit.body, check_ghost, is_pure, is_strict, proc_scope);
		};

		Type *pt = e->type != nullptr ? base_type(e->type) : nullptr;
		if (pt != nullptr && pt->kind == Type_Proc && pt->Proc.is_polymorphic && !pt->Proc.is_poly_specialized) {
			if (e->Procedure.gen_procs != nullptr) {
				for (Entity *spec_e : e->Procedure.gen_procs->procs) {
					check_proc_entity(spec_e);
				}
			}
			continue;
		}
		check_proc_entity(e);
	}
}
