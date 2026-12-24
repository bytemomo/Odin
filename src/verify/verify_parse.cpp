gb_internal void verify_state_ensure_init_locked(void) {
	if (global_verify_state.initialized) {
		return;
	}
	map_init(&global_verify_state.ast_clauses, 64);
	map_init(&global_verify_state.ast_proc_kinds, 64);
	map_init(&global_verify_state.ast_verify_exprs, 64);
	map_init(&global_verify_state.ast_ghost, 64);
	map_init(&global_verify_state.entity_proc_kinds, 64);
	map_init(&global_verify_state.entity_clauses, 64);
	map_init(&global_verify_state.entity_ghost, 64);
	map_init(&global_verify_state.type_clauses, 64);
	map_init(&global_verify_state.ast_dep_types, 64);
	map_init(&global_verify_state.entity_dep_types, 64);
	map_init(&global_verify_state.type_dep_types, 64);
	map_init(&global_verify_state.ast_dep_type_insts, 64);
	map_init(&global_verify_state.ast_refinement_checked, 64);
	map_init(&global_verify_state.ast_math_int, 64);
	global_verify_state.initialized = true;
}

gb_internal void verify_state_init(void) {
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal bool verify_file_enabled(AstFile *f) {
	return f != nullptr && (f->flags & AstFile_Verify) != 0;
}

gb_internal bool verify_file_strict(AstFile *f) {
	return f != nullptr && (f->flags & AstFile_VerifyStrict) != 0;
}

gb_internal bool verify_is_spec_proc(Entity *e) {
	return e != nullptr && (e->flags.load(std::memory_order_relaxed) & EntityFlag_VerifySpec) != 0;
}

gb_internal bool verify_is_proof_proc(Entity *e) {
	return e != nullptr && (e->flags.load(std::memory_order_relaxed) & EntityFlag_VerifyProof) != 0;
}

gb_internal bool verify_is_model_proc(Entity *e) {
	return e != nullptr && (e->flags.load(std::memory_order_relaxed) & EntityFlag_VerifyModel) != 0;
}

gb_internal bool verify_is_ghost_entity(Entity *e) {
	return e != nullptr && (e->flags.load(std::memory_order_relaxed) & EntityFlag_VerifyGhost) != 0;
}

gb_internal bool verify_is_erased_entity(Entity *e) {
	if (e == nullptr) {
		return false;
	}
	u64 const mask = EntityFlag_VerifySpec | EntityFlag_VerifyProof | EntityFlag_VerifyModel | EntityFlag_VerifyGhost;
	return (e->flags.load(std::memory_order_relaxed) & mask) != 0;
}

gb_internal bool verify_is_ghost_ast(Ast *node) {
	if (node == nullptr) {
		return false;
	}
	mutex_lock(&global_verify_state.mutex);
	bool res = false;
	if (global_verify_state.initialized) {
		bool *found = map_get(&global_verify_state.ast_ghost, node);
		if (found != nullptr) {
			res = *found;
		}
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyProcKind verify_get_ast_proc_kind(Ast *node) {
	if (node == nullptr) {
		return VerifyProc_None;
	}
	mutex_lock(&global_verify_state.mutex);
	VerifyProcKind res = VerifyProc_None;
	if (global_verify_state.initialized) {
		VerifyProcKind *found = map_get(&global_verify_state.ast_proc_kinds, node);
		if (found != nullptr) {
			res = *found;
		}
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyProcKind verify_get_entity_proc_kind(Entity *e) {
	if (e == nullptr) {
		return VerifyProc_None;
	}
	mutex_lock(&global_verify_state.mutex);
	VerifyProcKind res = VerifyProc_None;
	if (global_verify_state.initialized) {
		VerifyProcKind *found = map_get(&global_verify_state.entity_proc_kinds, e);
		if (found != nullptr) {
			res = *found;
		}
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyClauseList *verify_get_ast_clauses(Ast *node) {
	if (node == nullptr) {
		return nullptr;
	}
	mutex_lock(&global_verify_state.mutex);
	VerifyClauseList *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyClauseList **found = map_get(&global_verify_state.ast_clauses, node);
		if (found != nullptr) {
			res = *found;
		}
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyClauseList *verify_get_entity_clauses(Entity *e) {
	if (e == nullptr) {
		return nullptr;
	}
	mutex_lock(&global_verify_state.mutex);
	VerifyClauseList *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyClauseList **found = map_get(&global_verify_state.entity_clauses, e);
		if (found != nullptr) {
			res = *found;
		}
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyClauseList *verify_get_type_clauses(Type *t) {
	if (t == nullptr) {
		return nullptr;
	}
	mutex_lock(&global_verify_state.mutex);
	VerifyClauseList *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyClauseList **found = map_get(&global_verify_state.type_clauses, t);
		if (found != nullptr) {
			res = *found;
		}
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyExprNode *verify_get_ast_expr(Ast *node) {
	if (node == nullptr) {
		return nullptr;
	}
	mutex_lock(&global_verify_state.mutex);
	VerifyExprNode *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyExprNode **found = map_get(&global_verify_state.ast_verify_exprs, node);
		if (found != nullptr) {
			res = *found;
		}
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal void verify_set_ast_clauses(Ast *node, VerifyClauseList *clauses) {
	if (node == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	if (clauses == nullptr) {
		map_remove(&global_verify_state.ast_clauses, node);
	} else {
		map_set(&global_verify_state.ast_clauses, node, clauses);
	}
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_ast_proc_kind(Ast *node, VerifyProcKind kind) {
	if (node == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.ast_proc_kinds, node, kind);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_ast_expr(Ast *node, VerifyExprNode *expr) {
	if (node == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.ast_verify_exprs, node, expr);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_ast_ghost(Ast *node) {
	if (node == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.ast_ghost, node, true);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_entity_proc_kind(Entity *e, VerifyProcKind kind) {
	if (e == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.entity_proc_kinds, e, kind);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_entity_clauses(Entity *e, VerifyClauseList *clauses) {
	if (e == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.entity_clauses, e, clauses);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_entity_ghost(Entity *e) {
	if (e == nullptr) {
		return;
	}
	e->flags.fetch_or(EntityFlag_VerifyGhost, std::memory_order_relaxed);
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.entity_ghost, e, true);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_type_clauses(Type *t, VerifyClauseList *clauses) {
	if (t == nullptr) {
		return;
	}
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.type_clauses, t, clauses);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal VerifyDepType *verify_get_ast_dep_type(Ast *node) {
	if (node == nullptr) return nullptr;
	mutex_lock(&global_verify_state.mutex);
	VerifyDepType *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyDepType **found = map_get(&global_verify_state.ast_dep_types, node);
		if (found != nullptr) res = *found;
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyDepType *verify_get_entity_dep_type(Entity *e) {
	if (e == nullptr) return nullptr;
	mutex_lock(&global_verify_state.mutex);
	VerifyDepType *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyDepType **found = map_get(&global_verify_state.entity_dep_types, e);
		if (found != nullptr) res = *found;
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyDepType *verify_get_type_dep_type(Type *t) {
	if (t == nullptr) return nullptr;
	mutex_lock(&global_verify_state.mutex);
	VerifyDepType *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyDepType **found = map_get(&global_verify_state.type_dep_types, t);
		if (found != nullptr) res = *found;
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal VerifyDepTypeInst *verify_get_ast_dep_type_inst(Ast *node) {
	if (node == nullptr) return nullptr;
	mutex_lock(&global_verify_state.mutex);
	VerifyDepTypeInst *res = nullptr;
	if (global_verify_state.initialized) {
		VerifyDepTypeInst **found = map_get(&global_verify_state.ast_dep_type_insts, node);
		if (found != nullptr) res = *found;
	}
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal void verify_set_ast_dep_type(Ast *node, VerifyDepType *dt) {
	if (node == nullptr) return;
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	if (dt == nullptr) map_remove(&global_verify_state.ast_dep_types, node);
	else map_set(&global_verify_state.ast_dep_types, node, dt);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_entity_dep_type(Entity *e, VerifyDepType *dt) {
	if (e == nullptr) return;
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.entity_dep_types, e, dt);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_type_dep_type(Type *t, VerifyDepType *dt) {
	if (t == nullptr) return;
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.type_dep_types, t, dt);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal void verify_set_ast_dep_type_inst(Ast *node, VerifyDepTypeInst *inst) {
	if (node == nullptr) return;
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.ast_dep_type_insts, node, inst);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal VerifyClauseList *verify_clone_clause_list(VerifyClauseList *src, AstFile *f) {
	if (src == nullptr) return nullptr;
	VerifyClauseList *dst = permanent_alloc_item<VerifyClauseList>();
	*dst = *src;
	array_init(&dst->items, permanent_allocator(), 0, src->items.count);
	for (VerifyClause const &it : src->items) {
		VerifyClause c = it;
		c.expr = clone_ast(it.expr, f);
		array_add(&dst->items, c);
	}
	dst->depth_expr  = clone_ast(src->depth_expr, f);
	dst->states_expr = clone_ast(src->states_expr, f);
	dst->unwind_expr = clone_ast(src->unwind_expr, f);
	return dst;
}

gb_internal void verify_clone_ast_meta(Ast *src, Ast *dst, AstFile *f) {
	if (src == nullptr || dst == nullptr || !global_verify_state.initialized) {
		return;
	}
	VerifyClauseList *cl = verify_get_ast_clauses(src);
	if (cl != nullptr) {
		verify_set_ast_clauses(dst, verify_clone_clause_list(cl, f));
	}
	VerifyProcKind pk = verify_get_ast_proc_kind(src);
	if (pk != VerifyProc_None) {
		verify_set_ast_proc_kind(dst, pk);
	}
	if (verify_is_ghost_ast(src)) {
		verify_set_ast_ghost(dst);
	}
	VerifyExprNode *vn = verify_get_ast_expr(src);
	if (vn != nullptr) {
		VerifyExprNode *nv = permanent_alloc_item<VerifyExprNode>();
		*nv = *vn;
		nv->type_expr    = clone_ast(vn->type_expr, f);
		nv->range_lo     = clone_ast(vn->range_lo, f);
		nv->range_hi     = clone_ast(vn->range_hi, f);
		nv->arg0         = clone_ast(vn->arg0, f);
		nv->arg1         = clone_ast(vn->arg1, f);
		nv->max_len_expr = clone_ast(vn->max_len_expr, f);
		verify_set_ast_expr(dst, nv);
	}
	VerifyDepType *dt = verify_get_ast_dep_type(src);
	if (dt != nullptr) {
		VerifyDepType *ndt = permanent_alloc_item<VerifyDepType>();
		array_init(&ndt->params, permanent_allocator(), 0, dt->params.count);
		for (VerifyDepParam const &dp : dt->params) {
			VerifyDepParam ndp = dp;
			ndp.type_expr = clone_ast(dp.type_expr, f);
			ndp.checked_type = nullptr;
			array_add(&ndt->params, ndp);
		}
		ndt->clauses = verify_clone_clause_list(dt->clauses, f);
		verify_set_ast_dep_type(dst, ndt);
	}
	VerifyDepTypeInst *inst = verify_get_ast_dep_type_inst(src);
	if (inst != nullptr) {
		VerifyDepTypeInst *ninst = permanent_alloc_item<VerifyDepTypeInst>();
		ninst->dep_type = inst->dep_type;
		ninst->type_entity = inst->type_entity;
		ninst->args_checked = false;
		array_init(&ninst->args, permanent_allocator(), 0, inst->args.count);
		for (Ast *a : inst->args) {
			array_add(&ninst->args, clone_ast(a, f));
		}
		verify_set_ast_dep_type_inst(dst, ninst);
	}
}

gb_internal bool verify_is_clause_tag_name(String name) {
	return name == "pre" ||
	       name == "post" ||
	       name == "inv" ||
	       name == "decreases" ||
	       name == "mut" ||
	       name == "grows" ||
	       name == "no_overflow" ||
	       name == "wrapping" ||
	       name == "trusted" ||
	       name == "pure" ||
	       name == "bmc" ||
	       name == "depth" ||
	       name == "states" ||
	       name == "unwind" ||
	       name == "oom";
}

gb_internal bool verify_is_proc_tag_name(String name) {
	return name == "optional_ok" ||
	       name == "optional_allocator_error" ||
	       name == "require_results" ||
	       name == "bounds_check" ||
	       name == "no_bounds_check" ||
	       name == "type_assert" ||
	       name == "no_type_assert";
}

gb_internal bool verify_is_refinement_directive_name(String name) {
	return name == "forall" ||
	       name == "exists" ||
	       name == "old" ||
	       name == "int";
}

gb_internal bool verify_token_is_newline_tok(Token tok) {
	return tok.kind == Token_Semicolon && tok.string == "\n";
}

gb_internal bool verify_peek_is_clause_block_at(AstFile *f, isize open_idx) {
	isize idx = open_idx + 1;
	Token t0 = peek_token_n(f, idx);
	while (verify_token_is_newline_tok(t0)) {
		idx += 1;
		t0 = peek_token_n(f, idx);
	}
	if (t0.kind == Token_CloseBracket) {
		return true;
	}
	if (t0.kind == Token_Hash) {
		Token t1 = peek_token_n(f, idx + 1);
		if (t1.kind == Token_Ident && verify_is_clause_tag_name(t1.string)) {
			return true;
		}
	}
	return false;
}

gb_internal void verify_skip_newline_for_clause_block(AstFile *f, bool allow_bare) {
	if (!verify_file_enabled(f)) {
		return;
	}
	if (!verify_token_is_newline_tok(f->curr_token)) {
		return;
	}
	Token next = peek_token_n(f, 0);
	if (next.kind != Token_OpenBracket) {
		return;
	}
	if (allow_bare || verify_peek_is_clause_block_at(f, 0)) {
		advance_token(f);
	}
}

gb_internal bool verify_parse_file_tag(AstFile *f, Token tok, String s) {
	String rest = string_trim_starts_with(s, str_lit("verify"));
	rest = string_trim_whitespace(rest);
	if (rest.len == 0) {
		f->flags |= AstFile_Verify;
		return true;
	}
	if (rest == "strict") {
		f->flags |= AstFile_Verify | AstFile_VerifyStrict;
		return true;
	}
	syntax_error(tok, "Unknown #+verify option '%.*s'; expected empty or 'strict'", LIT(rest));
	return true;
}

gb_internal bool verify_is_clause_block_start(AstFile *f) {
	if (!verify_file_enabled(f) || f->curr_token.kind != Token_OpenBracket) {
		return false;
	}
	isize idx = 0;
	Token t0 = peek_token_n(f, idx);
	while (verify_token_is_newline_tok(t0)) {
		idx += 1;
		t0 = peek_token_n(f, idx);
	}
	if (t0.kind == Token_CloseBracket) {
		return true;
	}
	if (t0.kind == Token_Hash) {
		Token t1 = peek_token_n(f, idx + 1);
		if (t1.kind == Token_Ident && verify_is_clause_tag_name(t1.string)) {
			return true;
		}
	}
	return false;
}

gb_internal bool verify_is_type_refinement_start(AstFile *f) {
	if (!verify_file_enabled(f) || f->curr_token.kind != Token_OpenBracket) {
		return false;
	}
	isize idx = 0;
	Token t0 = peek_token_n(f, idx);
	while (verify_token_is_newline_tok(t0)) {
		idx += 1;
		t0 = peek_token_n(f, idx);
	}
	if (t0.kind == Token_CloseBracket) {
		return false;
	}
	if (t0.kind == Token_Hash) {
		Token t1 = peek_token_n(f, idx + 1);
		if (t1.kind == Token_Ident && (t1.string == "forall" || t1.string == "exists")) {
			return true;
		}
		if (t1.kind != Token_Ident || !verify_is_refinement_directive_name(t1.string)) {
			return false;
		}
	}
	bool has_explicit_binder = false;
	if (t0.kind == Token_Ident) {
		Token t1 = peek_token_n(f, idx + 1);
		if (t1.kind == Token_Or) {
			if (f->allow_type) {
				return true;
			}
			has_explicit_binder = true;
		}
	}

	bool saw_it = false;
	bool saw_pred_op = false;
	bool saw_call = false;
	bool saw_ternary = false;
	isize token_count = 0;
	isize depth = 1;
	for (isize i = idx; i < idx + 512; i++) {
		Token tk = peek_token_n(f, i);
		if (tk.kind == Token_EOF || tk.kind == Token_Invalid) {
			return false;
		}
		if (tk.kind == Token_OpenBracket) {
			depth += 1;
		} else if (tk.kind == Token_CloseBracket) {
			depth -= 1;
			if (depth == 0) {
				break;
			}
		} else if (depth == 1) {
			token_count += 1;
			if (tk.kind == Token_Ident && tk.string == "it") {
				saw_it = true;
			} else if (tk.kind == Token_OpenParen) {
				saw_call = true;
			} else if (tk.kind == Token_Question || tk.kind == Token_if || tk.kind == Token_else) {
				saw_ternary = true;
			} else if (tk.kind == Token_FatArrow ||
			           tk.kind == Token_CmpEq ||
			           tk.kind == Token_NotEq ||
			           tk.kind == Token_Lt ||
			           tk.kind == Token_Gt ||
			           tk.kind == Token_LtEq ||
			           tk.kind == Token_GtEq ||
			           tk.kind == Token_CmpAnd ||
			           tk.kind == Token_CmpOr ||
			           tk.kind == Token_Not) {
				saw_pred_op = true;
			} else if (tk.kind == Token_Hash) {
				Token next = peek_token_n(f, i + 1);
				if (next.kind == Token_Ident && verify_is_refinement_directive_name(next.string)) {
					saw_pred_op = true;
				}
			}
		}
	}
	if (has_explicit_binder) {
		return saw_pred_op || saw_call;
	}
	if (f->allow_type) {
		return saw_it || saw_pred_op;
	}
	return saw_it && !saw_ternary && token_count > 1 && (saw_pred_op || saw_call);
}

gb_internal bool verify_is_template_keyword(AstFile *f, Token tok) {
	if (!verify_file_enabled(f) || tok.kind != Token_Ident) {
		return false;
	}
	if (tok.string != "spec" && tok.string != "proof" && tok.string != "model") {
		return false;
	}
	Token open = peek_token_n(f, 0);
	if (open.kind != Token_OpenParen) {
		return false;
	}

	isize depth = 1;
	isize idx = 1;
	while (depth > 0) {
		Token tk = peek_token_n(f, idx);
		if (tk.kind == Token_EOF || tk.kind == Token_Invalid) {
			return false;
		}
		if (tk.kind == Token_OpenParen) {
			depth += 1;
		} else if (tk.kind == Token_CloseParen) {
			depth -= 1;
		}
		idx += 1;
		if (idx > 1024) {
			return false;
		}
	}

	Token after = peek_token_n(f, idx);
	while (verify_token_is_newline_tok(after)) {
		idx += 1;
		after = peek_token_n(f, idx);
	}
	if (after.kind == Token_OpenBrace ||
	    after.kind == Token_Uninit ||
	    after.kind == Token_where) {
		return true;
	}
	if (after.kind == Token_OpenBracket) {
		return verify_peek_is_clause_block_at(f, idx);
	}
	if (after.kind == Token_Hash) {
		Token tag = peek_token_n(f, idx + 1);
		return tag.kind == Token_Ident && verify_is_proc_tag_name(tag.string);
	}
	if (after.kind == Token_ArrowRight) {
		Token r0 = peek_token_n(f, idx + 1);
		Token r1 = peek_token_n(f, idx + 2);
		if (r0.kind == Token_Ident && r1.kind == Token_OpenParen) {
			return false;
		}
		return true;
	}
	return false;
}

gb_internal bool verify_is_assert_expr_form(AstFile *f) {
	if (!verify_file_enabled(f)) {
		return false;
	}
	if (f->curr_token.kind != Token_OpenParen) {
		return true;
	}
	isize depth = 1;
	isize idx = 0;
	while (depth > 0) {
		Token tk = peek_token_n(f, idx);
		if (tk.kind == Token_EOF || tk.kind == Token_Invalid) {
			return false;
		}
		if (tk.kind == Token_OpenParen) {
			depth += 1;
		} else if (tk.kind == Token_CloseParen) {
			depth -= 1;
		}
		idx += 1;
		if (idx > 1024) {
			return false;
		}
	}
	Token after = peek_token_n(f, idx);
	if (after.kind == Token_FatArrow ||
	    after.kind == Token_CmpAnd ||
	    after.kind == Token_CmpOr ||
	    after.kind == Token_CmpEq ||
	    after.kind == Token_NotEq ||
	    after.kind == Token_Lt ||
	    after.kind == Token_Gt ||
	    after.kind == Token_LtEq ||
	    after.kind == Token_GtEq) {
		return true;
	}
	return false;
}

gb_internal Ast *verify_make_expr_ast(AstFile *f, VerifyExprNode *vn) {
	Ast *node = ast_basic_directive(f, vn->token, vn->token);
	verify_set_ast_expr(node, vn);
	return node;
}

gb_internal VerifyExprNode *verify_alloc_expr_node(VerifyExprKind kind, Token tok) {
	VerifyExprNode *vn = permanent_alloc_item<VerifyExprNode>();
	vn->kind = kind;
	vn->token = tok;
	return vn;
}

gb_internal VerifyClauseList *verify_try_parse_clause_block(AstFile *f, bool allow_bare_refine) {
	if (!verify_file_enabled(f) || f->curr_token.kind != Token_OpenBracket) {
		return nullptr;
	}

	isize prev_expr_level = f->expr_level;
	bool prev_allow_newline = f->allow_newline;
	bool prev_allow_type = f->allow_type;
	bool prev_allow_range = f->allow_range;
	defer ({
		f->expr_level = prev_expr_level;
		f->allow_newline = prev_allow_newline;
		f->allow_type = prev_allow_type;
		f->allow_range = prev_allow_range;
	});

	f->expr_level = 1;
	f->allow_newline = true;
	f->allow_type = false;
	f->allow_range = false;

	Token open = expect_token(f, Token_OpenBracket);
	VerifyClauseList *cl = permanent_alloc_item<VerifyClauseList>();
	cl->open = open;
	array_init(&cl->items, permanent_allocator());

	while (f->curr_token.kind != Token_CloseBracket &&
	       f->curr_token.kind != Token_EOF) {
		VerifyClause item = {};
		if (f->curr_token.kind == Token_Hash) {
			Token next_tok = peek_token_n(f, 0);
			if (next_tok.kind == Token_Ident &&
			    (next_tok.string == "forall" || next_tok.string == "exists" ||
			     next_tok.string == "old" || next_tok.string == "int")) {
				if (!allow_bare_refine) {
					syntax_error(next_tok, "Directive '#%.*s' requires a clause tag like '#pre' or '#post'", LIT(next_tok.string));
				}
				item.kind = VerifyClause_Refine;
				item.token = f->curr_token;
				item.expr = parse_expr(f, false);
				array_add(&cl->items, item);
			} else {
				Token hash = expect_token(f, Token_Hash);
				gb_unused(hash);
				Token name = expect_token(f, Token_Ident);
				item.token = name;
				String s = name.string;
				if (s == "pre") {
					item.kind = VerifyClause_Pre;
					item.expr = parse_expr(f, false);
				} else if (s == "post") {
					item.kind = VerifyClause_Post;
					item.expr = parse_expr(f, false);
				} else if (s == "inv") {
					item.kind = VerifyClause_Inv;
					item.expr = parse_expr(f, false);
				} else if (s == "decreases") {
					item.kind = VerifyClause_Decreases;
					item.expr = parse_expr(f, false);
				} else if (s == "mut") {
					item.kind = VerifyClause_Mut;
					item.expr = parse_expr(f, false);
				} else if (s == "grows") {
					item.kind = VerifyClause_Grows;
					item.expr = parse_expr(f, false);
				} else if (s == "no_overflow") {
					item.kind = VerifyClause_NoOverflow;
					cl->is_no_overflow = true;
				} else if (s == "wrapping") {
					item.kind = VerifyClause_Wrapping;
					cl->is_wrapping = true;
				} else if (s == "trusted") {
					item.kind = VerifyClause_Trusted;
					cl->is_trusted = true;
				} else if (s == "pure") {
					item.kind = VerifyClause_Pure;
					cl->is_pure = true;
				} else if (s == "bmc") {
					item.kind = VerifyClause_Bmc;
					cl->is_bmc = true;
				} else if (s == "oom") {
					item.kind = VerifyClause_Oom;
					cl->is_oom = true;
				} else if (s == "depth") {
					item.kind = VerifyClause_Depth;
					item.expr = parse_expr(f, false);
					cl->has_depth = true;
					cl->depth_expr = item.expr;
				} else if (s == "states") {
					item.kind = VerifyClause_States;
					item.expr = parse_expr(f, false);
					cl->has_states = true;
					cl->states_expr = item.expr;
				} else if (s == "unwind") {
					item.kind = VerifyClause_Unwind;
					item.expr = parse_expr(f, false);
					cl->has_unwind = true;
					cl->unwind_expr = item.expr;
				} else {
					syntax_error(name, "Unknown verification clause '#%.*s'", LIT(s));
					if (f->curr_token.kind != Token_Comma && f->curr_token.kind != Token_CloseBracket && f->curr_token.kind != Token_EOF) {
						(void)parse_expr(f, false);
					}
					if (!allow_token(f, Token_Comma)) {
						break;
					}
					continue;
				}
				array_add(&cl->items, item);
			}
		} else if (allow_bare_refine) {
			item.kind = VerifyClause_Refine;
			if (f->curr_token.kind == Token_Ident && peek_token_n(f, 0).kind == Token_Or) {
				item.binder = expect_token(f, Token_Ident);
				item.token = item.binder;
				expect_token(f, Token_Or);
			} else {
				item.token = f->curr_token;
			}
			item.expr = parse_expr(f, false);
			array_add(&cl->items, item);
		} else {
			syntax_error(f->curr_token, "Expected '#' clause directive in verification block, got '%.*s'", LIT(token_to_string(f->curr_token)));
			advance_token(f);
			if (!allow_token(f, Token_Comma)) {
				break;
			}
			continue;
		}

		if (!allow_token(f, Token_Comma)) {
			break;
		}
	}

	cl->close = expect_token(f, Token_CloseBracket);
	return cl;
}

gb_internal VerifyClauseList *verify_try_parse_type_refinement(AstFile *f) {
	if (!verify_is_type_refinement_start(f)) {
		return nullptr;
	}
	return verify_try_parse_clause_block(f, true);
}

gb_internal bool verify_expr_targets_slice(Ast *node, String binder_name, bool allow_nil_cmp) {
	if (node == nullptr) {
		return false;
	}
	VerifyExprNode *vn = verify_get_ast_expr(node);
	if (vn != nullptr) {
		if (vn->kind == VerifyExpr_Forall || vn->kind == VerifyExpr_Exists) {
			return true;
		}
		if (verify_expr_targets_slice(vn->range_lo, binder_name, allow_nil_cmp)) return true;
		if (verify_expr_targets_slice(vn->range_hi, binder_name, allow_nil_cmp)) return true;
		if (verify_expr_targets_slice(vn->arg0, binder_name, allow_nil_cmp)) return true;
		if (verify_expr_targets_slice(vn->arg1, binder_name, allow_nil_cmp)) return true;
		return false;
	}
	switch (node->kind) {
	case Ast_ParenExpr:
		return verify_expr_targets_slice(node->ParenExpr.expr, binder_name, allow_nil_cmp);
	case Ast_UnaryExpr:
		return verify_expr_targets_slice(node->UnaryExpr.expr, binder_name, allow_nil_cmp);
	case Ast_BinaryExpr:
		if (allow_nil_cmp && (node->BinaryExpr.op.kind == Token_CmpEq || node->BinaryExpr.op.kind == Token_NotEq)) {
			Ast *l = unparen_expr(node->BinaryExpr.left);
			Ast *r = unparen_expr(node->BinaryExpr.right);
			if (l && r && l->kind == Ast_Ident && r->kind == Ast_Ident) {
				if ((l->Ident.token.string == binder_name && r->Ident.token.string == "nil") ||
				    (r->Ident.token.string == binder_name && l->Ident.token.string == "nil")) {
					return true;
				}
			}
		}
		return verify_expr_targets_slice(node->BinaryExpr.left, binder_name, allow_nil_cmp) ||
		       verify_expr_targets_slice(node->BinaryExpr.right, binder_name, allow_nil_cmp);
	case Ast_CallExpr:
		if (node->CallExpr.proc != nullptr && node->CallExpr.proc->kind == Ast_Ident) {
			String fn = node->CallExpr.proc->Ident.token.string;
			if ((fn == "len" || fn == "cap") && node->CallExpr.args.count == 1) {
				Ast *arg0 = unparen_expr(node->CallExpr.args[0]);
				if (arg0 != nullptr && arg0->kind == Ast_Ident && arg0->Ident.token.string == binder_name) {
					return true;
				}
			}
		}
		for (Ast *arg : node->CallExpr.args) {
			if (verify_expr_targets_slice(arg, binder_name, allow_nil_cmp)) return true;
		}
		return verify_expr_targets_slice(node->CallExpr.proc, binder_name, allow_nil_cmp);
	case Ast_IndexExpr: {
		Ast *base = unparen_expr(node->IndexExpr.expr);
		if (base != nullptr && base->kind == Ast_Ident && base->Ident.token.string == binder_name) {
			return true;
		}
		return verify_expr_targets_slice(node->IndexExpr.expr, binder_name, allow_nil_cmp) ||
		       verify_expr_targets_slice(node->IndexExpr.index, binder_name, allow_nil_cmp);
	}
	case Ast_SliceExpr: {
		Ast *base = unparen_expr(node->SliceExpr.expr);
		if (base != nullptr && base->kind == Ast_Ident && base->Ident.token.string == binder_name) {
			return true;
		}
		return verify_expr_targets_slice(node->SliceExpr.expr, binder_name, allow_nil_cmp) ||
		       verify_expr_targets_slice(node->SliceExpr.low, binder_name, allow_nil_cmp) ||
		       verify_expr_targets_slice(node->SliceExpr.high, binder_name, allow_nil_cmp);
	}
	case Ast_SelectorExpr:
		return verify_expr_targets_slice(node->SelectorExpr.expr, binder_name, allow_nil_cmp);
	case Ast_TernaryIfExpr:
		return verify_expr_targets_slice(node->TernaryIfExpr.x, binder_name, allow_nil_cmp) ||
		       verify_expr_targets_slice(node->TernaryIfExpr.cond, binder_name, allow_nil_cmp) ||
		       verify_expr_targets_slice(node->TernaryIfExpr.y, binder_name, allow_nil_cmp);
	}
	return false;
}

gb_internal bool verify_clause_list_targets_slice(VerifyClauseList *cl, Ast *elem) {
	if (cl == nullptr) {
		return false;
	}
	bool allow_nil_cmp = (elem == nullptr) || (elem->kind != Ast_PointerType && elem->kind != Ast_MultiPointerType);
	for (VerifyClause const &item : cl->items) {
		if (item.kind != VerifyClause_Refine) {
			continue;
		}
		String binder_name = item.binder.kind == Token_Ident ? item.binder.string : str_lit("it");
		if (verify_expr_targets_slice(item.expr, binder_name, allow_nil_cmp)) {
			return true;
		}
	}
	return false;
}

gb_internal Ast *verify_try_parse_template_lit(AstFile *f, Token tok) {
	if (!verify_is_template_keyword(f, tok)) {
		return nullptr;
	}

	VerifyProcKind kind = VerifyProc_None;
	if (tok.string == "spec") {
		kind = VerifyProc_Spec;
	} else if (tok.string == "proof") {
		kind = VerifyProc_Proof;
	} else if (tok.string == "model") {
		kind = VerifyProc_Model;
	} else {
		return nullptr;
	}

	Token kw_tok = advance_token(f);
	Ast *type = parse_proc_type(f, kw_tok);
	Token where_token = {};
	Array<Ast *> where_clauses = {};
	u64 tags = 0;

	skip_possible_newline_for_literal(f);

	if (f->curr_token.kind == Token_where) {
		where_token = expect_token(f, Token_where);
		isize prev_level = f->expr_level;
		f->expr_level = -1;
		where_clauses = parse_rhs_expr_list(f);
		f->expr_level = prev_level;
	}

	parse_proc_tags(f, &tags);
	GB_ASSERT(type->kind == Ast_ProcType);
	type->ProcType.tags = tags;

	verify_skip_newline_for_clause_block(f, false);
	VerifyClauseList *clauses = nullptr;
	if (verify_is_clause_block_start(f)) {
		clauses = verify_try_parse_clause_block(f, false);
	}

	skip_possible_newline_for_literal(f, where_token.kind == Token_where || clauses != nullptr);

	Ast *body = nullptr;
	if (allow_token(f, Token_Uninit)) {
		body = nullptr;
	} else if (f->curr_token.kind == Token_OpenBrace) {
		Ast *prev_proc = f->curr_proc;
		f->curr_proc = type;
		body = parse_body(f);
		f->curr_proc = prev_proc;
	} else {
		syntax_error(f->curr_token, "Expected '{', '[', or '---' in %.*s declaration", LIT(kw_tok.string));
		body = ast_block_stmt(f, {}, f->curr_token, f->curr_token);
	}

	Ast *lit = ast_proc_lit(f, type, body, tags, where_token, where_clauses);
	verify_set_ast_proc_kind(lit, kind);
	if (clauses != nullptr) {
		verify_set_ast_clauses(lit, clauses);
	}
	return lit;
}

gb_internal Ast *verify_parse_quantifier(AstFile *f, Token token, VerifyExprKind kind) {
	Array<Token> binders = array_make<Token>(temporary_allocator());
	Token first_binder = expect_token(f, Token_Ident);
	array_add(&binders, first_binder);
	while (allow_token(f, Token_Comma)) {
		Token next_binder = expect_token(f, Token_Ident);
		array_add(&binders, next_binder);
	}

	bool is_range_quant = false;
	bool range_inclusive = false;
	Ast *type_expr = nullptr;
	Ast *range_lo = nullptr;
	Ast *range_hi = nullptr;

	if (allow_token(f, Token_in)) {
		is_range_quant = true;
		bool prev_allow_range = f->allow_range;
		f->allow_range = false;
		range_lo = parse_expr(f, false);
		f->allow_range = prev_allow_range;
		if (allow_token(f, Token_RangeHalf)) {
			range_inclusive = false;
		} else if (allow_token(f, Token_RangeFull)) {
			range_inclusive = true;
		} else {
			syntax_error(f->curr_token, "Expected '..<' or '..=' in quantifier range");
		}
		range_hi = parse_expr(f, false);
	} else if (allow_token(f, Token_Colon)) {
		is_range_quant = false;
		bool prev_allow_type = f->allow_type;
		f->allow_type = true;
		type_expr = parse_type(f);
		f->allow_type = prev_allow_type;
	} else {
		syntax_error(f->curr_token, "Expected 'in' or ':' after quantifier binder");
	}

	expect_token(f, Token_Colon);
	Ast *body = parse_expr(f, false);

	Ast *res = body;
	for (isize i = binders.count - 1; i >= 0; i--) {
		VerifyExprNode *vn = verify_alloc_expr_node(kind, token);
		vn->binder = binders[i];
		vn->is_range_quant = is_range_quant;
		vn->range_inclusive = range_inclusive;
		if (is_range_quant) {
			vn->range_lo = (i == 0) ? range_lo : clone_ast(range_lo, f);
			vn->range_hi = (i == 0) ? range_hi : clone_ast(range_hi, f);
		} else {
			vn->type_expr = (i == 0) ? type_expr : clone_ast(type_expr, f);
		}
		vn->arg0 = res;
		res = verify_make_expr_ast(f, vn);
	}
	return res;
}

gb_internal Ast *verify_try_parse_hash_directive(AstFile *f, Token token, Token name) {
	if (!verify_file_enabled(f)) {
		return nullptr;
	}
	String s = name.string;
	if (s == "old" || s == "int") {
		if (f->curr_token.kind != Token_OpenParen) {
			syntax_error(name, "'#%.*s' must be called with parentheses", LIT(s));
			return ast_bad_expr(f, token, name);
		}
		expect_token(f, Token_OpenParen);
		isize prev_expr_level = f->expr_level;
		f->expr_level = gb_max(prev_expr_level, 0) + 1;
		Ast *arg = parse_expr(f, false);
		f->expr_level = prev_expr_level;
		expect_token(f, Token_CloseParen);
		VerifyExprNode *vn = verify_alloc_expr_node(s == "old" ? VerifyExpr_Old : VerifyExpr_Int, token);
		vn->arg0 = arg;
		return verify_make_expr_ast(f, vn);
	}
	if (s == "forall") {
		return verify_parse_quantifier(f, token, VerifyExpr_Forall);
	}
	if (s == "exists") {
		return verify_parse_quantifier(f, token, VerifyExpr_Exists);
	}
	if (s == "assert" || s == "assume") {
		Ast *arg = parse_expr(f, false);
		VerifyExprNode *vn = verify_alloc_expr_node(s == "assert" ? VerifyExpr_Assert : VerifyExpr_Assume, token);
		vn->arg0 = arg;
		return verify_make_expr_ast(f, vn);
	}
	if (s == "any") {
		if (f->curr_token.kind != Token_OpenParen) {
			syntax_error(name, "'#any' must be called with parentheses, e.g. #any(u64)");
			return ast_bad_expr(f, token, name);
		}
		expect_token(f, Token_OpenParen);
		isize prev_expr_level = f->expr_level;
		bool prev_allow_type = f->allow_type;
		f->expr_level = gb_max(prev_expr_level, 0) + 1;
		f->allow_type = true;
		Ast *type_expr = parse_type(f);
		f->allow_type = false;
		Ast *max_len_expr = nullptr;
		if (allow_token(f, Token_Comma)) {
			if (f->curr_token.kind != Token_CloseParen) {
				Token opt = expect_token(f, Token_Ident);
				if (opt.string != "max_len") {
					syntax_error(opt, "Expected 'max_len' option in #any, got '%.*s'", LIT(opt.string));
				}
				expect_token(f, Token_Eq);
				max_len_expr = parse_expr(f, false);
				allow_token(f, Token_Comma);
			}
		}
		f->allow_type = prev_allow_type;
		f->expr_level = prev_expr_level;
		expect_token(f, Token_CloseParen);
		VerifyExprNode *vn = verify_alloc_expr_node(VerifyExpr_Any, token);
		vn->type_expr = type_expr;
		vn->max_len_expr = max_len_expr;
		return verify_make_expr_ast(f, vn);
	}
	if (s == "ghost") {
		Ast *arg = parse_expr(f, false);
		VerifyExprNode *vn = verify_alloc_expr_node(VerifyExpr_Ghost, token);
		vn->arg0 = arg;
		Ast *node = verify_make_expr_ast(f, vn);
		verify_set_ast_ghost(node);
		return node;
	}
	return nullptr;
}

gb_internal Ast *verify_try_parse_implies(AstFile *f, Ast *lhs) {
	if (!verify_file_enabled(f) || f->curr_token.kind != Token_FatArrow) {
		return lhs;
	}
	Token op = expect_token(f, Token_FatArrow);
	Ast *rhs = parse_binary_expr(f, false, 2);
	VerifyExprNode *vn = verify_alloc_expr_node(VerifyExpr_Implies, op);
	vn->arg0 = lhs;
	vn->arg1 = rhs;
	return verify_make_expr_ast(f, vn);
}

gb_internal bool verify_is_dep_type_decl_start(AstFile *f) {
	if (!verify_file_enabled(f) || f->curr_token.kind != Token_OpenParen) {
		return false;
	}
	isize idx = 0;
	Token t0 = peek_token_n(f, idx);
	while (verify_token_is_newline_tok(t0)) {
		idx += 1;
		t0 = peek_token_n(f, idx);
	}
	if (t0.kind != Token_Ident) {
		return false;
	}
	Token t1 = peek_token_n(f, idx + 1);
	if (t1.kind != Token_Colon && t1.kind != Token_Comma) {
		return false;
	}
	bool saw_colon_at_depth1 = (t1.kind == Token_Colon);
	isize depth = 1;
	isize close_idx = -1;
	for (isize i = idx; i < idx + 256; i++) {
		Token tk = peek_token_n(f, i);
		if (tk.kind == Token_EOF || tk.kind == Token_Invalid) {
			return false;
		}
		if (tk.kind == Token_OpenParen) {
			depth += 1;
		} else if (tk.kind == Token_CloseParen) {
			depth -= 1;
			if (depth == 0) {
				close_idx = i;
				break;
			}
		} else if (depth == 1 && tk.kind == Token_Colon) {
			saw_colon_at_depth1 = true;
		}
	}
	if (!saw_colon_at_depth1 || close_idx < 0) {
		return false;
	}
	isize after = close_idx + 1;
	Token ta = peek_token_n(f, after);
	while (verify_token_is_newline_tok(ta)) {
		after += 1;
		ta = peek_token_n(f, after);
	}
	return ta.kind == Token_OpenBracket;
}

gb_internal VerifyDepType *verify_try_parse_dep_type(AstFile *f) {
	if (!verify_is_dep_type_decl_start(f)) {
		return nullptr;
	}
	expect_token(f, Token_OpenParen);
	VerifyDepType *dt = permanent_alloc_item<VerifyDepType>();
	array_init(&dt->params, permanent_allocator(), 0, 2);

	isize prev_expr_level = f->expr_level;
	bool prev_allow_type = f->allow_type;
	f->expr_level = gb_max(prev_expr_level, 0) + 1;

	while (f->curr_token.kind != Token_CloseParen && f->curr_token.kind != Token_EOF) {
		while (verify_token_is_newline_tok(f->curr_token)) {
			advance_token(f);
		}
		if (f->curr_token.kind == Token_CloseParen) break;
		Array<Token> names = {};
		array_init(&names, temporary_allocator(), 0, 2);
		Token nm = expect_token(f, Token_Ident);
		array_add(&names, nm);
		while (allow_token(f, Token_Comma)) {
			if (f->curr_token.kind == Token_CloseParen) break;
			Token nm2 = expect_token(f, Token_Ident);
			array_add(&names, nm2);
		}
		expect_token(f, Token_Colon);
		f->allow_type = true;
		Ast *t_expr = parse_type(f);
		f->allow_type = false;
		for (isize k = 0; k < names.count; k++) {
			VerifyDepParam dp = {};
			dp.name = names[k];
			dp.type_expr = (k == 0) ? t_expr : clone_ast(t_expr, f);
			array_add(&dt->params, dp);
		}
		if (!allow_token(f, Token_Comma)) {
			break;
		}
	}

	f->allow_type = prev_allow_type;
	f->expr_level = prev_expr_level;
	expect_token(f, Token_CloseParen);

	verify_skip_newline_for_clause_block(f, true);
	if (f->curr_token.kind == Token_OpenBracket) {
		dt->clauses = verify_try_parse_clause_block(f, true);
	}
	return dt;
}
