gb_internal void verify_state_ensure_init_locked(void) {
	if (global_verify_state.initialized) {
		return;
	}
	map_init(&global_verify_state.ast_clauses, 64);
	map_init(&global_verify_state.ast_verify_exprs, 64);
	map_init(&global_verify_state.ast_ghost, 64);
	map_init(&global_verify_state.entity_clauses, 64);
	map_init(&global_verify_state.entity_ghost, 64);
	map_init(&global_verify_state.type_clauses, 64);
	map_init(&global_verify_state.ast_dep_types, 64);
	map_init(&global_verify_state.entity_dep_types, 64);
	map_init(&global_verify_state.type_dep_types, 64);
	map_init(&global_verify_state.ast_dep_type_insts, 64);
	map_init(&global_verify_state.ast_refinement_checked, 64);
	map_init(&global_verify_state.ast_math_int, 64);
	map_init(&global_verify_state.ast_slice_parent, 64);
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

gb_internal bool verify_is_ghost_entity(Entity *e) {
	return e != nullptr && (e->flags.load(std::memory_order_relaxed) & EntityFlag_VerifyGhost) != 0;
}

gb_internal bool verify_is_erased_entity(Entity *e) {
	return verify_is_ghost_entity(e);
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
		nv->triggers     = {};
		if (vn->triggers.count > 0) {
			array_init(&nv->triggers, permanent_allocator(), 0, vn->triggers.count);
			for (Array<Ast *> const &grp : vn->triggers) {
				Array<Ast *> ngrp = {};
				array_init(&ngrp, permanent_allocator(), 0, grp.count);
				for (Ast *te : grp) {
					array_add(&ngrp, clone_ast(te, f));
				}
				array_add(&nv->triggers, ngrp);
			}
		}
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
	       name == "ghost" ||
	       name == "oom" ||
	       name == "opaque" ||
	       name == "fuel";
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

gb_internal void verify_skip_newline_for_where(AstFile *f) {
	if (!verify_file_enabled(f)) {
		return;
	}
	if (!verify_token_is_newline_tok(f->curr_token)) {
		return;
	}
	if (peek_token_n(f, 0).kind == Token_where) {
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

gb_internal void verify_parse_single_hash_clause(AstFile *f, VerifyClauseList *cl) {
	Token hash = expect_token(f, Token_Hash);
	gb_unused(hash);
	Token name = expect_token(f, Token_Ident);
	VerifyClause item = {};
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
	} else if (s == "ghost") {
		item.kind = VerifyClause_Ghost;
		cl->is_ghost = true;
	} else if (s == "oom") {
		item.kind = VerifyClause_Oom;
		cl->is_oom = true;
	} else if (s == "opaque") {
		item.kind = VerifyClause_Opaque;
		cl->is_opaque = true;
	} else if (s == "fuel") {
		item.kind = VerifyClause_Fuel;
		cl->has_fuel = true;
		if (allow_token(f, Token_OpenParen)) {
			isize prev_el = f->expr_level;
			f->expr_level = gb_max(prev_el, 0) + 1;
			item.expr = parse_expr(f, false);
			f->expr_level = prev_el;
			expect_token(f, Token_CloseParen);
		} else {
			item.expr = parse_expr(f, false);
		}
	} else {
		syntax_error(name, "Unknown verification clause '#%.*s'", LIT(s));
		return;
	}
	array_add(&cl->items, item);
}

gb_internal void verify_try_parse_where_clauses(
	AstFile *f,
	Token *odin_where_tok,
	Array<Ast *> *odin_where_clauses,
	VerifyClauseList **verify_out,
	bool allow_odin_where
) {
	if (!verify_file_enabled(f) || f->curr_token.kind != Token_where) {
		return;
	}

	isize prev_expr_level = f->expr_level;
	bool prev_allow_newline = f->allow_newline;
	bool prev_allow_type = f->allow_type;
	bool prev_allow_range = f->allow_range;
	bool prev_allow_in = f->allow_in_expr;
	defer ({
		f->expr_level = prev_expr_level;
		f->allow_newline = prev_allow_newline;
		f->allow_type = prev_allow_type;
		f->allow_range = prev_allow_range;
		f->allow_in_expr = prev_allow_in;
	});

	f->expr_level = -1;
	f->allow_newline = false;
	f->allow_type = false;
	f->allow_range = false;
	f->allow_in_expr = true;

	while (f->curr_token.kind == Token_where) {
		Token wtok = expect_token(f, Token_where);
		while (verify_token_is_newline_tok(f->curr_token)) {
			advance_token(f);
		}

		for (;;) {
			bool is_verify_clause = false;
			if (f->curr_token.kind == Token_Hash) {
				Token next = peek_token_n(f, 0);
				if (next.kind == Token_Ident && verify_is_clause_tag_name(next.string)) {
					is_verify_clause = true;
				}
			}

			if (is_verify_clause) {
				if (*verify_out == nullptr) {
					*verify_out = permanent_alloc_item<VerifyClauseList>();
					(*verify_out)->open = wtok;
					array_init(&(*verify_out)->items, permanent_allocator());
				}
				verify_parse_single_hash_clause(f, *verify_out);
				(*verify_out)->close = f->prev_token;
			} else if (allow_odin_where && odin_where_clauses != nullptr) {
				if (odin_where_tok != nullptr && odin_where_tok->kind == Token_Invalid) {
					*odin_where_tok = wtok;
				}
				if (odin_where_clauses->allocator.proc == nullptr) {
					*odin_where_clauses = array_make<Ast *>(ast_allocator(f));
				}
				Ast *expr = parse_expr(f, false);
				array_add(odin_where_clauses, expr);
			} else {
				syntax_error(f->curr_token, "Expected '#' verification clause after 'where', got '%.*s'", LIT(token_to_string(f->curr_token)));
				break;
			}

			if (!allow_token(f, Token_Comma)) {
				break;
			}

			isize nl_count = 0;
			Token after = f->curr_token;
			while (verify_token_is_newline_tok(after)) {
				after = peek_token_n(f, nl_count);
				nl_count += 1;
			}

			bool is_term =
				after.kind == Token_OpenBrace ||
				after.kind == Token_do ||
				after.kind == Token_Uninit ||
				after.kind == Token_CloseBrace ||
				after.kind == Token_CloseParen ||
				after.kind == Token_CloseBracket ||
				after.kind == Token_Semicolon ||
				after.kind == Token_EOF ||
				after.kind == Token_where;
			if (!is_term && after.kind == Token_Hash) {
				Token hnext = peek_token_n(f, nl_count);
				if (hnext.kind == Token_Ident && verify_is_proc_tag_name(hnext.string)) {
					is_term = true;
				}
			}
			if (!is_term && !allow_odin_where) {
				if (after.kind != Token_Hash) {
					is_term = true;
				} else {
					Token hnext = peek_token_n(f, nl_count);
					if (hnext.kind != Token_Ident || !verify_is_clause_tag_name(hnext.string)) {
						is_term = true;
					}
				}
			}
			if (is_term) {
				break;
			}
			while (verify_token_is_newline_tok(f->curr_token)) {
				advance_token(f);
			}
		}

		if (verify_token_is_newline_tok(f->curr_token) && peek_token_n(f, 0).kind == Token_where) {
			advance_token(f);
		}
	}
}

gb_internal VerifyClauseList *verify_parse_refinement_bracket(AstFile *f) {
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
	return verify_parse_refinement_bracket(f);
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

gb_internal bool verify_expr_compares_binder_with_nil(Ast *node, String binder_name) {
	if (node == nullptr) return false;
	VerifyExprNode *vn = verify_get_ast_expr(node);
	if (vn != nullptr) {
		return verify_expr_compares_binder_with_nil(vn->arg0, binder_name) ||
		       verify_expr_compares_binder_with_nil(vn->arg1, binder_name);
	}
	switch (node->kind) {
	case Ast_ParenExpr:
		return verify_expr_compares_binder_with_nil(node->ParenExpr.expr, binder_name);
	case Ast_UnaryExpr:
		return verify_expr_compares_binder_with_nil(node->UnaryExpr.expr, binder_name);
	case Ast_BinaryExpr:
		if (node->BinaryExpr.op.kind == Token_CmpEq || node->BinaryExpr.op.kind == Token_NotEq) {
			Ast *l = unparen_expr(node->BinaryExpr.left);
			Ast *r = unparen_expr(node->BinaryExpr.right);
			if (l && r && l->kind == Ast_Ident && r->kind == Ast_Ident) {
				if ((l->Ident.token.string == binder_name && r->Ident.token.string == "nil") ||
				    (r->Ident.token.string == binder_name && l->Ident.token.string == "nil")) {
					return true;
				}
			}
		}
		return verify_expr_compares_binder_with_nil(node->BinaryExpr.left, binder_name) ||
		       verify_expr_compares_binder_with_nil(node->BinaryExpr.right, binder_name);
	}
	return false;
}

gb_internal void verify_hoist_pointer_refinement(Ast *ptr, Ast *elem) {
	if (ptr == nullptr || elem == nullptr) return;
	VerifyClauseList *ecl = verify_get_ast_clauses(elem);
	if (ecl == nullptr) return;
	bool targets_ptr = false;
	for (VerifyClause const &item : ecl->items) {
		if (item.kind != VerifyClause_Refine) continue;
		String binder_name = item.binder.kind == Token_Ident ? item.binder.string : str_lit("it");
		if (verify_expr_compares_binder_with_nil(item.expr, binder_name)) {
			targets_ptr = true;
			break;
		}
	}
	if (targets_ptr) {
		verify_set_ast_clauses(elem, nullptr);
		verify_set_ast_clauses(ptr, ecl);
	}
}

gb_internal void verify_register_slice_parent(Ast *arr, Ast *elem) {
	if (arr == nullptr || elem == nullptr) return;
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	map_set(&global_verify_state.ast_slice_parent, elem, arr);
	mutex_unlock(&global_verify_state.mutex);
}

gb_internal Ast *verify_get_slice_parent(Ast *elem) {
	if (elem == nullptr) return nullptr;
	mutex_lock(&global_verify_state.mutex);
	verify_state_ensure_init_locked();
	Ast **found = map_get(&global_verify_state.ast_slice_parent, elem);
	Ast *res = found != nullptr ? *found : nullptr;
	mutex_unlock(&global_verify_state.mutex);
	return res;
}

gb_internal bool verify_type_ast_references_ident(Ast *node, String name) {
	if (node == nullptr) return false;
	switch (node->kind) {
	case Ast_Ident:
		return node->Ident.token.string == name;
	case Ast_ParenExpr:
		return verify_type_ast_references_ident(node->ParenExpr.expr, name);
	case Ast_PointerType:
		return verify_type_ast_references_ident(node->PointerType.type, name);
	case Ast_MultiPointerType:
		return verify_type_ast_references_ident(node->MultiPointerType.type, name);
	case Ast_ArrayType:
		return verify_type_ast_references_ident(node->ArrayType.elem, name) ||
		       verify_type_ast_references_ident(node->ArrayType.count, name);
	case Ast_DynamicArrayType:
		return verify_type_ast_references_ident(node->DynamicArrayType.elem, name);
	case Ast_MapType:
		return verify_type_ast_references_ident(node->MapType.key, name) ||
		       verify_type_ast_references_ident(node->MapType.value, name);
	case Ast_DistinctType:
		return verify_type_ast_references_ident(node->DistinctType.type, name);
	case Ast_CallExpr:
		if (verify_type_ast_references_ident(node->CallExpr.proc, name)) return true;
		for (Ast *arg : node->CallExpr.args) {
			if (verify_type_ast_references_ident(arg, name)) return true;
		}
		return false;
	case Ast_BitSetType:
		return verify_type_ast_references_ident(node->BitSetType.elem, name) ||
		       verify_type_ast_references_ident(node->BitSetType.underlying, name);
	}
	return false;
}

gb_internal void verify_rewrite_parametric_type_decl(AstFile *f, Ast **lhs_name, Ast **rhs_val) {
	if (f == nullptr || lhs_name == nullptr || rhs_val == nullptr || *lhs_name == nullptr || *rhs_val == nullptr) {
		return;
	}
	Ast *lhs = unparen_expr(*lhs_name);
	if (lhs == nullptr || lhs->kind != Ast_CallExpr) {
		return;
	}
	Ast *proc_ident = unparen_expr(lhs->CallExpr.proc);
	if (proc_ident == nullptr || proc_ident->kind != Ast_Ident || lhs->CallExpr.args.count == 0) {
		return;
	}
	Array<VerifyDepParam> params = {};
	array_init(&params, permanent_allocator(), 0, lhs->CallExpr.args.count);
	bool any_type_param = false;
	for (Ast *arg : lhs->CallExpr.args) {
		Ast *u = unparen_expr(arg);
		if (u == nullptr) return;
		VerifyDepParam dp = {};
		if (u->kind == Ast_Ident) {
			dp.name = u->Ident.token;
			dp.is_type_param = verify_type_ast_references_ident(*rhs_val, dp.name.string);
		} else if (u->kind == Ast_PolyType && u->PolyType.type != nullptr && u->PolyType.type->kind == Ast_Ident) {
			dp.name = u->PolyType.type->Ident.token;
			dp.is_type_param = true;
		} else {
			return;
		}
		if (dp.is_type_param) any_type_param = true;
		array_add(&params, dp);
	}

	Ast *rhs = *rhs_val;
	VerifyClauseList *rhs_cl = verify_get_ast_clauses(rhs);

	VerifyDepType *dt = permanent_alloc_item<VerifyDepType>();
	dt->params = params;
	dt->clauses = rhs_cl;
	dt->rhs_template = rhs;
	dt->decl_file = f;
	dt->is_type_parametric = any_type_param;

	*lhs_name = proc_ident;
	if (any_type_param) {
		Token dummy_tok = ast_token(rhs);
		dummy_tok.kind = Token_Ident;
		dummy_tok.string = str_lit("rawptr");
		Ast *placeholder = ast_ident(f, dummy_tok);
		verify_set_ast_dep_type(placeholder, dt);
		*rhs_val = placeholder;
	} else {
		verify_set_ast_clauses(rhs, nullptr);
		verify_set_ast_dep_type(rhs, dt);
	}
}

gb_internal void verify_attach_proc_modifiers(Ast *node, bool set_ghost, bool set_pure, bool set_wrapping = false, bool set_trusted = false, bool set_opaque = false) {
	if (node == nullptr) {
		return;
	}
	if (set_ghost) {
		verify_set_ast_ghost(node);
	}
	auto apply_to_proc_lit = [&](Ast *pl) {
		if (pl == nullptr) return;
		if (set_ghost) {
			verify_set_ast_ghost(pl);
		}
		if (set_pure || set_wrapping || set_trusted || set_opaque) {
			VerifyClauseList *cl = verify_get_ast_clauses(pl);
			if (cl == nullptr) {
				cl = permanent_alloc_item<VerifyClauseList>();
				array_init(&cl->items, permanent_allocator());
				verify_set_ast_clauses(pl, cl);
			}
			if (set_pure) cl->is_pure = true;
			if (set_wrapping) cl->is_wrapping = true;
			if (set_trusted) cl->is_trusted = true;
			if (set_opaque) cl->is_opaque = true;
		}
	};
	if (node->kind == Ast_ProcLit) {
		apply_to_proc_lit(node);
	} else if (node->kind == Ast_ValueDecl) {
		for (Ast *val : node->ValueDecl.values) {
			Ast *u = unparen_expr(val);
			if (u != nullptr && u->kind == Ast_ProcLit) {
				apply_to_proc_lit(u);
			}
		}
	}
}

gb_internal bool verify_is_proc_modifier_tag(String s) {
	return s == "ghost" || s == "pure" || s == "wrapping" || s == "trusted" || s == "opaque";
}

gb_internal bool verify_is_proc_modifier_prefix(AstFile *f) {
	if (f->curr_token.kind == Token_proc) {
		return true;
	}
	if (f->curr_token.kind == Token_Hash) {
		Token t1 = peek_token_n(f, 0);
		if (t1.kind == Token_Ident && verify_is_proc_modifier_tag(t1.string)) {
			return true;
		}
	}
	return false;
}

gb_internal Ast *verify_try_parse_stmt_directive(AstFile *f, Token hash_token, Token name) {
	if (!verify_file_enabled(f)) {
		return nullptr;
	}
	String tag = name.string;
	if (tag == "assume" || tag == "reveal") {
		Ast *expr = verify_try_parse_hash_directive(f, hash_token, name);
		Ast *stmt = ast_expr_stmt(f, expr);
		expect_semicolon(f);
		return stmt;
	}
	if (verify_is_proc_modifier_tag(tag)) {
		while (verify_token_is_newline_tok(f->curr_token)) {
			advance_token(f);
		}
		Ast *gs = parse_stmt(f);
		verify_attach_proc_modifiers(gs, tag == "ghost", tag == "pure", tag == "wrapping", tag == "trusted", tag == "opaque");
		return gs;
	}
	return nullptr;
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
	allow_token(f, Token_Colon);
	while (verify_token_is_newline_tok(f->curr_token)) {
		advance_token(f);
	}

	Array<Array<Ast *>> triggers = {};
	while (f->curr_token.kind == Token_Hash) {
		Token t1 = peek_token_n(f, 0);
		if (t1.kind != Token_Ident || t1.string != "trigger") {
			break;
		}
		advance_token(f);
		advance_token(f);
		expect_token(f, Token_OpenParen);
		Array<Ast *> grp = {};
		array_init(&grp, permanent_allocator(), 0, 2);
		isize prev_el = f->expr_level;
		f->expr_level = gb_max(prev_el, 0) + 1;
		while (f->curr_token.kind != Token_CloseParen && f->curr_token.kind != Token_EOF) {
			Ast *te = parse_expr(f, false);
			if (te != nullptr) array_add(&grp, te);
			if (!allow_token(f, Token_Comma)) break;
		}
		f->expr_level = prev_el;
		expect_token(f, Token_CloseParen);
		if (triggers.allocator.proc == nullptr) {
			array_init(&triggers, permanent_allocator(), 0, 2);
		}
		if (grp.count > 0) {
			array_add(&triggers, grp);
		}
		if (allow_token(f, Token_Colon)) {
			allow_token(f, Token_Colon);
		}
		while (verify_token_is_newline_tok(f->curr_token)) {
			advance_token(f);
		}
	}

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
		if (i == binders.count - 1 && triggers.count > 0) {
			vn->triggers = triggers;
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
	if (s == "reveal") {
		if (f->curr_token.kind != Token_OpenParen) {
			syntax_error(name, "'#reveal' must be called with parentheses, e.g. #reveal(fn_name)");
			return ast_bad_expr(f, token, name);
		}
		expect_token(f, Token_OpenParen);
		isize prev_expr_level = f->expr_level;
		f->expr_level = gb_max(prev_expr_level, 0) + 1;
		Ast *arg = parse_expr(f, false);
		f->expr_level = prev_expr_level;
		expect_token(f, Token_CloseParen);
		VerifyExprNode *vn = verify_alloc_expr_node(VerifyExpr_Reveal, token);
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
	if (verify_is_proc_modifier_tag(s)) {
		if (verify_is_proc_modifier_prefix(f)) {
			Ast *inner = parse_operand(f, false);
			verify_attach_proc_modifiers(inner, s == "ghost", s == "pure", s == "wrapping", s == "trusted", s == "opaque");
			return inner;
		}
		if (s == "ghost") {
			Ast *arg = parse_expr(f, false);
			VerifyExprNode *vn = verify_alloc_expr_node(VerifyExpr_Ghost, token);
			vn->arg0 = arg;
			Ast *node = verify_make_expr_ast(f, vn);
			verify_set_ast_ghost(node);
			return node;
		}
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

	if (verify_token_is_newline_tok(f->curr_token) && peek_token_n(f, 0).kind == Token_OpenBracket) {
		advance_token(f);
	}
	if (f->curr_token.kind == Token_OpenBracket) {
		dt->clauses = verify_parse_refinement_bracket(f);
	}
	return dt;
}
