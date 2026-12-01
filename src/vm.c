/* The emulator. */
#include "hw.h"
#include "ops.h"
#include <stdlib.h>

/* Static code: each continuation address is preceded by its meta and mask words. */
static const W sc_halt[] = {0, 0, OP_HALT};
static const W sc_catch[] = {1, 0, OP_CATCH_EXIT};
static const W sc_reset[] = {2, 3, OP_RESET_EXIT};
static const W sc_wake[] = {TMPX + 3, ((W)1 << (TMPX + 3)) - 1, OP_WAKE_RESUME};
#define CODE_HALT (sc_halt + 2)
#define CODE_CATCH (sc_catch + 2)
#define CODE_RESET (sc_reset + 2)
#define CODE_WAKE (sc_wake + 2)
#define OFF(c) ((size_t)((char *)(c) - M.cbase))
#define TOKEN(p) ((W)(uintptr_t)(p))

static Pred *p_wakeup, *p_runwake, *p_undef, *p_findall;
static bool is_ctl(uint32_t a, uint32_t n) {
  return (n == 2 && (a == A_comma || a == A_semi || a == A_arrow || a == A_soft)) || (n == 1 && a == A_not);
}

static inline W *env_top(void) {
  W *t = M.E ? M.E + E_Y + META_TRIM(CALL_META(M.CP)) : M.ebase;
  return M.B && M.B->etop > t ? M.B->etop : t;
}
static Choice *push_choice_at(uint32_t kind, uint32_t n, W *etop) {
  char *at = M.B ? (char *)M.B + sizeof(Choice) + M.B->nargs * 8 : M.cbase;
  if (at >= M.cmax) resource_error("choice_stack");
  Choice *c = (Choice *)(void *)at;
  c->prev = M.B; c->E = M.E; c->cp = M.CP; c->H = M.H; c->etop = etop; c->tr = M.tr; c->b0 = M.B0; c->kind = kind; c->nargs = n;
  c->pred = NULL; c->node = NULL; c->alt = NULL; c->fa = M.fadepth;
  M.B = c; M.HB = M.H; return c;
}
Choice *push_choice(uint32_t kind, uint32_t n) { return push_choice_at(kind, n, env_top()); }
void cut_to(size_t off) { M.B = (Choice *)(void *)(M.cbase + off); M.HB = M.B->H; }
static void undo(size_t to) {
  while (M.tr > to) {
    W e = M.TR0[--M.tr]; W *p = PTR(e);
    if (TAG(e) == 0) *p = MK(p, REF); else *p = M.TR0[--M.tr];
  }
}
static W *new_frame(uint32_t n, W *top) {
  if (top + n >= M.emax) resource_error("environment_stack");
  W *e = top; e[E_CE] = TOKEN(M.E); e[E_CP] = TOKEN(M.CP); e[E_SEEN] = 0; return e;
}
static inline bool visible(const Clause *c, uint64_t g) { return c->birth <= g && g < c->death; }

/* Binding an unbound plain variable to a non-variable, the common case. */
static inline void bind_nv(W v, W val) {
  if (TAG(v) == REF) { W *p = PTR(v); *p = val; if (p < M.HB) { if (M.tr >= M.trmax) trail_grow(); M.TR0[M.tr++] = MK(p, 0); } }
  else bind(v, val);
}
static bool type_test(uint32_t k, W a, W b) {
  switch (k) {
    case T_VAR: return IS_VAR(a);
    case T_NONVAR: return !IS_VAR(a);
    case T_ATOM: return TAG(a) == CON;
    case T_INTEGER: return IS_INTEGER(a);
    case T_FLOAT: return IS_FLT(a);
    case T_NUMBER: return IS_NUMBER(a);
    case T_ATOMIC: return IS_ATOMIC(a);
    case T_COMPOUND: return TAG(a) == STR || TAG(a) == LST;
    case T_CALLABLE: return is_callable(a);
    case T_EQ: return compare(a, b) == 0;
    case T_NE: return compare(a, b) != 0;
    case T_LT: return compare(a, b) < 0;
    case T_LE: return compare(a, b) <= 0;
    case T_GT: return compare(a, b) > 0;
    default: return compare(a, b) >= 0;
  }
}
static bool cmp_test(uint32_t k, int c) {
  switch (k) { case T_EQ: return c == 0; case T_NE: return c != 0; case T_LT: return c < 0; case T_LE: return c <= 0; case T_GT: return c == 1; default: return c == 0 || c == 1; }
}
static void do_build(const W *ins, uint32_t dst) {
  size_t n = (size_t)(ins[0] >> 24); W *h = heap(n), d = TOKEN(h); const W *src = ins + 2;
  for (size_t i = 0; i < n; i++) {
    W w = src[i];
    switch (TAG(w)) {
      case CON: case INT: h[i] = w; break;
      case HDR:
        if (IS_FUN(w)) h[i] = w;
        else if (IS_VARI(w)) {
          if (TV_VOID(w)) h[i] = MK(&h[i], REF);
          else {
            W *r = TV_Y(w) ? &M.E[E_Y + TV_REG(w)] : &M.X[TV_REG(w)];
            if (TV_FIRST(w)) { h[i] = MK(&h[i], REF); *r = h[i]; } else h[i] = *r;
          }
        } else { size_t k = BOXN(w); memcpy(h + i, src + i, (k + 1) * 8); i += k; }
        break;
      default: h[i] = w + d;
    }
  }
  M.X[dst] = ins[1] + d;
}

/* Find the innermost active catch frame; returns false when there is none. */
static bool unwind(void) {
  W *e = M.E;
  for (Choice *c = M.B; c; c = c->prev) {
    if (c->kind == K_STOP) break;
    if (c->kind != K_CATCH) continue;
    W *f = (W *)(uintptr_t)c->alt;
    while (e > f) e = (W *)(uintptr_t)e[E_CE];
    if (e != f) continue;
    undo(c->tr); M.H = c->H; M.B = c->prev; M.HB = M.B ? M.B->H : M.hbase; M.E = c->E; M.CP = c->cp; M.wake = 0; M.fadepth = c->fa;
    W catcher = c->a[1], rec = c->a[2];
    size_t t0 = M.tr; W *oldHB = M.HB; M.HB = M.H;        /* trail everything so a failed match can be undone */
    W ball = rec_term(M.ballrec);
    bool ok = unify(ball, catcher); M.HB = oldHB;
    if (ok) { M.X[0] = rec; return true; }
    undo(t0); M.wake = 0; e = M.E;
  }
  return false;
}

static W goal_indicator(Pred *p) { return mkstr("/", 2, ATOM(p->atom), MKINT(p->arity)); }
static W make_goal(Pred *p) {
  if (!p->arity) return ATOM(p->atom);
  if (p->atom == A_dot && p->arity == 2) return mkcons(M.X[0], M.X[1]);
  W *g = heap(p->arity + 1); g[0] = MKFUN(functor(p->atom, p->arity)); memcpy(g + 1, M.X, p->arity * 8); return MK(g, STR);
}

/* Load the arguments of a callable term into X registers.  Control constructs
 * are compiled to an anonymous clause, returned through *start. */
static Pred *load_goal(W g, uint32_t extra, const W **start) {
  W xs[16]; uint32_t n = 0, a; W *p = NULL; size_t steps = 0;
  for (;;) {
    if (++steps == 1u << 18 && !is_acyclic(g)) repr_error("cyclic_term");
    g = deref(g);
    if (IS_VAR(g)) inst_error();
    if (!is_callable(g)) type_error("callable", g);
    if (TAG(g) == STR) { p = term_args(g, &n, &a); if (a == A_colon && n == 2) { g = p[1]; n = 0; continue; } }
    break;
  }
  *start = NULL; memcpy(xs, M.X + 1, extra * 8);
  if (TAG(g) == CON) { a = ATOMI(g); n = 0; } else p = term_args(g, &n, &a);
  if (extra && is_ctl(a, n + extra)) {           /* call(',', A, B) and friends */
    W *q = heap(n + extra + 1); q[0] = MKFUN(functor(a, n + extra));
    if (n) memcpy(q + 1, p, n * 8);
    memcpy(q + 1 + n, xs, extra * 8); M.X[0] = MK(q, STR); return load_goal(M.X[0], 0, start);
  }
  if (extra && n + extra > MAXX - 110) resource_error("predicate_arity");
  if (!extra && is_ctl(a, n)) {
    if (!body_ok(g)) { while (TAG(g) == STR && *PTR(g) == MKFUN(functor(A_not, 1)) && !body_ok(g)) g = deref(PTR(g)[1]); type_error("callable", g); }
    W list; uint32_t nv; Clause *c = compile_goal(g, &list, &nv);
    if (list) { if (nv == 1 && TAG(list) == STR && FARITY(*PTR(list)) > 200) M.X[0] = list; else memcpy(M.X, PTR(list) + 1, nv * 8); }
    c->birth = 0; clause_discard(c); *start = c->code; return c->pred;
  }
  if (n > MAXX - 110) resource_error("predicate_arity");
  if (n) memcpy(M.X, p, n * 8);
  memcpy(M.X + n, xs, extra * 8);
  return pred_get(TAG(g) == LST && !extra ? FUNI(F_dot) : functor(a, n + extra));
}
static inline bool next_match(Pred *p, Node **n, const W *k, uint64_t g) {
  Node *x = *n; while (x && (!visible(x->c, g) || !key_match(p, x->c, k))) x = x->next;
  *n = x; return x != NULL;
}

/* Runs from M.X[0], called with `extra` more arguments, until success or failure. */
static __attribute__((noinline)) int vm_loop(void) {
  const W *P; Pred *pr; W *S = NULL; bool wr = false; uint32_t extra = 0; const W *start;

call_x:
  if (M.X[0] == 0) return 2;
  pr = load_goal(M.X[0], extra, &start);
  if (start) { M.B0 = OFF(M.B); P = start; goto run; }

call_pred:
  if (M.H >= M.hlim || M.signal) {
    uint32_t n = pr->arity;
    if (M.signal) { M.signal = false; throw_term(mkatom("$interrupt")); }
    if (M.erased_clauses > M.erase_trigger) clause_sweep();
    if (M.H >= M.hgc || M.gc_stress) gc_run(n); else M.hlim = M.hgc;
  }
  if (M.wake) {
    W g = make_goal(pr); M.X[0] = M.wake; M.X[1] = g; M.wake = 0; pr = p_wakeup;
  }
  M.inferences++; pr->calls++;
  M.B0 = OFF(M.B);
  switch (pr->kind) {
    case PK_USER: {
      W k[NKEYS]; Node *n; uint64_t g = M.gen;
      if (pr->keymask <= 1 && pr->nlive + pr->nerased <= 8) { k[0] = pr->keymask ? call_key(M.X[0]) : 0; k[1] = k[2] = k[3] = 0; n = pr->first; }
      else n = pred_candidates(pr, M.X, k);
      if (!next_match(pr, &n, k, g)) goto fail;
      Node *m = n->next;
      if (next_match(pr, &m, k, g)) {
        Choice *c = push_choice(K_CLAUSES, pr->arity); c->pred = pr; c->node = m; c->gen = g; memcpy(c->a, M.X, pr->arity * 8);
      }
      P = n->c->code; goto run;
    }
    case PK_C:
      M.cur = pr; tmp_reset();
      if (!pr->fn(M.X)) { M.cur = NULL; goto fail; }
      M.cur = NULL;
      if (M.halted) return 3;
      goto proceed;
    case PK_SPECIAL: goto special;
    default:
      if (pr->flags & PF_DYNAMIC) goto fail;
      { W g = make_goal(pr); M.X[1] = g; M.X[0] = goal_indicator(pr); pr = p_undef; if (pr->kind != PK_USER) { fputs("hornwright: library not loaded\n", stderr); return 2; } goto call_pred; }
  }

proceed:
  if (M.wake) { M.X[0] = M.wake; M.wake = 0; pr = p_runwake; goto call_pred; }
  P = M.CP; goto run;

special:
  switch (pr->special) {
    case SP_CALL: extra = pr->arity - 1; goto call_x;
    case SP_CATCH: {
      Choice *c = push_choice(K_CATCH, 3); memcpy(c->a, M.X, 24);
      W *f = new_frame(E_Y + 1, env_top()); f[E_Y] = LEVEL(OFF(c)); M.E = f; M.CP = CODE_CATCH; c->alt = f; extra = 0; goto call_x;
    }
    case SP_CLAUSE: case SP_RETRACT: {
      W h = deref(M.X[0]); uint32_t n, a; W *p = NULL, k[NKEYS];
      if (TAG(h) == CON) { n = 0; a = ATOMI(h); } else p = term_args(h, &n, &a);
      Pred *q = pred_find(TAG(h) == LST ? FUNI(F_dot) : functor(a, n)); if (!q || q->kind != PK_USER) goto fail;
      Node *nd = pred_candidates(q, p, k); 
      Choice *c = push_choice(K_ITER, pr->arity); memcpy(c->a, M.X, pr->arity * 8);
      c->pred = q; c->node = nd; c->gen = M.gen; c->alt = pr->special == SP_RETRACT ? sc_halt : NULL;
      goto iter;
    }
    case SP_RESET: {                             /* reset(Goal, Ball, Cont) */
      W *f = new_frame(E_Y + 2, env_top()); f[E_Y] = M.X[1]; f[E_Y + 1] = M.X[2]; M.E = f; M.CP = CODE_RESET; extra = 0; goto call_x;
    }
    case SP_SHIFT: {                             /* capture frames up to the nearest reset */
      W list = NIL; W *E = M.E; const W *cp = M.CP; W ball = M.X[0];
      while (E && cp != CODE_RESET) {
        Clause *cl = clause_of_cp(cp); if (cl) cl->pinned = 1;
        if (cl && cl->pred == p_findall) { M.cur = pr; permission_error("capture", "findall", ball); }   /* its results cannot be resumed */
        uint32_t t = META_TRIM(CALL_META(cp)); W mask = cp[-1]; W *y = heap(t + 1); y[0] = MKFUN(functor(atom("y"), t));
        for (uint32_t i = 0; i < t; i++) {
          bool live = mask & EXTMASK ? (cp[-1 + (int64_t)(mask & ~EXTMASK) + i / 64] >> (i % 64)) & 1 : (mask >> i) & 1;
          y[i + 1] = live ? E[E_Y + i] : MKINT(0);
          if (TAG(y[i + 1]) == HDR) y[i + 1] = mkatom("$level");
        }
        list = mkcons(mkstr("$cont", 2, MKINT((int64_t)(intptr_t)cp), t ? MK(y, STR) : ATOM(atom("y"))), list);
        cp = (const W *)(uintptr_t)E[E_CP]; E = (W *)(uintptr_t)E[E_CE];
      }
      if (!E) { M.cur = pr; existence_error("reset", ball); }
      W rb = E[E_Y], rc = E[E_Y + 1]; M.CP = (const W *)(uintptr_t)E[E_CP]; M.E = (W *)(uintptr_t)E[E_CE];
      if (!unify(rb, ball) || !unify(rc, mkstr("call_continuation", 1, list))) goto fail;
      goto proceed;
    }
    case SP_CALLCONT: {
      W l = deref(M.X[0]); size_t lev = OFF(M.B);
      while (TAG(l) == LST) {                    /* outermost frame first */
        W c = deref(PTR(l)[0]); uint32_t n, a; W *p = term_args(c, &n, &a); const W *cp = (const W *)(intptr_t)INTV(deref(p[0]));
        W y = deref(p[1]); uint32_t t = 0; W *ya = TAG(y) == STR ? term_args(y, &t, &a) : NULL;
        W *f = new_frame(E_Y + t, env_top());
        for (uint32_t i = 0; i < t; i++) { f[E_Y + i] = ya[i]; if (ya[i] == mkatom("$level")) f[E_Y + i] = LEVEL(lev); }
        if (cp == CODE_CATCH) f[E_Y] = LEVEL(0);
        M.E = f; M.CP = cp; l = deref(PTR(l)[1]);
      }
      goto proceed;
    }
  }
  goto fail;

iter: {
    Choice *c = M.B; W k[NKEYS]; memcpy(M.X, c->a, c->nargs * 8);
    W h = deref(M.X[0]); uint32_t n = 0, a; W *p = TAG(h) == CON ? NULL : term_args(h, &n, &a);
    bool retract = c->alt != NULL; Pred *q = c->pred; uint64_t g = c->gen;
    compute_keys(q, p, k);
    Node *nd = c->node;
    if (!next_match(q, &nd, k, g)) goto fail_pop;
    Node *m = nd->next; bool more = next_match(q, &m, k, g); c->node = m;
    if (retract && !(nd->c->death == ALIVE_FOREVER)) { if (more) goto iter; goto fail_pop; }
    if (!more) { M.B = c->prev; M.HB = M.B->H; }
    W t = rec_term(nd->c->rec); W *ta = PTR(t) + 1; Clause *cl = nd->c;
    if (!unify(M.X[0], ta[0]) || !unify(M.X[1], ta[1])) goto fail;
    if (retract) clause_erase(cl);
    goto proceed;
  }

fail_pop:
  M.B = M.B->prev; M.HB = M.B->H;
fail: {
    Choice *c = M.B; M.wake = 0;
    undo(c->tr); M.H = c->H; M.E = c->E; M.CP = c->cp; M.HB = c->H;
    switch (c->kind) {
      case K_CLAUSES: {
        pr = c->pred; memcpy(M.X, c->a, c->nargs * 8); W k[NKEYS]; compute_keys(pr, M.X, k); pr->redos++;
        Node *n = c->node, *m = n->next; M.B0 = OFF(c->prev);
        if (next_match(pr, &m, k, c->gen)) c->node = m; else { M.B = c->prev; M.HB = M.B->H; }
        P = n->c->code; goto run;
      }
      case K_OR: P = c->alt; goto run;
      case K_ITER: goto iter;
      case K_CATCH: case K_DEAD: goto fail_pop;
      case K_STOP: return 0;
      default: return 0;
    }
  }

run:
  for (;;) {
    W I = *P++;
    switch (I & 0xFF) {
      case OP_NOP: break;
      case OP_GET_VAR_X: M.X[IA(I)] = M.X[IB(I)]; break;
      case OP_GET_VAR_Y: M.E[E_Y + IA(I)] = M.X[IB(I)]; break;
      case OP_GET_VAL_X: if (!unify(M.X[IA(I)], M.X[IB(I)])) goto fail; break;
      case OP_GET_VAL_Y: if (!unify(M.E[E_Y + IA(I)], M.X[IB(I)])) goto fail; break;
      case OP_GET_CONST: {
        W w = deref(M.X[IA(I)]), c = *P++;
        if (w == c) break;
        if (!IS_VAR(w)) goto fail;
        bind_nv(w, c); break;
      }
      case OP_GET_LIST: {
        W w = deref(M.X[IA(I)]);
        if (TAG(w) == LST) { S = PTR(w); wr = false; }
        else if (IS_VAR(w)) { S = M.H; M.H += 2; S[0] = S[1] = NIL; wr = true; if (M.occurs_check) { S[0] = MK(S, REF); S[1] = MK(S + 1, REF); wr = false; } bind_nv(w, MK(S, LST)); }
        else goto fail;
        break;
      }
      case OP_GET_STR: {
        W w = deref(M.X[IA(I)]), f = *P++;
        if (TAG(w) == STR) { if (*PTR(w) != f) goto fail; S = PTR(w) + 1; wr = false; }
        else if (IS_VAR(w)) {
          uint32_t n = FARITY(f); W *h = heap(n + 1); h[0] = f; S = h + 1; wr = true;
          if (M.occurs_check) wr = false;
          for (uint32_t i = 0; i < n; i++) S[i] = MK(&S[i], REF);
          bind_nv(w, MK(h, STR));
        } else goto fail;
        break;
      }
      case OP_UNI_VAR_X: if (wr) { *S = MK(S, REF); } M.X[IA(I)] = TAG(*S) == ATT ? MK(S, REF) : *S; S++; break;
      case OP_UNI_VAR_Y: if (wr) { *S = MK(S, REF); } M.E[E_Y + IA(I)] = TAG(*S) == ATT ? MK(S, REF) : *S; S++; break;
      case OP_UNI_VAL_X: if (wr) *S++ = M.X[IA(I)]; else if (!unify(M.X[IA(I)], MK(S, REF))) goto fail; else S++; break;
      case OP_UNI_VAL_Y: if (wr) *S++ = M.E[E_Y + IA(I)]; else if (!unify(M.E[E_Y + IA(I)], MK(S, REF))) goto fail; else S++; break;
      case OP_UNI_CONST: {
        W c = *P++;
        if (wr) { *S++ = c; break; }
        W w = deref(*S++);
        if (w == c) break;
        if (!IS_VAR(w)) goto fail;
        bind_nv(w, c); break;
      }
      case OP_UNI_VOID: if (wr) *S = MK(S, REF); S++; break;
      case OP_PUT_VAR_X: { W *h = M.H++; *h = MK(h, REF); M.X[IA(I)] = M.X[IB(I)] = *h; break; }
      case OP_PUT_VAR_Y: { W *h = M.H++; *h = MK(h, REF); M.E[E_Y + IA(I)] = M.X[IB(I)] = *h; break; }
      case OP_PUT_VAL_Y: M.X[IB(I)] = M.E[E_Y + IA(I)]; break;
      case OP_PUT_CONST: M.X[IA(I)] = *P++; break;
      case OP_BUILD: do_build(P - 1, IA(I)); P += 1 + (I >> 24); break;
      case OP_ALLOCATE: M.E = new_frame(E_Y + IA(I), env_top()); break;
      case OP_DEALLOCATE: M.CP = (const W *)(uintptr_t)M.E[E_CP]; M.E = (W *)(uintptr_t)M.E[E_CE]; break;
      case OP_CALL: pr = (Pred *)(uintptr_t)*P; M.CP = P + 3; goto call_pred;
      case OP_EXECUTE: pr = (Pred *)(uintptr_t)*P; goto call_pred;
      case OP_PROCEED: goto proceed;
      case OP_FAIL: goto fail;
      case OP_GET_LEVEL: M.E[E_Y + IA(I)] = LEVEL(IB(I) ? OFF(M.B) : M.B0); break;
      case OP_CUT_Y: cut_to(BOXN(M.E[E_Y + IA(I)])); break;
      case OP_NECK_CUT: cut_to(M.B0); break;
      case OP_SOFTCUT: {
        size_t lev = BOXN(M.E[E_Y + IA(I)]); Choice *c = M.B;
        while (OFF(c->prev) != lev) c = c->prev;
        if (c == M.B) { M.B = c->prev; M.HB = M.B->H; } else { c->kind = K_DEAD; c->nargs = 0; }
        break;
      }
      case OP_TRY_OR: {
        const W *alt = P + (int64_t)*P; const W *cp = M.CP; P++;
        W *top = M.E + E_Y + IA(I); if (M.B->etop > top) top = M.B->etop;
        Choice *c = push_choice_at(K_OR, 0, top); c->cp = alt + 3; c->alt = alt; M.CP = cp; break;
      }
      case OP_TRUST_OR: P += 2; M.B = M.B->prev; M.HB = M.B->H; break;
      case OP_JUMP: P += (int64_t)*P; break;
      case OP_WAKE: {
        const W *after = P + 3;
        if (M.wake) {
          W mask = *P; bool env = IA(I) != 0; W *top = env ? M.E + E_Y + IA(I) - 1 : env_top();
          if (M.B->etop > top) top = M.B->etop;
          clause_of_cp(after)->pinned = 1;
          if (env) M.CP = after;
          W *f = new_frame(E_Y + TMPX + 3, top); W *y = f + E_Y;
          for (int i = 0; i < TMPX; i++) y[i] = (mask >> i) & 1 ? M.X[i] : MKINT(0);
          y[TMPX] = LEVEL(M.B0); y[TMPX + 1] = MKINT((int64_t)(intptr_t)after); y[TMPX + 2] = MKINT(0);
          M.E = f; M.CP = CODE_WAKE; M.X[0] = M.wake; M.wake = 0; pr = p_runwake; goto call_pred;
        }
        P = after; break;
      }
      case OP_WAKE_RESUME: {
        W *y = M.E + E_Y; for (int i = 0; i < TMPX; i++) M.X[i] = y[i];
        M.B0 = BOXN(y[TMPX]); P = (const W *)(intptr_t)INTV(y[TMPX + 1]);
        M.CP = (const W *)(uintptr_t)M.E[E_CP]; M.E = (W *)(uintptr_t)M.E[E_CE]; break;
      }
      case OP_AR2: {
        W a = deref(M.X[IB(I)]), b = IC(I) == 0xFFFF ? *P++ : deref(M.X[IC(I)]); uint32_t op = ID(I);
        if (TAG(a) == INT && TAG(b) == INT && op <= 2) {
          int64_t z = op == 1 ? INTV(a) + INTV(b) : INTV(a) - INTV(b);
          if (FITS_SMALL(z)) { M.X[IA(I)] = MKINT(z); break; }
        }
        tmp_reset(); a = eval(a); b = eval(b); M.X[IA(I)] = arith2(op, a, b); break;
      }
      case OP_AR1: tmp_reset(); M.X[IA(I)] = arith1(IC(I), eval(M.X[IB(I)])); break;
      case OP_AREVAL: { W a = deref(M.X[IB(I)]); if (TAG(a) != INT) { tmp_reset(); a = eval(a); } M.X[IA(I)] = a; break; }
      case OP_CMP: {
        const W *lab = P++; bool imm = IB(I) == 0xFFFF; W a = deref(M.X[IA(I)]), b = imm ? *P++ : deref(M.X[IB(I)]); int c;
        if (TAG(a) == INT && TAG(b) == INT) c = (int64_t)a < (int64_t)b ? -1 : (int64_t)a > (int64_t)b;
        else { tmp_reset(); a = eval(a); b = eval(b); c = num_cmp(a, b); }
        if (!cmp_test(IC(I), c)) { if (!*lab) goto fail; P = lab + (int64_t)*lab; }
        break;
      }
      case OP_TEST: {
        const W *lab = P++; if (IC(I) >= T_EQ) tmp_reset();
        bool r = type_test(IC(I), deref(M.X[IA(I)]), IC(I) >= T_EQ ? deref(M.X[IB(I)]) : 0);
        if (!r) { if (!*lab) goto fail; P = lab + (int64_t)*lab; }
        break;
      }
      case OP_HALT: return 1;
      case OP_CATCH_EXIT: {
        size_t off = BOXN(M.E[E_Y]); if (OFF(M.B) == off && off) { M.B = M.B->prev; M.HB = M.B->H; }
        M.CP = (const W *)(uintptr_t)M.E[E_CP]; M.E = (W *)(uintptr_t)M.E[E_CE]; goto proceed;
      }
      case OP_RESET_EXIT: {
        W rc = M.E[E_Y + 1]; M.CP = (const W *)(uintptr_t)M.E[E_CP]; M.E = (W *)(uintptr_t)M.E[E_CE];
        if (!unify(rc, MKINT(0))) goto fail;
        goto proceed;
      }
      default: fprintf(stderr, "hornwright: bad instruction\n"); abort();
    }
  }
}

/* Errors longjmp here; the loop restarts with the recovery goal of the catching frame. */
int vm_run(W goal) {
  if (!p_wakeup) {
    p_wakeup = pred_get(functor(atom("$wakeup"), 2)); p_runwake = pred_get(functor(atom("$run_wake"), 1)); p_undef = pred_get(functor(atom("$undefined"), 2)); p_findall = pred_get(functor(atom("$findall"), 4));
  }
  M.E = NULL; M.CP = CODE_HALT; M.B = NULL; M.B0 = 0; M.tr = 0; M.wake = 0;
  push_choice(K_STOP, 0); M.B0 = OFF(M.B); M.fadepth = 0; M.X[0] = goal;
  if (setjmp(M.err)) { tmp_reset(); M.cur = NULL; if (!unwind()) return 2; }
  return vm_loop();
}
