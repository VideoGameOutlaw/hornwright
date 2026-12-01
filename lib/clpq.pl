:- module(clpq, []).
% CLP(Q): linear constraints over exact rationals.  General simplex with
% bounds (Dutertre and de Moura): every linear form gets a slack variable, the
% tableau expresses basic variables over nonbasic ones, and strict bounds use
% pairs q(A, B) meaning A + B*epsilon.
% State: st(Bounds, Rows, Values, Vars, Forms, Diseqs) in a backtrackable global.
'$q_get'(S) :- ( catch(b_getval('$clpq', S0), _, fail), S0 \== [] -> S = S0 ; S = st(t, t, t, t, t, []) ).
'$q_put'(S) :- b_setval('$clpq', S).
'$q_next'(N) :- ( catch(b_getval('$clpq_n', N0), _, fail), integer(N0) -> N = N0 ; N = 1 ), N1 is N + 1, b_setval('$clpq_n', N1).
'$q_id'(X, I) :- ( get_attr(X, clpq, I0) -> I = I0 ; '$q_next'(I), put_attr(X, clpq, I), '$q_get'(st(B, R, V, Vs, F, D)), put_assoc(I, V, q(0, 0), V1), put_assoc(I, Vs, X, Vs1), '$q_put'(st(B, R, V1, Vs1, F, D)) ).
% linear expressions: l(Constant, [Id*Coef, ...]) sorted by Id
'$q_lin'(X, l(0, [I*1])) :- var(X), !, '$q_id'(X, I).
'$q_lin'(X, l(R, [])) :- number(X), !, ( rational(X) -> R = X ; R is rational(X) ).
'$q_lin'(A + B, L) :- !, '$q_lin'(A, X), '$q_lin'(B, Y), '$q_add'(X, 1, Y, L).
'$q_lin'(A - B, L) :- !, '$q_lin'(A, X), '$q_lin'(B, Y), '$q_add'(X, -1, Y, L).
'$q_lin'(-A, L) :- !, '$q_lin'(A, X), '$q_scale'(X, -1, L).
'$q_lin'(+A, L) :- !, '$q_lin'(A, L).
'$q_lin'(A * B, L) :- !, '$q_lin'(A, X), '$q_lin'(B, Y), ( X = l(K, []) -> '$q_scale'(Y, K, L) ; Y = l(K, []) -> '$q_scale'(X, K, L) ; throw(error(type_error(linear_expression, A * B), clpq)) ).
'$q_lin'(A / B, L) :- !, '$q_lin'(A, X), '$q_lin'(B, Y), ( Y = l(K, []), K =\= 0 -> K1 is 1 rdiv K, '$q_scale'(X, K1, L) ; throw(error(type_error(linear_expression, A / B), clpq)) ).
'$q_lin'(E, _) :- throw(error(type_error(linear_expression, E), clpq)).
'$q_scale'(l(C, Ts), K, l(D, Us)) :- D is C * K, ( K =:= 0 -> Us = [] ; '$q_mul'(Ts, K, Us) ).
'$q_mul'([], _, []).
'$q_mul'([I*A|T], K, [I*B|U]) :- B is A * K, '$q_mul'(T, K, U).
'$q_add'(l(A, Xs), K, l(B, Ys), l(C, Zs)) :- C is A + K * B, '$q_merge'(Xs, K, Ys, Zs).
'$q_merge'([], K, Ys, Zs) :- !, '$q_mul'(Ys, K, Zs).
'$q_merge'(Xs, _, [], Xs) :- !.
'$q_merge'([I*A|Xs], K, [J*B|Ys], Zs) :- ( I < J -> Zs = [I*A|Zs1], '$q_merge'(Xs, K, [J*B|Ys], Zs1) ; I > J -> C is K * B, Zs = [J*C|Zs1], '$q_merge'([I*A|Xs], K, Ys, Zs1) ; C is A + K * B, ( C =:= 0 -> Zs = Zs1 ; Zs = [I*C|Zs1] ), '$q_merge'(Xs, K, Ys, Zs1) ).
{C} :- '$q_post'(C), '$q_settle'.
'$q_post'(C) :- var(C), !, throw(error(instantiation_error, {}/1)).
'$q_post'((A, B)) :- !, '$q_post'(A), '$q_post'(B).
'$q_post'((A ; B)) :- !, ( '$q_post'(A) ; '$q_post'(B) ).
'$q_post'(A = B) :- !, '$q_rel'(A - B, eq).
'$q_post'(A =:= B) :- !, '$q_rel'(A - B, eq).
'$q_post'(A =< B) :- !, '$q_rel'(A - B, le).
'$q_post'(A >= B) :- !, '$q_rel'(B - A, le).
'$q_post'(A < B) :- !, '$q_rel'(A - B, lt).
'$q_post'(A > B) :- !, '$q_rel'(B - A, lt).
'$q_post'(A =\= B) :- !, '$q_rel'(A - B, ne).
'$q_post'(C) :- throw(error(type_error(clpq_constraint, C), {}/1)).
'$q_rel'(E, Op) :- '$q_lin'(E, l(C, Ts)), ( Ts == [] -> '$q_const'(Op, C) ; '$q_form'(Ts, S, K), V is -C * K, ( K > 0 -> Op1 = Op ; '$q_flip'(Op, Op1) ), '$q_bound'(Op1, S, V) ).
'$q_const'(eq, C) :- C =:= 0.
'$q_const'(le, C) :- C =< 0.
'$q_const'(lt, C) :- C < 0.
'$q_const'(ne, C) :- C =\= 0.
'$q_flip'(eq, eq).
'$q_flip'(ne, ne).
'$q_flip'(le, ge).
'$q_flip'(lt, gt).
% the variable standing for a linear form, scaled so its first coefficient is 1
'$q_form'([I*A], I, K) :- !, K is 1 rdiv A.
'$q_form'([I*A|T], S, K) :- K is 1 rdiv A, '$q_mul'([I*A|T], K, Form), '$q_get'(st(_, R0, _, _, F0, _)),
    ( get_assoc(Form, F0, S0) -> S = S0
    ; '$q_next'(S), '$q_subst'(Form, R0, Row), '$q_get'(st(B, R, V, Vs, F, D)), '$q_value'(Row, V, q(0, 0), Val), put_assoc(S, R, Row, R1), put_assoc(S, V, Val, V1), put_assoc(Form, F, S, F1), '$q_put'(st(B, R1, V1, Vs, F1, D)) ).
'$q_subst'([], _, []).
'$q_subst'([I*A|T], R, Row) :- '$q_subst'(T, R, Row0), ( get_assoc(I, R, RI) -> '$q_merge'(Row0, A, RI, Row) ; '$q_merge'(Row0, A, [I*1], Row) ).
'$q_value'([], _, V, V).
'$q_value'([I*A|T], Vals, q(X, Y), V) :- get_assoc(I, Vals, q(P, Q)), X1 is X + A * P, Y1 is Y + A * Q, '$q_value'(T, Vals, q(X1, Y1), V).
'$q_cmp'(q(A, B), q(C, D), O) :- ( A < C -> O = (<) ; A > C -> O = (>) ; B < D -> O = (<) ; B > D -> O = (>) ; O = (=) ).
'$q_bound'(eq, S, V) :- '$q_upper'(S, q(V, 0)), '$q_lower'(S, q(V, 0)), '$q_check'.
'$q_bound'(le, S, V) :- '$q_upper'(S, q(V, 0)), '$q_check'.
'$q_bound'(lt, S, V) :- '$q_upper'(S, q(V, -1)), '$q_check'.
'$q_bound'(ge, S, V) :- '$q_lower'(S, q(V, 0)), '$q_check'.
'$q_bound'(gt, S, V) :- '$q_lower'(S, q(V, 1)), '$q_check'.
'$q_bound'(ne, S, V) :- '$q_get'(st(B, R, Vl, Vs, F, D)), '$q_put'(st(B, R, Vl, Vs, F, [S-V|D])).
'$q_bounds'(S, B, L, U) :- ( get_assoc(S, B, b(L0, U0)) -> L = L0, U = U0 ; L = none, U = none ).
'$q_upper'(S, C) :- '$q_get'(st(B, R, V, Vs, F, D)), '$q_bounds'(S, B, L, U),
    ( U \== none, '$q_cmp'(C, U, O), O \== (<) -> true
    ; ( L == none -> true ; '$q_cmp'(C, L, O2), O2 \== (<) ), put_assoc(S, B, b(L, C), B1), '$q_put'(st(B1, R, V, Vs, F, D)),
      ( get_assoc(S, R, _) -> true ; get_assoc(S, V, X), '$q_cmp'(X, C, >) -> '$q_update'(S, C) ; true ) ).
'$q_lower'(S, C) :- '$q_get'(st(B, R, V, Vs, F, D)), '$q_bounds'(S, B, L, U),
    ( L \== none, '$q_cmp'(C, L, O), O \== (>) -> true
    ; ( U == none -> true ; '$q_cmp'(C, U, O2), O2 \== (>) ), put_assoc(S, B, b(C, U), B1), '$q_put'(st(B1, R, V, Vs, F, D)),
      ( get_assoc(S, R, _) -> true ; get_assoc(S, V, X), '$q_cmp'(X, C, <) -> '$q_update'(S, C) ; true ) ).
% move nonbasic variable S to value C, adjusting every basic variable
'$q_update'(S, q(A, E)) :- '$q_get'(st(B, R, V, Vs, F, D)), get_assoc(S, V, q(A0, E0)), DA is A - A0, DE is E - E0, put_assoc(S, V, q(A, E), V1), assoc_to_list(R, Rows), '$q_shift'(Rows, S, DA, DE, V1, V2), '$q_put'(st(B, R, V2, Vs, F, D)).
'$q_shift'([], _, _, _, V, V).
'$q_shift'([X-Row|Rows], S, DA, DE, V0, V) :- ( memberchk(S*K, Row) -> get_assoc(X, V0, q(A, E)), A1 is A + K * DA, E1 is E + K * DE, put_assoc(X, V0, q(A1, E1), V1) ; V1 = V0 ), '$q_shift'(Rows, S, DA, DE, V1, V).
'$q_check' :- '$q_get'(st(B, R, V, _, _, _)), assoc_to_list(R, Rows), ( '$q_violated'(Rows, B, V, X, Row, Dir, C) -> '$q_entering'(Row, B, V, Dir, Y), '$q_pivot'(X, Y, C), '$q_check' ; true ).
'$q_violated'([X-Row|Rows], B, V, X1, Row1, Dir, C) :- '$q_bounds'(X, B, L, U), get_assoc(X, V, Val),
    ( L \== none, '$q_cmp'(Val, L, <) -> X1 = X, Row1 = Row, Dir = up, C = L ; U \== none, '$q_cmp'(Val, U, >) -> X1 = X, Row1 = Row, Dir = down, C = U ; '$q_violated'(Rows, B, V, X1, Row1, Dir, C) ).
'$q_entering'([Y*K|T], B, V, Dir, Y1) :- ( ( Dir == up -> S is sign(K) ; S is -sign(K) ), '$q_movable'(Y, S, B, V) -> Y1 = Y ; '$q_entering'(T, B, V, Dir, Y1) ).
'$q_movable'(Y, S, B, V) :- '$q_bounds'(Y, B, L, U), get_assoc(Y, V, X), ( S > 0 -> ( U == none -> true ; '$q_cmp'(X, U, <) ) ; ( L == none -> true ; '$q_cmp'(X, L, >) ) ).
% X leaves the basis with value C, Y enters
'$q_pivot'(X, Y, q(CA, CE)) :- '$q_get'(st(B, R, V, Vs, F, D)), get_assoc(X, R, Row), get_assoc(X, V, q(A0, E0)), '$q_take'(Row, Y, K, Rest), TA is (CA - A0) rdiv K, TE is (CE - E0) rdiv K, IK is 1 rdiv K, NK is -IK,
    '$q_mul'(Rest, NK, Rest1), '$q_merge'(Rest1, IK, [X*1], RowY),
    put_assoc(X, V, q(CA, CE), V1), get_assoc(Y, V1, q(YA, YE)), YA1 is YA + TA, YE1 is YE + TE, put_assoc(Y, V1, q(YA1, YE1), V2),
    assoc_to_list(R, Rows), '$q_elim'(Rows, X, Y, RowY, TA, TE, V2, V3, Rows1), list_to_assoc([Y-RowY|Rows1], R1), '$q_put'(st(B, R1, V3, Vs, F, D)).
'$q_take'([I*K|T], Y, K1, R) :- ( I =:= Y -> K1 = K, R = T ; R = [I*K|R1], '$q_take'(T, Y, K1, R1) ).
'$q_elim'([], _, _, _, _, _, V, V, []).
'$q_elim'([Z-Row|Rows], X, Y, RowY, TA, TE, V0, V, Out) :-
    ( Z =:= X -> Out = Out1, V1 = V0
    ; memberchk(Y*K, Row) -> '$q_take'(Row, Y, K, Rest), '$q_merge'(Rest, K, RowY, Row1), get_assoc(Z, V0, q(A, E)), A1 is A + K * TA, E1 is E + K * TE, put_assoc(Z, V0, q(A1, E1), V1), Out = [Z-Row1|Out1]
    ; Out = [Z-Row|Out1], V1 = V0 ), '$q_elim'(Rows, X, Y, RowY, TA, TE, V1, V, Out1).
% after posting: check disequations and bind variables with a single value
'$q_settle' :- '$q_get'(st(_, _, _, _, _, D)), '$q_diseqs'(D), '$q_bind_fixed'.
'$q_diseqs'([]).
'$q_diseqs'([S-C|D]) :- '$q_get'(st(_, _, V, _, _, _)), get_assoc(S, V, q(A, E)), ( ( A =\= C ; E =\= 0 ) -> true ; '$q_can_move'(S, C) ), '$q_diseqs'(D).
'$q_can_move'(S, C) :- ( '$q_opt'([S*1], max, R) -> ( R = q(A, _), A > C -> true ; '$q_can_drop'(S, C) ) ; true ).
'$q_can_drop'(S, C) :- ( '$q_opt'([S*1], min, q(A, _)) -> A < C ; true ).
'$q_bind_fixed' :- '$q_get'(st(B, R, V, Vs, _, _)), assoc_to_list(Vs, L), '$q_fixed'(L, B, R, V, Fs), '$q_bind'(Fs).
'$q_fixed'([], _, _, _, []).
'$q_fixed'([I-X|L], B, R, V, Fs) :- ( var(X), '$q_is_fixed'(I, B, R) -> get_assoc(I, V, q(A, _)), Fs = [X=A|Fs1] ; Fs = Fs1 ), '$q_fixed'(L, B, R, V, Fs1).
'$q_is_fixed'(I, B, R) :- '$q_bounds'(I, B, Lo, Hi), ( Lo \== none, Lo == Hi -> true ; get_assoc(I, R, Row), '$q_all_fixed'(Row, B) ).
'$q_all_fixed'([], _).
'$q_all_fixed'([I*_|T], B) :- '$q_bounds'(I, B, Lo, Hi), Lo \== none, Lo == Hi, '$q_all_fixed'(T, B).
'$q_bind'([]).
'$q_bind'([X=A|T]) :- ( var(X) -> X = A ; X =:= A ), '$q_bind'(T).
attr_unify_hook(clpq, I, Y) :- ( number(Y) -> ( rational(Y) -> V = Y ; V is rational(Y) ), '$q_bound'(eq, I, V), '$q_settle' ; attvar(Y), get_attr(Y, clpq, J) -> ( I =:= J -> true ; ( I < J -> Ts = [I*1, J*(-1)] ; Ts = [J*1, I*(-1)] ), '$q_form'(Ts, S, _), '$q_bound'(eq, S, 0), '$q_settle' ) ; var(Y) -> put_attr(Y, clpq, I) ; throw(error(type_error(rational, Y), clpq)) ).
% optimise a linear form over the current constraints; fails when unbounded
'$q_opt'(Form, Dir, Val) :- '$q_get'(S0), ( Dir == max -> F = Form ; '$q_mul'(Form, -1, F) ), ( '$q_climb'(F, Val0) -> R = yes(Val0) ; R = no ), '$q_put'(S0), R = yes(q(A, E)), ( Dir == max -> Val = q(A, E) ; A1 is -A, E1 is -E, Val = q(A1, E1) ).
'$q_climb'(F, Val) :- '$q_get'(st(B, R, V, _, _, _)), '$q_subst'(F, R, Row),
    ( '$q_improving'(Row, B, V, Y, S) -> '$q_ratio'(Y, S, B, R, V, Best), ( Best = none -> fail ; Best = own(C) -> '$q_update'(Y, C) ; Best = row(_, X, C) -> '$q_pivot'(X, Y, C) ), '$q_climb'(F, Val) ; '$q_value'(Row, V, q(0, 0), Val) ).
'$q_improving'([Y*K|T], B, V, Y1, S1) :- S is sign(K), ( '$q_movable'(Y, S, B, V) -> Y1 = Y, S1 = S ; '$q_improving'(T, B, V, Y1, S1) ).
'$q_ratio'(Y, S, B, R, V, Best) :- '$q_bounds'(Y, B, L, U), ( S > 0 -> Lim = U ; Lim = L ), get_assoc(Y, V, X),
    ( Lim == none -> B0 = none, G0 = inf ; '$q_gap'(X, Lim, 1, G0), B0 = own(Lim) ), assoc_to_list(R, Rows), '$q_ratios'(Rows, Y, S, B, V, G0, B0, Best).
% step length that brings a value to a limit; both components scaled by 1/K
'$q_gap'(q(A, E), q(C, F), K, q(GA, GE)) :- ( '$q_cmp'(q(C, F), q(A, E), <) -> GA is (A - C) rdiv K, GE is (E - F) rdiv K ; GA is (C - A) rdiv K, GE is (F - E) rdiv K ).
'$q_ratios'([], _, _, _, _, _, Best, Best).
'$q_ratios'([X-Row|Rows], Y, S, B, V, G0, B0, Best) :-
    ( memberchk(Y*K, Row), '$q_bounds'(X, B, L, U), D is sign(K) * S, ( D > 0 -> Lim = U ; Lim = L ), Lim \== none, get_assoc(X, V, Val), AK is abs(K), '$q_gap'(Val, Lim, AK, G), '$q_less'(G, G0) -> '$q_ratios'(Rows, Y, S, B, V, G, row(G, X, Lim), Best) ; '$q_ratios'(Rows, Y, S, B, V, G0, B0, Best) ).
'$q_less'(_, inf) :- !.
'$q_less'(G, H) :- '$q_cmp'(G, H, <).
sup(E, V) :- '$q_lin'(E, l(C, Ts)), '$q_opt'(Ts, max, q(A, _)), V is A + C.
inf(E, V) :- '$q_lin'(E, l(C, Ts)), '$q_opt'(Ts, min, q(A, _)), V is A + C.
maximize(E) :- sup(E, V), {E = V}.
minimize(E) :- inf(E, V), {E = V}.
entailed(C) :- '$q_negate'(C, N), '$q_none'(N).
'$q_none'([]).
'$q_none'([N|Ns]) :- \+ {N}, '$q_none'(Ns).
'$q_negate'(A = B, [A < B, A > B]).
'$q_negate'(A =:= B, [A < B, A > B]).
'$q_negate'(A =\= B, [A = B]).
'$q_negate'(A =< B, [A > B]).
'$q_negate'(A >= B, [A < B]).
'$q_negate'(A < B, [A >= B]).
'$q_negate'(A > B, [A =< B]).
% bb_inf(+IntegerVars, +Expr, -Inf): branch and bound
bb_inf(Is, E, Inf) :- nb_setval('$bb', none), ( '$bb'(Is, E), fail ; true ), nb_getval('$bb', Inf), Inf \== none.
'$bb'(Is, E) :- inf(E, V), nb_getval('$bb', Best), ( Best == none -> true ; V < Best ),
    \+ \+ ( {E = V}, '$bb_model'(Is, Vals), nb_setval('$bb_model', Vals) ), nb_getval('$bb_model', Vals),
    ( '$bb_frac'(Is, Vals, X, F) -> Lo is floor(F), Hi is Lo + 1, ( {X =< Lo}, '$bb'(Is, E) ; {X >= Hi}, '$bb'(Is, E) ) ; nb_setval('$bb', V) ).
'$bb_model'([], []).
'$bb_model'([X|Xs], [V|Vs]) :- ( number(X) -> V = X ; get_attr(X, clpq, I), '$q_get'(st(_, _, Vals, _, _, _)), get_assoc(I, Vals, q(V, _)) ), '$bb_model'(Xs, Vs).
'$bb_frac'([X|Xs], [V|Vs], Y, F) :- ( integer(V) -> '$bb_frac'(Xs, Vs, Y, F) ; Y = X, F = V ).
attribute_goals(clpq, X, Gs) :- get_attr(X, clpq, I), '$q_get'(st(B, _, _, Vs, F, D)),
    '$q_bounds'(I, B, Lo, Up), '$q_range'(X, Lo, Up, G1),
    assoc_to_list(F, Forms), '$q_form_goals'(Forms, I, B, Vs, G2), '$q_ne_goals'(D, I, X, Forms, Vs, G3), append(G1, G2, G12), append(G12, G3, Gs).
'$q_range'(X, L, U, Gs) :- ( L \== none, L == U -> L = q(A, _), Gs = [{X = A}] ; '$q_lo'(X, L, G1), '$q_hi'(X, U, G2), append(G1, G2, Gs) ).
'$q_lo'(X, L, Gs) :- ( L == none -> Gs = [] ; L = q(A, 0) -> Gs = [{X >= A}] ; L = q(A, _), Gs = [{X > A}] ).
'$q_hi'(X, U, Gs) :- ( U == none -> Gs = [] ; U = q(A, 0) -> Gs = [{X =< A}] ; U = q(A, _), Gs = [{X < A}] ).
'$q_form_goals'([], _, _, _, []).
'$q_form_goals'([Form-S|T], I, B, Vs, Gs) :- ( memberchk(I*_, Form), '$q_bounds'(S, B, L, U), '$q_expr'(Form, Vs, E) -> '$q_range'(E, L, U, G1) ; G1 = [] ), '$q_form_goals'(T, I, B, Vs, G2), append(G1, G2, Gs).
'$q_expr'([I*K|T], Vs, E) :- '$q_term'(I, K, Vs, E0), '$q_expr'(T, Vs, E0, E).
'$q_expr'([], _, E, E).
'$q_expr'([I*K|T], Vs, E0, E) :- ( K < 0 -> K1 is -K, '$q_term'(I, K1, Vs, X), E1 = E0 - X ; '$q_term'(I, K, Vs, X), E1 = E0 + X ), '$q_expr'(T, Vs, E1, E).
'$q_term'(I, K, Vs, E) :- get_assoc(I, Vs, X), ( K =:= 1 -> E = X ; E = K * X ).
'$q_ne_goals'([], _, _, _, _, []).
'$q_ne_goals'([S-C|D], I, X, Forms, Vs, Gs) :- ( S =:= I -> G = [{X =\= C}] ; member(Form-S0, Forms), S0 =:= S, memberchk(I*_, Form) -> '$q_expr'(Form, Vs, E), G = [{E =\= C}] ; G = [] ), '$q_ne_goals'(D, I, X, Forms, Vs, G2), append(G, G2, Gs).
