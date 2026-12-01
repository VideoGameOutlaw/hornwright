:- module(clpfd, []).
% CLP(FD).  A domain is a sorted list of disjoint, non-adjacent intervals L-H;
% L may be inf in the first one and H may be sup in the last.  The attribute is
% fd(Domain, AnyChange, OnBound) with two propagator lists.  A propagator is
% p(Constraint, State) with State idle, queued or dead, changed destructively.
:- op(760, yfx, #<==>).
:- op(750, xfy, #==>).
:- op(750, yfx, #<==).
:- op(740, yfx, #\/).
:- op(730, yfx, #\).
:- op(720, yfx, #/\).
:- op(710, fy, #\).
:- op(700, xfx, #>).
:- op(700, xfx, #<).
:- op(700, xfx, #>=).
:- op(700, xfx, #=<).
:- op(700, xfx, #=).
:- op(700, xfx, #\=).
:- op(700, xfx, in).
:- op(700, xfx, ins).
:- op(450, xfx, ..).

% ---- domains ----
'$le'(inf, _) :- !.
'$le'(_, sup) :- !.
'$le'(A, B) :- integer(A), integer(B), A =< B.
'$dmax'(A, B, M) :- ( '$le'(A, B) -> M = B ; M = A ).
'$dmin'(A, B, M) :- ( '$le'(A, B) -> M = A ; M = B ).
'$dom_and'([], _, []) :- !.
'$dom_and'(_, [], []) :- !.
'$dom_and'([A-B|Xs], [C-D|Ys], R) :- '$dmax'(A, C, L), '$dmin'(B, D, H),
    ( '$le'(L, H), L \== sup, H \== inf -> R = [L-H|R1] ; R = R1 ),
    ( H == B, B \== D -> '$dom_and'(Xs, [C-D|Ys], R1) ; B == D -> '$dom_and'(Xs, Ys, R1) ; '$dom_and'([A-B|Xs], Ys, R1) ).
'$dom_del'([], _, []).
'$dom_del'([A-B|T], V, R) :-
    ( integer(B), B < V -> R = [A-B|R1], '$dom_del'(T, V, R1)
    ; integer(A), V < A -> R = [A-B|T]
    ; V1 is V - 1, V2 is V + 1, ( A == V -> R = R2 ; R = [A-V1|R2] ), ( B == V -> R2 = T ; R2 = [V2-B|T] ) ).
'$dom_has'([A-B|T], V) :- ( integer(B), B < V -> '$dom_has'(T, V) ; '$le'(A, V) ).
'$dom_min'([A-_|_], A).
'$dom_max'([_-B], B) :- !.
'$dom_max'([_|T], B) :- '$dom_max'(T, B).
'$dom_size'([], 0).
'$dom_size'([A-B|T], N) :- ( integer(A), integer(B) -> '$dom_size'(T, N1), ( N1 == sup -> N = sup ; N is N1 + B - A + 1 ) ; N = sup ).
'$dom_vals'([], []).
'$dom_vals'([A-B|T], L) :- numlist(A, B, L0), append(L0, L1, L), '$dom_vals'(T, L1).
'$dom_of_list'(L, D) :- sort(L, S), '$dom_group'(S, D).
'$dom_group'([], []).
'$dom_group'([X|Xs], [X-H|D]) :- '$dom_run'(Xs, X, H, R), '$dom_group'(R, D).
'$dom_run'([Y|Ys], X, H, R) :- Y =:= X + 1, !, '$dom_run'(Ys, Y, H, R).
'$dom_run'(R, H, H, R).
'$dom_or'(A, B, C) :- append(A, B, L0), '$dom_norm'(L0, C).
'$dom_norm'(L0, C) :- predsort('$ival_cmp', L0, L), '$dom_join'(L, C).
'$ival_cmp'(O, A-B, C-D) :- ( A == C -> ( B == D -> O = (=) ; '$le'(B, D) -> O = (<) ; O = (>) ) ; '$le'(A, C) -> O = (<) ; O = (>) ).
'$dom_join'([], []).
'$dom_join'([X], [X]) :- !.
'$dom_join'([A-B, C-D|T], R) :- ( '$touch'(B, C) -> '$dmax'(B, D, E), '$dom_join'([A-E|T], R) ; R = [A-B|R1], '$dom_join'([C-D|T], R1) ).
'$touch'(sup, _) :- !.
'$touch'(_, inf) :- !.
'$touch'(B, C) :- C =< B + 1.
'$dom_spec'(V, D) :- var(V), !, throw(error(instantiation_error, (in)/2)), D = [].
'$dom_spec'(A \/ B, D) :- !, '$dom_spec'(A, X), '$dom_spec'(B, Y), '$dom_or'(X, Y, D).
'$dom_spec'(L .. H, D) :- !, '$dom_end'(L, inf), '$dom_end'(H, sup), ( '$le'(L, H) -> D = [L-H] ; D = [] ).
'$dom_spec'(N, [N-N]) :- integer(N), !.
'$dom_spec'(X, _) :- throw(error(type_error(clpfd_domain, X), (in)/2)).
'$dom_end'(X, Inf) :- ( integer(X) -> true ; X == Inf -> true ; var(X) -> throw(error(instantiation_error, (in)/2)) ; throw(error(type_error(clpfd_domain, X), (in)/2)) ).
'$dom_show'([A-B], S) :- !, '$ival_show'(A, B, S).
'$dom_show'(L, S \/ X) :- append(L0, [A-B], L), !, '$dom_show'(L0, S), '$ival_show'(A, B, X).
'$ival_show'(A, B, S) :- ( A == B -> S = A ; S = A .. B ).

'$fd'(X, D) :- ( integer(X) -> D = [X-X] ; '$fd_attr'(X, D, _, _) ).
'$fd_attr'(X, D, P, I) :- ( get_attr(X, clpfd, fd(D0, P0, I0)) -> D = D0, P = P0, I = I0 ; var(X) -> D = [inf-sup], P = [], I = [] ; throw(error(type_error(integer, X), clpfd)) ).
'$bounds'(X, L, H) :- ( integer(X) -> L = X, H = X ; '$fd'(X, D), '$dom_min'(D, L), '$dom_max'(D, H) ).
'$fd_set'(X, New) :- ( integer(X) -> '$dom_has'(New, X) ; '$fd_attr'(X, D, P, I), '$dom_and'(D, New, D2),
    ( D2 == D -> ( attvar(X), get_attr(X, clpfd, _) -> true ; put_attr(X, clpfd, fd(D, P, I)) ) ; D2 = [V-W], V == W -> X = V ; D2 \== [], put_attr(X, clpfd, fd(D2, P, I)), '$trigger'(P) ) ).
'$fd_remove'(X, V) :- ( integer(X) -> X =\= V ; '$fd_attr'(X, D, P, I), ( '$dom_has'(D, V) -> '$dom_del'(D, V, D2), ( D2 = [A-B], A == B -> X = A ; D2 \== [], put_attr(X, clpfd, fd(D2, P, I)), '$trigger'(P) ) ; true ) ).
'$fd_ge'(X, L) :- ( integer(X) -> X >= L ; '$bounds'(X, L0, _), ( '$le'(L, L0) -> true ; '$fd_set'(X, [L-sup]) ) ).
'$fd_le'(X, H) :- ( integer(X) -> X =< H ; '$bounds'(X, _, H0), ( '$le'(H0, H) -> true ; '$fd_set'(X, [inf-H]) ) ).

% ---- propagation queue ----
'$fdq'(Q) :- ( catch(b_getval('$fdq', Q0), _, fail), Q0 \== [] -> Q = Q0 ; Q = q([], [], no), b_setval('$fdq', Q) ).
'$trigger'(Ps) :- ( Ps == [] -> true ; '$fdq'(Q), '$enqueue'(Ps, Q) ).
'$enqueue'([], _).
'$enqueue'([P|Ps], Q) :- P = p(_, S), ( S == idle -> setarg(2, P, queued), arg(2, Q, B), setarg(2, Q, [P|B]) ; true ), '$enqueue'(Ps, Q).
'$propagate' :- '$fdq'(Q), ( Q = q(_, _, yes) -> true ; setarg(3, Q, yes), '$prop_loop'(Q), setarg(3, Q, no) ).
'$prop_loop'(Q) :- ( '$dequeue'(Q, P) -> P = p(C, _), setarg(2, P, idle), '$run'(C, P), '$prop_loop'(Q) ; true ).
'$dequeue'(Q, P) :- Q = q(F, B, _), ( F = [P0|F1] -> setarg(1, Q, F1), P = P0 ; B == [] -> fail ; reverse(B, [P0|F1]), setarg(1, Q, F1), setarg(2, Q, []), P = P0 ).
'$kill'(P) :- setarg(2, P, dead).
'$attach'([], _, _).
'$attach'([X|Xs], P, When) :- ( integer(X) -> true ; '$fd_attr'(X, D, A, I), ( When == any -> put_attr(X, clpfd, fd(D, [P|A], I)) ; put_attr(X, clpfd, fd(D, A, [P|I])) ) ), '$attach'(Xs, P, When).
'$post'(C, Vs, When) :- P = p(C, idle), '$attach'(Vs, P, When), '$trigger'([P]), '$propagate'.
attr_unify_hook(clpfd, fd(D, P, I), Y) :-
    ( integer(Y) -> '$dom_has'(D, Y), '$trigger'(P), '$trigger'(I), '$propagate'
    ; attvar(Y), get_attr(Y, clpfd, fd(D2, P2, I2)) -> '$dom_and'(D, D2, D3), D3 \== [], append(P, P2, P3), append(I, I2, I3), ( D3 = [V-W], V == W -> Y = V ; put_attr(Y, clpfd, fd(D3, P3, I3)), '$trigger'(P3), '$trigger'(I3), '$propagate' )
    ; var(Y) -> put_attr(Y, clpfd, fd(D, P, I)) ; throw(error(type_error(integer, Y), clpfd)) ).
attribute_goals(clpfd, X, Gs) :- get_attr(X, clpfd, fd(D, P, I)), ( D == [inf-sup] -> Gs = G1 ; '$dom_show'(D, S), Gs = [X in S|G1] ), append(P, I, Ps), '$prop_goals'(Ps, G1).
'$prop_goals'([], []).
'$prop_goals'([p(C, S)|Ps], Gs) :- ( S \== dead, '$show'(C, G) -> Gs = [G|G1] ; Gs = G1 ), '$prop_goals'(Ps, G1).
'$show'(lin(Cs, Vs, Op, K), G) :- '$show_sides'(Cs, Vs, L, R0), ( K =:= 0 -> R1 = R0 ; K > 0 -> append(R0, [K], R1) ; R1 = R0 ), ( K < 0 -> NK is -K, append(L, [NK], L1) ; L1 = L ), '$show_sum'(L1, A), '$show_sum'(R1, B), '$opname'(Op, N), G =.. [N, A, B].
'$show'(reif(B, Cs, Vs, Op, K), B #<==> G) :- '$show'(lin(Cs, Vs, Op, K), G).
'$show'(times(X, Y, Z), X * Y #= Z).
'$show'(div(X, Y, Z), X // Y #= Z).
'$show'(mod(X, Y, Z), X mod Y #= Z).
'$show'(abs(X, Y), abs(X) #= Y).
'$show'(max(X, Y, Z), max(X, Y) #= Z).
'$show'(min(X, Y, Z), min(X, Y) #= Z).
'$show'(distinct(Vs), all_distinct(Vs)).
'$show'(alldiff(Vs), all_different(Vs)).
'$show'(element(I, L, V), element(I, L, V)).
'$show'(table(Vs, Ts), tuples_in([Vs], Ts)).
'$show'(cumulative(Ts, L), cumulative(Ts, [limit(L)])).
'$show'(circuit(Vs), circuit(Vs)).
'$opname'(eq, #=).
'$opname'(ne, #\=).
'$opname'(le, #=<).
'$show_sides'([], [], [], []).
'$show_sides'([C|Cs], [V|Vs], L, R) :- ( C =:= 1 -> T = V ; C =:= -1 -> T = V ; A is abs(C), T = A * V ), ( C > 0 -> L = [T|L1], R = R1 ; L = L1, R = [T|R1] ), '$show_sides'(Cs, Vs, L1, R1).
'$show_sum'([], 0).
'$show_sum'([X|Xs], S) :- '$show_sum'(Xs, X, S).
'$show_sum'([], S, S).
'$show_sum'([X|Xs], A, S) :- '$show_sum'(Xs, A + X, S).

% ---- expressions: lin(Constant, [Var*Coef...]) ----
X in S :- '$dom_spec'(S, D), ( integer(X) -> '$dom_has'(D, X) ; var(X) -> D \== [], '$fd_set'(X, D), '$propagate' ; throw(error(type_error(integer, X), (in)/2)) ).
Xs ins S :- '$ins'(Xs, S).
'$ins'([], _).
'$ins'([X|Xs], S) :- X in S, '$ins'(Xs, S).
'$expr'(X, 0, [X*1]) :- var(X), !.
'$expr'(X, X, []) :- integer(X), !.
'$expr'(A + B, K, Ts) :- !, '$expr'(A, K1, T1), '$expr'(B, K2, T2), K is K1 + K2, append(T1, T2, Ts).
'$expr'(A - B, K, Ts) :- !, '$expr'(A, K1, T1), '$expr'(B, K2, T2), K is K1 - K2, '$mul_terms'(T2, -1, T3), append(T1, T3, Ts).
'$expr'(-A, K, Ts) :- !, '$expr'(A, K1, T1), K is -K1, '$mul_terms'(T1, -1, Ts).
'$expr'(A * B, K, Ts) :- !, '$expr'(A, K1, T1), '$expr'(B, K2, T2), ( T1 == [] -> K is K1 * K2, '$mul_terms'(T2, K1, Ts) ; T2 == [] -> K is K1 * K2, '$mul_terms'(T1, K2, Ts) ; '$aux'(K1, T1, X), '$aux'(K2, T2, Y), '$post'(times(X, Y, Z), [X, Y, Z], any), K = 0, Ts = [Z*1] ).
'$expr'(A // B, 0, [Z*1]) :- !, '$aux'(A, X), '$aux'(B, Y), '$fd_remove'(Y, 0), '$post'(div(X, Y, Z), [X, Y, Z], any).
'$expr'(A mod B, 0, [Z*1]) :- !, '$aux'(A, X), '$aux'(B, Y), '$fd_remove'(Y, 0), '$post'(mod(X, Y, Z), [X, Y, Z], any).
'$expr'(A rem B, K, Ts) :- !, '$aux'(A, X), '$aux'(B, Y), '$expr'(X - (X // Y) * Y, K, Ts).
'$expr'(abs(A), 0, [Z*1]) :- !, '$aux'(A, X), Z in 0 .. sup, '$post'(abs(X, Z), [X, Z], any).
'$expr'(max(A, B), 0, [Z*1]) :- !, '$aux'(A, X), '$aux'(B, Y), '$post'(max(X, Y, Z), [X, Y, Z], any).
'$expr'(min(A, B), 0, [Z*1]) :- !, '$aux'(A, X), '$aux'(B, Y), '$post'(min(X, Y, Z), [X, Y, Z], any).
'$expr'(A ^ B, K, Ts) :- integer(B), B >= 0, !, '$pow'(B, A, E), '$expr'(E, K, Ts).
'$expr'(E, _, _) :- throw(error(type_error(clpfd_expression, E), clpfd)).
'$pow'(0, _, 1) :- !.
'$pow'(1, A, A) :- !.
'$pow'(N, A, A * E) :- M is N - 1, '$pow'(M, A, E).
'$mul_terms'([], _, []).
'$mul_terms'([X*A|T], K, R) :- B is A * K, ( B =:= 0 -> R = R1 ; R = [X*B|R1] ), '$mul_terms'(T, K, R1).
'$aux'(E, X) :- ( var(E) -> X = E ; integer(E) -> X = E ; '$expr'(E, K, Ts), '$aux'(K, Ts, X) ).
'$aux'(0, [X0*1], X) :- !, X = X0.
'$aux'(K, [], K) :- !.
'$aux'(K, Ts, X) :- '$rel'(K, [X*(-1)|Ts], eq).
% K + Ts op 0, terms merged and constants folded
'$rel'(K, Ts, Op) :- '$norm'(Ts, K, Cs, Vs, C), '$post_lin'(Vs, Cs, Op, C).
'$norm'(Ts, K, Cs, Vs, C) :- '$pairs'(Ts, K, Ps, K1), keysort(Ps, S), '$merge_terms'(S, M), '$split_terms'(M, Cs, Vs), C is -K1.
'$pairs'([], K, [], K).
'$pairs'([X*A|T], K0, Ps, K) :- ( integer(X) -> K1 is K0 + X * A, Ps = Ps1 ; K1 = K0, Ps = [X-A|Ps1] ), '$pairs'(T, K1, Ps1, K).
'$merge_terms'([], []).
'$merge_terms'([X-A|T], R) :- '$same_var'(T, X, A, B, T1), ( B =:= 0 -> R = R1 ; R = [X-B|R1] ), '$merge_terms'(T1, R1).
'$same_var'([Y-B|T], X, A, C, R) :- X == Y, !, A1 is A + B, '$same_var'(T, X, A1, C, R).
'$same_var'(R, _, A, A, R).
'$split_terms'([], [], []).
'$split_terms'([X-A|T], [A|Cs], [X|Vs]) :- '$split_terms'(T, Cs, Vs).
'$post_lin'([], _, Op, C) :- !, '$holds'(Op, 0, C).
'$post_lin'([X], [A], eq, C) :- !, C mod A =:= 0, V is C // A, X = V.
'$post_lin'([X], [A], ne, C) :- !, ( C mod A =:= 0 -> V is C // A, '$fd_remove'(X, V), '$propagate' ; true ).
'$post_lin'([X], [A], le, C) :- !, ( A > 0 -> H is C div A, '$fd_le'(X, H) ; '$ceil_div'(C, A, L), '$fd_ge'(X, L) ), '$propagate'.
'$post_lin'([X, Y], [A, B], eq, 0) :- A =:= -B, !, X = Y.
'$post_lin'([X, Y], [A, B], ne, 0) :- A =:= -B, X == Y, !, fail.
'$post_lin'(Vs, Cs, ne, C) :- !, '$post'(lin(Cs, Vs, ne, C), Vs, bound).
'$post_lin'(Vs, Cs, Op, C) :- '$post'(lin(Cs, Vs, Op, C), Vs, any).
'$ceil_div'(A, B, C) :- C is -((-A) div B).
'$holds'(eq, A, B) :- A =:= B.
'$holds'(ne, A, B) :- A =\= B.
'$holds'(le, A, B) :- A =< B.
X #= Y :- '$expr'(X, K1, T1), '$expr'(Y, K2, T2), K is K1 - K2, '$mul_terms'(T2, -1, T3), append(T1, T3, Ts), '$rel'(K, Ts, eq).
X #\= Y :- '$expr'(X - Y, K, Ts), '$rel'(K, Ts, ne).
X #=< Y :- '$expr'(X - Y, K, Ts), '$rel'(K, Ts, le).
X #>= Y :- Y #=< X.
X #< Y :- '$expr'(X - Y + 1, K, Ts), '$rel'(K, Ts, le).
X #> Y :- Y #< X.
sum(Vs, Op, E) :- '$sum_expr'(Vs, S), G =.. [Op, S, E], call(G).
'$sum_expr'([], 0).
'$sum_expr'([V|Vs], S) :- '$sum_expr'(Vs, V, S).
'$sum_expr'([], S, S).
'$sum_expr'([V|Vs], A, S) :- '$sum_expr'(Vs, A + V, S).
scalar_product(Cs, Vs, Op, E) :- '$scalar'(Cs, Vs, 0, S), G =.. [Op, S, E], call(G).
'$scalar'([], [], S, S).
'$scalar'([C|Cs], [V|Vs], A, S) :- '$scalar'(Cs, Vs, A + C * V, S).

% ---- propagators ----
'$run'(lin(Cs, Vs, Op, C), P) :- '$run_lin'(Op, Cs, Vs, C, P).
'$run'(times(X, Y, Z), P) :- '$run_times'(X, Y, Z, P).
'$run'(div(X, Y, Z), P) :- '$run_div'(X, Y, Z, P).
'$run'(mod(X, Y, Z), P) :- '$run_mod'(X, Y, Z, P).
'$run'(abs(X, Y), P) :- ( integer(X) -> '$kill'(P), V is abs(X), Y = V ; integer(Y) -> N is -Y, '$dom_of_list'([N, Y], D), '$kill'(P), '$fd_set'(X, D)
    ; '$bounds'(X, L, H), '$bounds'(Y, _, YH), ( integer(L), integer(H) -> M is max(abs(L), abs(H)), '$fd_le'(Y, M), ( L > 0 -> '$fd_ge'(Y, L) ; H < 0 -> NH is -H, '$fd_ge'(Y, NH) ; true ) ; true ), ( integer(YH), var(X) -> NY is -YH, '$fd_set'(X, [NY-YH]) ; true ) ).
'$run'(max(X, Y, Z), P) :- '$bounds'(X, XL, XH), '$bounds'(Y, YL, YH), '$dmax'(XL, YL, L), '$dmax'(XH, YH, H), '$fd_set'(Z, [L-H]), '$bounds'(Z, ZL, ZH), '$fd_le'(X, ZH), '$fd_le'(Y, ZH),
    ( '$lt'(XH, ZL) -> '$kill'(P), Y = Z ; '$lt'(YH, ZL) -> '$kill'(P), X = Z ; '$le'(YH, XL) -> '$kill'(P), X = Z ; '$le'(XH, YL) -> '$kill'(P), Y = Z ; true ).
'$run'(min(X, Y, Z), P) :- '$bounds'(X, XL, XH), '$bounds'(Y, YL, YH), '$dmin'(XL, YL, L), '$dmin'(XH, YH, H), '$fd_set'(Z, [L-H]), '$bounds'(Z, ZL, ZH), '$fd_ge'(X, ZL), '$fd_ge'(Y, ZL),
    ( '$lt'(ZH, XL) -> '$kill'(P), Y = Z ; '$lt'(ZH, YL) -> '$kill'(P), X = Z ; '$le'(XH, YL) -> '$kill'(P), X = Z ; '$le'(YH, XL) -> '$kill'(P), Y = Z ; true ).
'$run'(reif(B, Cs, Vs, Op, C), P) :- '$run_reif'(B, Cs, Vs, Op, C, P).
'$run'(inreif(B, X, D), P) :- ( B == 1 -> '$kill'(P), '$fd_set'(X, D) ; B == 0 -> '$kill'(P), '$dom_not'(D, N), '$fd_set'(X, N) ; '$fd'(X, XD), '$dom_and'(XD, D, I), ( I == XD -> '$kill'(P), B = 1 ; I == [] -> '$kill'(P), B = 0 ; true ) ).
'$run'(alldiff(Vs), _) :- '$alldiff'(Vs, Vs).
'$run'(distinct(Vs), _) :- '$alldiff'(Vs, Vs), '$doms'(Vs, Ds), ( '$finite'(Ds) -> '$regin'(Ds, Rem), '$prune'(Vs, Rem) ; true ).
'$run'(element(I, L, V), P) :- '$run_element'(I, L, V, P).
'$run'(table(Vs, Ts), P) :- '$doms'(Vs, Ds), '$supported'(Ts, Ds, Ts1), Ts1 \== [], arg(1, P, T), setarg(2, T, Ts1), transpose(Ts1, Cols), '$set_cols'(Vs, Cols), ( Ts1 = [_] -> '$kill'(P) ; true ).
'$run'(cumulative(Ts, L), _) :- '$run_cumulative'(Ts, L).
'$run'(circuit(Vs), _) :- '$run_circuit'(Vs).
'$lt'(A, B) :- integer(A), integer(B), A < B.
'$dom_not'(D, N) :- '$dom_not'(D, inf, N).
'$dom_not'([], L, [L-sup]).
'$dom_not'([A-B|T], L, N) :- ( A == inf -> N = N1 ; H is A - 1, ( '$le'(L, H) -> N = [L-H|N1] ; N = N1 ) ), ( B == sup -> N1 = [] ; L1 is B + 1, '$dom_not'(T, L1, N1) ).

'$run_lin'(ne, Cs, Vs, C, P) :- !, '$fold'(Cs, Vs, C, C1, Us), ( Us = [] -> '$kill'(P), C1 =\= 0 ; Us = [A*X] -> '$kill'(P), ( C1 mod A =:= 0 -> V is C1 // A, '$fd_remove'(X, V) ; true ) ; Us = [A*X, B*Y], X == Y -> '$kill'(P), AB is A + B, ( AB =:= 0 -> C1 =\= 0 ; C1 mod AB =:= 0 -> V is C1 // AB, '$fd_remove'(X, V) ; true ) ; true ).
'$run_lin'(le, Cs, Vs, C, P) :- !, '$sums'(Cs, Vs, 0, Mn, 0, NI, 0, Mx, 0, XI),
    ( XI =:= 0, Mx =< C -> '$kill'(P) ; NI =:= 0 -> Mn =< C, S is C - Mn, '$prune_le'(Cs, Vs, S) ; NI =:= 1 -> '$prune_le1'(Cs, Vs, C, Mn) ; true ).
'$run_lin'(eq, Cs, Vs, C, P) :- '$sums'(Cs, Vs, 0, Mn, 0, NI, 0, Mx, 0, XI),
    ( NI =:= 0, XI =:= 0, Mn =:= Mx -> '$kill'(P), Mn =:= C
    ; ( NI =:= 0 -> Mn =< C, S is C - Mn, '$prune_le'(Cs, Vs, S) ; NI =:= 1 -> '$prune_le1'(Cs, Vs, C, Mn) ; true ),
      ( XI =:= 0 -> Mx >= C, T is Mx - C, '$prune_ge'(Cs, Vs, T) ; XI =:= 1 -> '$prune_ge1'(Cs, Vs, C, Mx) ; true ) ).
'$fold'([], [], C, C, []).
'$fold'([A|As], [X|Xs], C0, C, Us) :- ( integer(X) -> C1 is C0 - A * X, Us = Us1 ; C1 = C0, Us = [A*X|Us1] ), '$fold'(As, Xs, C1, C, Us1).
'$sums'([], [], Mn, Mn, N, N, Mx, Mx, X, X).
'$sums'([A|As], [V|Vs], Mn0, Mn, N0, N, Mx0, Mx, X0, X) :- '$bounds'(V, L, H), ( A > 0 -> Lo = L, Hi = H ; Lo = H, Hi = L ),
    ( integer(Lo) -> Mn1 is Mn0 + A * Lo, N1 = N0 ; Mn1 = Mn0, N1 is N0 + 1 ), ( integer(Hi) -> Mx1 is Mx0 + A * Hi, X1 = X0 ; Mx1 = Mx0, X1 is X0 + 1 ), '$sums'(As, Vs, Mn1, Mn, N1, N, Mx1, Mx, X1, X).
% every term may exceed its minimum by at most S
'$prune_le'([], [], _).
'$prune_le'([A|As], [V|Vs], S) :- ( integer(V) -> true ; '$bounds'(V, L, H), ( A > 0 -> H1 is L + S div A, ( '$le'(H, H1) -> true ; '$fd_le'(V, H1) ) ; L1 is H - S div (-A), ( '$le'(L1, L) -> true ; '$fd_ge'(V, L1) ) ) ), '$prune_le'(As, Vs, S).
'$prune_le1'([], [], _, _).
'$prune_le1'([A|As], [V|Vs], C, Mn) :- '$bounds'(V, L, H), ( A > 0 -> ( L == inf -> Q is (C - Mn) div A, '$fd_le'(V, Q) ; '$prune_le1'(As, Vs, C, Mn) ) ; H == sup -> '$ceil_div'(C - Mn, A, Q), '$fd_ge'(V, Q) ; '$prune_le1'(As, Vs, C, Mn) ).
'$prune_ge'([], [], _).
'$prune_ge'([A|As], [V|Vs], S) :- ( integer(V) -> true ; '$bounds'(V, L, H), ( A > 0 -> L1 is H - S div A, ( '$le'(L1, L) -> true ; '$fd_ge'(V, L1) ) ; H1 is L + S div (-A), ( '$le'(H, H1) -> true ; '$fd_le'(V, H1) ) ) ), '$prune_ge'(As, Vs, S).
'$prune_ge1'([], [], _, _).
'$prune_ge1'([A|As], [V|Vs], C, Mx) :- '$bounds'(V, L, H), ( A > 0 -> ( H == sup -> '$ceil_div'(C - Mx, A, Q), '$fd_ge'(V, Q) ; '$prune_ge1'(As, Vs, C, Mx) ) ; L == inf -> Q is (C - Mx) div A, '$fd_le'(V, Q) ; '$prune_ge1'(As, Vs, C, Mx) ).
'$fin'(X, L, H) :- '$bounds'(X, L, H), integer(L), integer(H).
'$run_times'(X, Y, Z, P) :-
    ( integer(X), integer(Y) -> '$kill'(P), V is X * Y, Z = V
    ; integer(X), integer(Z) -> '$kill'(P), '$times_inv'(X, Z, Y) ; integer(Y), integer(Z) -> '$kill'(P), '$times_inv'(Y, Z, X)
    ; X == Y, '$fin'(X, A, B) -> '$sq'(A, B, L, H), '$fd_set'(Z, [L-H]), ( '$bounds'(Z, _, ZH), integer(ZH) -> R is isqrt(ZH), NR is -R, '$fd_set'(X, [NR-R]) ; true ),
      ( '$bounds'(Z, ZL, _), integer(ZL), ZL > 0, '$bounds'(X, XL, _), integer(XL), XL >= 0 -> S is isqrt(ZL - 1) + 1, '$fd_ge'(X, S) ; true )
    ; ( '$fin'(X, A, B), '$fin'(Y, C, D) -> E1 is A * C, E2 is A * D, E3 is B * C, E4 is B * D, L is min(min(E1, E2), min(E3, E4)), H is max(max(E1, E2), max(E3, E4)), '$fd_set'(Z, [L-H]) ; true ),
      '$times_back'(X, Y, Z), '$times_back'(Y, X, Z) ).
'$sq'(A, B, L, H) :- H is max(A * A, B * B), ( A >= 0 -> L is A * A ; B =< 0 -> L is B * B ; L = 0 ).
'$times_inv'(X, Z, Y) :- ( X =:= 0 -> Z =:= 0 ; Z mod X =:= 0, V is Z // X, Y = V ).
% prune X from X * Y = Z when Y does not straddle zero and all bounds are finite
'$times_back'(X, Y, Z) :- ( var(X), '$fin'(Y, A, B), ( A > 0 ; B < 0 ), '$fin'(Z, C, D) -> '$quot_range'(C, D, A, B, L, H), '$fd_set'(X, [L-H]) ; true ).
'$quot_range'(C, D, A, B, L, H) :- findall(Q, ( member(N, [C, D]), member(M, [A, B]), ( Q is N div M ; Q is -((-N) div M) ) ), Qs), min_list(Qs, L), max_list(Qs, H).
'$run_div'(X, Y, Z, P) :- ( integer(X), integer(Y) -> '$kill'(P), Y =\= 0, V is X // Y, Z = V ; '$fin'(X, A, B), '$fin'(Y, C, D), ( C > 0 ; D < 0 ) -> findall(Q, ( member(N, [A, B]), member(M, [C, D]), Q is N // M ), Qs), min_list(Qs, L), max_list(Qs, H), '$fd_set'(Z, [L-H]),
      ( integer(Y), '$fin'(Z, ZL, ZH) -> AY is abs(Y), findall(W, ( member(Z0, [ZL, ZH]), member(S, [1, -1]), W is Z0 * Y + S * (AY - 1) ), Ws), min_list(Ws, WL), max_list(Ws, WH), '$fd_set'(X, [WL-WH]) ; true ) ; true ).
'$run_mod'(X, Y, Z, P) :- ( integer(X), integer(Y) -> '$kill'(P), Y =\= 0, V is X mod Y, Z = V
    ; integer(Y) -> ( Y > 0 -> M is Y - 1, '$fd_set'(Z, [0-M]) ; M is Y + 1, '$fd_set'(Z, [M-0]) ), ( '$fd'(X, D), '$dom_size'(D, N), integer(N), N =< 1000 -> '$dom_vals'(D, Vs), '$fd'(Z, DZ), '$mod_keep'(Vs, Y, DZ, Ks, Ms), '$dom_of_list'(Ks, KD), '$dom_of_list'(Ms, MD), '$fd_set'(X, KD), '$fd_set'(Z, MD) ; true )
    ; '$fin'(Y, A, B) -> ( A > 0 -> M is B - 1, '$fd_set'(Z, [0-M]) ; true ) ; true ).
'$mod_keep'([], _, _, [], []).
'$mod_keep'([V|Vs], Y, D, Ks, Ms) :- M is V mod Y, ( '$dom_has'(D, M) -> Ks = [V|K1], Ms = [M|M1] ; Ks = K1, Ms = M1 ), '$mod_keep'(Vs, Y, D, K1, M1).
'$run_reif'(B, Cs, Vs, Op, C, P) :-
    ( B == 1 -> '$kill'(P), '$relin'(Cs, Vs, Op, C) ; B == 0 -> '$kill'(P), '$negate'(Op, Cs, Vs, C)
    ; '$entail'(Op, Cs, Vs, C, T), ( T == unknown -> true ; '$kill'(P), B = T ) ).
'$relin'(Cs, Vs, Op, C) :- '$zip_terms'(Cs, Vs, Ts), K is -C, '$rel'(K, Ts, Op).
'$zip_terms'([], [], []).
'$zip_terms'([A|As], [X|Xs], [X*A|T]) :- '$zip_terms'(As, Xs, T).
'$negate'(eq, Cs, Vs, C) :- '$relin'(Cs, Vs, ne, C).
'$negate'(ne, Cs, Vs, C) :- '$relin'(Cs, Vs, eq, C).
'$negate'(le, Cs, Vs, C) :- '$neg_list'(Cs, Ns), D is -C - 1, '$relin'(Ns, Vs, le, D).
'$neg_list'([], []).
'$neg_list'([A|As], [B|Bs]) :- B is -A, '$neg_list'(As, Bs).
'$entail'(le, Cs, Vs, C, T) :- '$sums'(Cs, Vs, 0, Mn, 0, NI, 0, Mx, 0, XI), ( XI =:= 0, Mx =< C -> T = 1 ; NI =:= 0, Mn > C -> T = 0 ; T = unknown ).
'$entail'(eq, Cs, Vs, C, T) :- '$eq_status'(Cs, Vs, C, T).
'$entail'(ne, Cs, Vs, C, T) :- '$eq_status'(Cs, Vs, C, S), ( S == unknown -> T = unknown ; T is 1 - S ).
'$eq_status'(Cs, Vs, C, T) :- '$fold'(Cs, Vs, C, C1, Us),
    ( Us == [] -> ( C1 =:= 0 -> T = 1 ; T = 0 ) ; Us = [A*X] -> ( C1 mod A =:= 0, V is C1 // A, '$fd'(X, D), '$dom_has'(D, V) -> T = unknown ; T = 0 )
    ; Us = [A*X, B*Y], A =:= -B, C1 =:= 0, '$fd'(X, D1), '$fd'(Y, D2), ( X == Y -> true ; '$dom_and'(D1, D2, []) ) -> ( X == Y -> T = 1 ; T = 0 )
    ; '$sums'(Cs, Vs, 0, Mn, 0, NI, 0, Mx, 0, XI), ( NI =:= 0, Mn > C -> T = 0 ; XI =:= 0, Mx < C -> T = 0 ; T = unknown ) ).
'$alldiff'([], _).
'$alldiff'([X|Xs], All) :- ( integer(X) -> '$remove_others'(All, X, 0) ; true ), '$alldiff'(Xs, All).
'$remove_others'([], _, N) :- N =:= 1.
'$remove_others'([Y|Ys], X, N) :- ( integer(Y) -> ( Y =:= X -> N1 is N + 1, N1 =< 1 ; N1 = N ) ; N1 = N, '$fd_remove'(Y, X) ), '$remove_others'(Ys, X, N1).
'$doms'([], []).
'$doms'([X|Xs], [D|Ds]) :- '$fd'(X, D), '$doms'(Xs, Ds).
'$finite'([]).
'$finite'([D|Ds]) :- '$dom_min'(D, L), integer(L), '$dom_max'(D, H), integer(H), '$finite'(Ds).
'$prune'([], []).
'$prune'([X|Xs], [R|Rs]) :- '$remove_vals'(R, X), '$prune'(Xs, Rs).
'$remove_vals'([], _).
'$remove_vals'([V|Vs], X) :- '$fd_remove'(X, V), '$remove_vals'(Vs, X).
all_different(Vs) :- must_be(list, Vs), '$post'(alldiff(Vs), Vs, bound).
all_distinct(Vs) :- must_be(list, Vs), '$post'(distinct(Vs), Vs, any).
element(I, L, V) :- length(L, N), I in 1 .. N, '$post'(element(I, L, V), [I, V|L], any).
'$run_element'(I, L, V, P) :- '$fd'(I, DI), '$dom_vals'(DI, Is), '$fd'(V, DV), '$elem'(Is, L, DV, Ok, U), Ok \== [], '$dom_of_list'(Ok, DI2), '$fd_set'(I, DI2), '$dom_norm'(U, DU), '$fd_set'(V, DU), ( integer(I) -> nth1(I, L, E), '$kill'(P), E = V ; true ).
'$elem'([], _, _, [], []).
'$elem'([I|Is], L, DV, Ok, U) :- nth1(I, L, E), '$fd'(E, D), '$dom_and'(D, DV, X), ( X == [] -> Ok = Ok1, U = U1 ; Ok = [I|Ok1], append(X, U1, U) ), '$elem'(Is, L, DV, Ok1, U1).
tuples_in([], _).
tuples_in([T|Ts], Rel) :- '$post'(table(T, Rel), T, any), tuples_in(Ts, Rel).
'$supported'([], _, []).
'$supported'([T|Ts], Ds, R) :- ( '$tuple_ok'(T, Ds) -> R = [T|R1] ; R = R1 ), '$supported'(Ts, Ds, R1).
'$tuple_ok'([], []).
'$tuple_ok'([V|Vs], [D|Ds]) :- '$dom_has'(D, V), '$tuple_ok'(Vs, Ds).
'$set_cols'([], []).
'$set_cols'([X|Xs], [C|Cs]) :- '$dom_of_list'(C, D), '$fd_set'(X, D), '$set_cols'(Xs, Cs).
% cumulative(Tasks, [limit(L)]): tasks task(Start, Duration, End, Height, Id); time-table filtering
cumulative(Ts, Opts) :- ( memberchk(limit(L), Opts) -> true ; L = 1 ), '$task_ends'(Ts), '$task_vars'(Ts, Vs), '$post'(cumulative(Ts, L), [L|Vs], any).
'$task_ends'([]).
'$task_ends'([task(S, D, E, H, _)|Ts]) :- E #= S + D, D #>= 0, H #>= 0, '$task_ends'(Ts).
'$task_vars'([], []).
'$task_vars'([task(S, D, E, H, _)|Ts], [S, D, E, H|Vs]) :- '$task_vars'(Ts, Vs).
'$run_cumulative'(Ts, L) :- '$mandatory'(Ts, Ms), '$bounds'(L, _, LH), '$check_profile'(Ms, Ms, LH), '$shift_tasks'(Ts, Ms, LH).
'$mandatory'([], []).
'$mandatory'([task(S, _, E, H, I)|Ts], Ms) :- '$bounds'(S, _, SH), '$bounds'(E, EL, _), '$bounds'(H, HL, _), ( integer(SH), integer(EL), integer(HL), SH < EL, HL > 0 -> Ms = [m(SH, EL, HL, I-S)|M1] ; Ms = M1 ), '$mandatory'(Ts, M1).
'$check_profile'([], _, _).
'$check_profile'([m(A, _, _, _)|T], Ms, LH) :- '$load_at'(Ms, A, none, 0, Sum), '$le'(Sum, LH), '$check_profile'(T, Ms, LH).
'$load_at'([], _, _, S, S).
'$load_at'([m(A, B, H, I)|Ms], T, Me, S0, S) :- ( A =< T, T < B, I \== Me -> S1 is S0 + H ; S1 = S0 ), '$load_at'(Ms, T, Me, S1, S).
'$shift_tasks'([], _, _).
'$shift_tasks'([task(S, D, _, H, I)|Ts], Ms, LH) :- '$bounds'(S, L, U), '$bounds'(D, DL, _), '$bounds'(H, HL, _),
    ( var(S), integer(L), integer(U), integer(DL), DL > 0, integer(HL), HL > 0, integer(LH) -> '$push_up'(L, U, DL, HL, I-S, Ms, LH, L1), '$fd_ge'(S, L1), '$push_down'(U, L1, DL, HL, I-S, Ms, LH, U1), '$fd_le'(S, U1) ; true ), '$shift_tasks'(Ts, Ms, LH).
'$push_up'(T, U, D, H, I, Ms, LH, R) :- T =< U, E is T + D, ( '$conflict_end'(Ms, Ms, T, E, H, I, LH, N) -> '$push_up'(N, U, D, H, I, Ms, LH, R) ; R = T ).
'$push_down'(T, L, D, H, I, Ms, LH, R) :- T >= L, E is T + D, ( '$conflict_start'(Ms, Ms, T, E, H, I, LH, S) -> N is S - D, '$push_down'(N, L, D, H, I, Ms, LH, R) ; R = T ).
'$conflict_end'([m(A, B, _, J)|T], Ms, S, E, H, I, LH, N) :- ( J \== I, A < E, S < B, P is max(A, S), '$load_at'(Ms, P, I, 0, Sum), Sum + H > LH -> N is P + 1 ; '$conflict_end'(T, Ms, S, E, H, I, LH, N) ).
'$conflict_start'([m(A, B, _, J)|T], Ms, S, E, H, I, LH, N) :- ( J \== I, A < E, S < B, P is max(A, S), '$load_at'(Ms, P, I, 0, Sum), Sum + H > LH -> N = P ; '$conflict_start'(T, Ms, S, E, H, I, LH, N) ).
circuit(Vs) :- length(Vs, N), Vs ins 1 .. N, all_distinct(Vs), ( N > 1 -> '$no_self'(Vs, 1) ; true ), '$post'(circuit(Vs), Vs, bound).
'$no_self'([], _).
'$no_self'([V|Vs], I) :- V #\= I, I1 is I + 1, '$no_self'(Vs, I1).
'$run_circuit'(Vs) :- length(Vs, N), '$chains'(1, N, Vs, N).
'$chains'(I, N, Vs, Len) :- ( I > N -> true ; '$chase'(I, I, Vs, 1, Len), I1 is I + 1, '$chains'(I1, N, Vs, Len) ).
'$chase'(Start, I, Vs, K, N) :- nth1(I, Vs, V), ( integer(V) -> ( V =:= Start -> K =:= N ; K < N, K1 is K + 1, '$chase'(Start, V, Vs, K1, N) ) ; K < N -> '$fd_remove'(V, Start) ; true ).
lex_le(A, B) :- '$lex'(A, B).
'$lex'([], []).
'$lex'([X|Xs], [Y|Ys]) :- ( Xs == [] -> X #=< Y ; X #=< Y, L #<==> (X #< Y), R in 0 .. 1, '$lex_reif'(Xs, Ys, R), L #\/ R ).
'$lex_reif'([X], [Y], R) :- !, R #<==> (X #=< Y).
'$lex_reif'([X|Xs], [Y|Ys], R) :- '$lex_reif'(Xs, Ys, R1), R #<==> (X #< Y) #\/ ((X #= Y) #/\ R1).

% ---- reification: every Boolean expression becomes a 0/1 variable ----
'$reify'(B, R) :- var(B), !, B in 0 .. 1, R = B.
'$reify'(B, R) :- integer(B), !, ( B =:= 0 ; B =:= 1 ), !, R = B.
'$reify'(X #= Y, R) :- !, '$reify_rel'(X - Y, eq, R).
'$reify'(X #\= Y, R) :- !, '$reify_rel'(X - Y, ne, R).
'$reify'(X #=< Y, R) :- !, '$reify_rel'(X - Y, le, R).
'$reify'(X #>= Y, R) :- !, '$reify_rel'(Y - X, le, R).
'$reify'(X #< Y, R) :- !, '$reify_rel'(X - Y + 1, le, R).
'$reify'(X #> Y, R) :- !, '$reify_rel'(Y - X + 1, le, R).
'$reify'(X in S, R) :- !, '$dom_spec'(S, D), R in 0 .. 1, '$post'(inreif(R, X, D), [R, X], any).
'$reify'(#\ A, R) :- !, '$reify'(A, X), R in 0 .. 1, R #= 1 - X.
'$reify'(A #/\ B, R) :- !, '$reify'(A, X), '$reify'(B, Y), R in 0 .. 1, R #= min(X, Y).
'$reify'(A #\/ B, R) :- !, '$reify'(A, X), '$reify'(B, Y), R in 0 .. 1, R #= max(X, Y).
'$reify'(A #\ B, R) :- !, '$reify'(A, X), '$reify'(B, Y), '$reify_rel'(X - Y, ne, R).
'$reify'(A #<==> B, R) :- !, '$reify'(A, X), '$reify'(B, Y), '$reify_rel'(X - Y, eq, R).
'$reify'(A #==> B, R) :- !, '$reify'(A, X), '$reify'(B, Y), '$reify_rel'(X - Y, le, R).
'$reify'(A #<== B, R) :- !, '$reify'(B #==> A, R).
'$reify'(E, _) :- throw(error(type_error(clpfd_reifiable_expression, E), clpfd)).
'$reify_rel'(E, Op, R) :- '$expr'(E, K, Ts), '$norm'(Ts, K, Cs, Vs, C), R in 0 .. 1, ( Vs == [] -> ( '$holds'(Op, 0, C) -> R = 1 ; R = 0 ) ; '$post'(reif(R, Cs, Vs, Op, C), [R|Vs], any) ).
A #<==> B :- ( '$simple'(A) -> '$reify'(B, X), '$reify'(A, Y), X = Y ; '$reify'(A, X), '$reify'(B, Y), X = Y ).
'$simple'(A) :- var(A).
A #==> B :- '$reify'(A #==> B, 1).
A #<== B :- '$reify'(B #==> A, 1).
A #\/ B :- '$reify'(A #\/ B, 1).
A #/\ B :- '$reify'(A, 1), '$reify'(B, 1).
A #\ B :- '$reify'(A #\ B, 1).
#\ A :- '$reify'(A, 0).

% ---- inspection and search ----
fd_dom(X, S) :- '$fd'(X, D), '$dom_show'(D, S).
fd_inf(X, L) :- '$bounds'(X, L, _).
fd_sup(X, H) :- '$bounds'(X, _, H).
fd_size(X, N) :- '$fd'(X, D), '$dom_size'(D, N).
label(Vs) :- labeling([], Vs).
labeling(Opts, Vs) :- must_be(list, Opts), must_be(list, Vs), '$all_finite'(Vs), '$lab_opts'(Opts, leftmost, Sel, up, Ord, step, Br, none, Opt),
    ( Opt = none -> '$label'(Vs, Sel, Ord, Br) ; '$optimise'(Opt, Vs, Sel, Ord, Br) ).
'$all_finite'([]).
'$all_finite'([V|Vs]) :- ( '$fin'(V, _, _) -> true ; throw(error(instantiation_error, labeling/2)) ), '$all_finite'(Vs).
'$lab_opts'([], S, S, O, O, B, B, M, M).
'$lab_opts'([X|Xs], S0, S, O0, O, B0, B, M0, M) :-
    ( memberchk(X, [leftmost, ff, ffc, min, max]) -> '$lab_opts'(Xs, X, S, O0, O, B0, B, M0, M) ; memberchk(X, [up, down]) -> '$lab_opts'(Xs, S0, S, X, O, B0, B, M0, M)
    ; memberchk(X, [step, enum, bisect]) -> '$lab_opts'(Xs, S0, S, O0, O, X, B, M0, M) ; ( X = min(_) ; X = max(_) ) -> '$lab_opts'(Xs, S0, S, O0, O, B0, B, X, M) ; throw(error(domain_error(labeling_option, X), labeling/2)) ).
'$label'(Vs, Sel, Ord, Br) :- '$unbound'(Vs, Us), ( Us == [] -> true ; '$select'(Sel, Us, X, Rest), '$branch'(Br, Ord, X, Xs), append(Xs, Rest, Next), '$label'(Next, Sel, Ord, Br) ).
'$unbound'([], []).
'$unbound'([V|Vs], R) :- ( integer(V) -> R = R1 ; R = [V|R1] ), '$unbound'(Vs, R1).
'$select'(leftmost, [X|Xs], X, Xs) :- !.
'$select'(Sel, [X|Xs], Y, Rest) :- '$sel_key'(Sel, X, K), '$best'(Xs, Sel, K, X, Y), '$del_eq'([X|Xs], Y, Rest).
'$sel_key'(ff, X, N) :- fd_size(X, N).
'$sel_key'(ffc, X, N-M) :- '$fd_attr'(X, D, P, I), '$dom_size'(D, N), length(P, A), length(I, B), M is -(A + B).
'$sel_key'(min, X, L) :- fd_inf(X, L).
'$sel_key'(max, X, K) :- fd_sup(X, H), K is -H.
'$best'([], _, _, X, X).
'$best'([Y|Ys], Sel, K, X, Z) :- '$sel_key'(Sel, Y, K1), ( '$key_lt'(K1, K) -> '$best'(Ys, Sel, K1, Y, Z) ; '$best'(Ys, Sel, K, X, Z) ).
'$key_lt'(A-B, C-D) :- !, ( A < C -> true ; A =:= C, B < D ).
'$key_lt'(A, B) :- A < B.
'$del_eq'([X|Xs], Y, R) :- ( X == Y -> R = Xs ; R = [X|R1], '$del_eq'(Xs, Y, R1) ).
'$branch'(step, up, X, Xs) :- fd_inf(X, L), ( X = L, Xs = [] ; X #\= L, Xs = [X] ).
'$branch'(step, down, X, Xs) :- fd_sup(X, H), ( X = H, Xs = [] ; X #\= H, Xs = [X] ).
'$branch'(enum, Ord, X, []) :- '$fd'(X, D), '$dom_vals'(D, Vs0), ( Ord == up -> Vs = Vs0 ; reverse(Vs0, Vs) ), member(X, Vs).
'$branch'(bisect, Ord, X, [X]) :- '$bounds'(X, L, H), M is (L + H) div 2, ( Ord == up -> ( X #=< M ; X #> M ) ; ( X #> M ; X #=< M ) ).
% branch and bound: find the optimum, then enumerate every labelling that attains it
'$optimise'(Opt, Vs, Sel, Ord, Br) :- ( Opt = min(E) -> Obj #= E ; Opt = max(E), Obj #= -(E) ), '$improve'(none, Obj, Vs, Sel, Ord, Br, Best), Best \== none, Obj = Best, '$label'(Vs, Sel, Ord, Br).
'$improve'(B0, Obj, Vs, Sel, Ord, Br, B) :- ( findall(Obj, once(( ( B0 == none -> true ; Obj #< B0 ), '$label'(Vs, Sel, Ord, Br), ( integer(Obj) -> true ; fd_inf(Obj, Obj) ) )), [B1]) -> '$improve'(B1, Obj, Vs, Sel, Ord, Br, B) ; B = B0 ).
