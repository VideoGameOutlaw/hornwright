:- module(clpb, []).
% CLP(B) on reduced ordered binary decision diagrams.
% A node is 0, 1 or n(Id, VarIndex, Low, High).  Constrained variables carry
% b(Index, Root) where Root = root(Bdd, Vars) is shared by a whole component.
:- op(300, fy, ~).
:- op(500, yfx, #).
'$bdd_init' :- ( catch(b_getval('$bdd_tab', T), _, fail), T \== [] -> true ; b_setval('$bdd_tab', t), b_setval('$bdd_next', 2), b_setval('$bdd_vars', 1) ).
'$bdd_id'(0, 0) :- !.
'$bdd_id'(1, 1) :- !.
'$bdd_id'(n(I, _, _, _), I).
'$bdd_mk'(V, L, H, N) :- '$bdd_id'(L, LI), '$bdd_id'(H, HI),
    ( LI =:= HI -> N = L ; b_getval('$bdd_tab', T), ( get_assoc(k(V, LI, HI), T, N0) -> N = N0 ; b_getval('$bdd_next', I), I1 is I + 1, b_setval('$bdd_next', I1), N = n(I, V, L, H), put_assoc(k(V, LI, HI), T, N, T1), b_setval('$bdd_tab', T1) ) ).
'$bdd_top'(0, inf) :- !.
'$bdd_top'(1, inf) :- !.
'$bdd_top'(n(_, V, _, _), V).
'$bdd_cof'(N, V, L, H) :- ( N = n(_, V, L0, H0) -> L = L0, H = H0 ; L = N, H = N ).
'$bdd_min'(A, B, M) :- ( A == inf -> M = B ; B == inf -> M = A ; M is min(A, B) ).
% if-then-else with a memo table threaded through
'$bdd_ite'(F, G, H, N) :- '$ite'(F, G, H, N, t, _).
'$ite'(1, G, _, G, M, M) :- !.
'$ite'(0, _, H, H, M, M) :- !.
'$ite'(F, G, H, N, M0, M) :- '$bdd_id'(F, FI), '$bdd_id'(G, GI), '$bdd_id'(H, HI),
    ( GI =:= HI -> N = G, M = M0 ; GI =:= 1, HI =:= 0 -> N = F, M = M0
    ; get_assoc(i(FI, GI, HI), M0, N0) -> N = N0, M = M0
    ; '$bdd_top'(F, TF), '$bdd_top'(G, TG), '$bdd_top'(H, TH), '$bdd_min'(TF, TG, T1), '$bdd_min'(T1, TH, V),
      '$bdd_cof'(F, V, F0, F1), '$bdd_cof'(G, V, G0, G1), '$bdd_cof'(H, V, H0, H1),
      '$ite'(F0, G0, H0, L, M0, M1), '$ite'(F1, G1, H1, R, M1, M2), '$bdd_mk'(V, L, R, N), put_assoc(i(FI, GI, HI), M2, N, M) ).
'$bdd_and'(A, B, N) :- '$bdd_ite'(A, B, 0, N).
'$bdd_not'(A, N) :- '$bdd_ite'(A, 0, 1, N).
'$bdd_restrict'(N0, V, B, N) :- '$restr'(N0, V, B, N, t, _).
'$restr'(0, _, _, 0, M, M) :- !.
'$restr'(1, _, _, 1, M, M) :- !.
'$restr'(n(I, W, L, H), V, B, N, M0, M) :-
    ( W > V -> N = n(I, W, L, H), M = M0 ; W =:= V -> ( B =:= 0 -> N = L ; N = H ), M = M0
    ; get_assoc(I, M0, N0) -> N = N0, M = M0
    ; '$restr'(L, V, B, L1, M0, M1), '$restr'(H, V, B, H1, M1, M2), '$bdd_mk'(W, L1, H1, N), put_assoc(I, M2, N, M) ).
'$bool_var'(X, I) :- ( get_attr(X, clpb, b(I0, _)) -> I = I0 ; b_getval('$bdd_vars', I), I1 is I + 1, b_setval('$bdd_vars', I1), put_attr(X, clpb, b(I, root(1, [X]))) ).
'$bexpr'(X, N) :- var(X), !, '$bool_var'(X, I), '$bdd_mk'(I, 0, 1, N).
'$bexpr'(0, 0) :- !.
'$bexpr'(1, 1) :- !.
'$bexpr'(~E, N) :- !, '$bexpr'(E, A), '$bdd_not'(A, N).
'$bexpr'(A * B, N) :- !, '$bexpr'(A, X), '$bexpr'(B, Y), '$bdd_and'(X, Y, N).
'$bexpr'(A + B, N) :- !, '$bexpr'(A, X), '$bexpr'(B, Y), '$bdd_ite'(X, 1, Y, N).
'$bexpr'(A # B, N) :- !, '$bexpr'(A, X), '$bexpr'(B, Y), '$bdd_not'(Y, NY), '$bdd_ite'(X, NY, Y, N).
'$bexpr'(A =:= B, N) :- !, '$bexpr'(A, X), '$bexpr'(B, Y), '$bdd_not'(Y, NY), '$bdd_ite'(X, Y, NY, N).
'$bexpr'(A =\= B, N) :- !, '$bexpr'(A # B, N).
'$bexpr'(A =< B, N) :- !, '$bexpr'(A, X), '$bexpr'(B, Y), '$bdd_ite'(X, Y, 1, N).
'$bexpr'(A >= B, N) :- !, '$bexpr'(B =< A, N).
'$bexpr'(A < B, N) :- !, '$bexpr'(~A * B, N).
'$bexpr'(A > B, N) :- !, '$bexpr'(A * ~B, N).
'$bexpr'(+(L), N) :- !, '$bors'(L, N).
'$bexpr'(*(L), N) :- !, '$bands'(L, N).
'$bexpr'(card(Is, Es), N) :- !, '$bexprs'(Es, Ns), '$card'(Ns, 0, Is, N).
'$bexpr'(X^E, N) :- !, '$bexpr'(E, A), '$bool_var'(X, I), '$bdd_restrict'(A, I, 0, A0), '$bdd_restrict'(A, I, 1, A1), '$bdd_ite'(A0, 1, A1, N).
'$bexpr'(E, _) :- throw(error(type_error(clpb_expression, E), sat/1)).
'$bors'([], 0).
'$bors'([E|Es], N) :- '$bexpr'(E, X), '$bors'(Es, Y), '$bdd_ite'(X, 1, Y, N).
'$bands'([], 1).
'$bands'([E|Es], N) :- '$bexpr'(E, X), '$bands'(Es, Y), '$bdd_and'(X, Y, N).
'$bexprs'([], []).
'$bexprs'([E|Es], [N|Ns]) :- '$bexpr'(E, N), '$bexprs'(Es, Ns).
'$card'(Ns, K, Is, N) :- '$card_memo'(Ns, K, Is, N, t, _).
'$card_memo'([], K, Is, N, M, M) :- ( '$card_in'(Is, K) -> N = 1 ; N = 0 ).
'$card_memo'([X|Xs], K, Is, N, M0, M) :- length(Xs, L), ( get_assoc(L-K, M0, N0) -> N = N0, M = M0 ; K1 is K + 1, '$card_memo'(Xs, K, Is, A, M0, M1), '$card_memo'(Xs, K1, Is, B, M1, M2), '$bdd_ite'(X, B, A, N), put_assoc(L-K, M2, N, M) ).
'$card_in'([I|Is], K) :- ( I = L-H -> ( K >= L, K =< H -> true ; '$card_in'(Is, K) ) ; I =:= K -> true ; '$card_in'(Is, K) ).
% A root that was merged into another one forwards to it, so wakeups queued
% by the same unification still reach the current diagram.
'$root'(R0, R) :- arg(1, R0, N), ( N == fwd -> arg(2, R0, R1), '$root'(R1, R) ; R = R0 ).
'$roots'([], []).
'$roots'([V|Vs], Rs) :- get_attr(V, clpb, b(_, R0)), '$root'(R0, R), '$roots'(Vs, Rs1), ( '$root_memq'(Rs1, R) -> Rs = Rs1 ; Rs = [R|Rs1] ).
'$root_memq'([X|Xs], R) :- arg(1, R, N), arg(2, R, Vs), ( arg(1, X, M), arg(2, X, Ws), N == M, Vs == Ws -> true ; '$root_memq'(Xs, R) ).
'$root_vars'([], []).
'$root_vars'([R|Rs], Vs) :- arg(2, R, V1), '$root_vars'(Rs, V2), append(V1, V2, Vs).
'$combine'([], N, N).
'$combine'([R|Rs], N0, N) :- arg(1, R, B), '$bdd_and'(B, N0, N1), '$combine'(Rs, N1, N).
'$live'(Vs0, Vs) :- term_variables(Vs0, Vs).
sat(E) :- '$bdd_init', term_variables(E, Vs0), '$bexpr'(E, N0), '$conj'(Vs0, N0, N, Rs), N \== 0, '$store'(Rs, N).
'$conj'(Vs0, N0, N, Rs) :- '$bool_vars'(Vs0), '$roots'(Vs0, Rs), '$combine'(Rs, N0, N).
'$bool_vars'([]).
'$bool_vars'([V|Vs]) :- '$bool_var'(V, _), '$bool_vars'(Vs).
'$store'(Rs, N) :- '$root_vars'(Rs, Vs0), '$live'(Vs0, Vs), R = root(N, Vs), '$forward'(Rs, R), '$set_root'(Vs, R), '$forced'(Vs, N, Fs), '$apply'(Fs).
'$forward'([], _).
'$forward'([R0|Rs], R) :- setarg(1, R0, fwd), setarg(2, R0, R), '$forward'(Rs, R).
'$set_root'([], _).
'$set_root'([V|Vs], R) :- get_attr(V, clpb, b(I, _)), put_attr(V, clpb, b(I, R)), '$set_root'(Vs, R).
'$forced'([], _, []).
'$forced'([V|Vs], N, Fs) :- get_attr(V, clpb, b(I, _)), ( '$bdd_restrict'(N, I, 0, 0) -> Fs = [V=1|Fs1] ; '$bdd_restrict'(N, I, 1, 0) -> Fs = [V=0|Fs1] ; Fs = Fs1 ), '$forced'(Vs, N, Fs1).
'$apply'([]).
'$apply'([V=B|Fs]) :- V = B, '$apply'(Fs).
attr_unify_hook(clpb, b(I, R0), Y) :- '$bdd_init', '$root'(R0, R), arg(1, R, N), arg(2, R, Vs),
    ( ( Y == 0 ; Y == 1 ) -> '$bdd_restrict'(N, I, Y, M), M \== 0, '$live'(Vs, Vs1), setarg(1, R, M), setarg(2, R, Vs1), '$forced'(Vs1, M, Fs), '$apply'(Fs)
    ; attvar(Y), get_attr(Y, clpb, b(J, S0)) -> ( I =:= J -> true ; '$root'(S0, S), arg(1, S, N2), '$bdd_and'(N, N2, A), '$bdd_mk'(I, 0, 1, X1), '$bdd_mk'(J, 0, 1, X2), '$bdd_not'(X2, NX2), '$bdd_ite'(X1, X2, NX2, Eq), '$bdd_and'(A, Eq, C), '$bdd_restrict'(C, I, 0, C0), '$bdd_restrict'(C, I, 1, C1), '$bdd_ite'(C0, 1, C1, D), D \== 0, ( R == S -> Rs = [R] ; Rs = [R, S] ), '$store'(Rs, D) )
    ; var(Y) -> put_attr(Y, clpb, b(I, R)) ; fail ).
attribute_goals(clpb, V, [sat(E)]) :- get_attr(V, clpb, b(_, R0)), '$root'(R0, R), arg(1, R, N), arg(2, R, Vs), '$live'(Vs, Ws), '$var_map'(Ws, Map), '$bdd_expr'(N, Map, E), E \== 1, !.
attribute_goals(clpb, _, []).
'$var_map'([], []).
'$var_map'([V|Vs], M) :- ( get_attr(V, clpb, b(I, _)) -> M = [I-V|M1] ; M = M1 ), '$var_map'(Vs, M1).
'$bdd_expr'(0, _, 0) :- !.
'$bdd_expr'(1, _, 1) :- !.
'$bdd_expr'(n(_, I, L, H), Map, E) :- memberchk(I-V, Map), '$bdd_expr'(L, Map, EL), '$bdd_expr'(H, Map, EH),
    ( EL == 0, EH == 1 -> E = V ; EL == 1, EH == 0 -> E = ~V ; EL == 0 -> E = V * EH ; EH == 0 -> E = ~V * EL ; EH == 1 -> E = V + EL ; EL == 1 -> E = ~V + EH ; E = V * EH + ~V * EL ).
taut(E, T) :- '$bdd_init', term_variables(E, Vs), \+ \+ ( '$taut'(E, Vs, T0), nb_setval('$taut', T0) ), nb_getval('$taut', T1), T1 \== unknown, T = T1.
'$taut'(E, Vs, T) :- '$bexpr'(E, N), '$bdd_not'(N, NN), '$conj'(Vs, N, A, _), '$conj'(Vs, NN, B, _), ( B == 0 -> T = 1 ; A == 0 -> T = 0 ; T = unknown ).
sat_count(E, C) :- '$bdd_init', term_variables(E, Vs), \+ \+ ( '$bexpr'(E, N0), '$conj'(Vs, N0, N, Rs), '$root_vars'(Rs, All0), '$live'(All0, All), '$var_map'(All, Map), pairs_keys(Map, Is0), sort(Is0, Is), '$count'(N, Is, C0), nb_setval('$count', C0) ), nb_getval('$count', C).
'$count'(N, Is, C) :- '$cnt'(N, Is, C, t, _).
'$cnt'(0, _, 0, M, M) :- !.
'$cnt'(1, Is, C, M, M) :- !, length(Is, K), C is 2 ^ K.
'$cnt'(n(I, V, L, H), [J|Js], C, M0, M) :- ( J < V -> '$cnt'(n(I, V, L, H), Js, C1, M0, M), C is 2 * C1 ; get_assoc(I, M0, C0) -> C = C0, M = M0 ; '$cnt'(L, Js, A, M0, M1), '$cnt'(H, Js, B, M1, M2), C is A + B, put_assoc(I, M2, C, M) ).
bdd_size(E, S) :- '$bdd_init', \+ \+ ( '$bexpr'(E, N), '$nodes'(N, t, T), assoc_to_keys(T, Ks), length(Ks, S0), nb_setval('$count', S0) ), nb_getval('$count', S).
'$nodes'(0, T, T) :- !.
'$nodes'(1, T, T) :- !.
'$nodes'(n(I, _, L, H), T0, T) :- ( get_assoc(I, T0, _) -> T = T0 ; put_assoc(I, T0, x, T1), '$nodes'(L, T1, T2), '$nodes'(H, T2, T) ).
labeling(Vs) :- '$label_bools'(Vs).
'$label_bools'([]).
'$label_bools'([V|Vs]) :- ( V = 0 ; V = 1 ), '$label_bools'(Vs).
