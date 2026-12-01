:- module(yall, []).
% Lambda expressions.  Free/[X]>>Goal shares Free; all other variables are
% renamed apart for each call.
'>>'(Ps, G) :- '$lam'(Ps, G, [], G1), call(G1).
'>>'(Ps, G, A) :- '$lam'(Ps, G, [A], G1), call(G1).
'>>'(Ps, G, A, B) :- '$lam'(Ps, G, [A, B], G1), call(G1).
'>>'(Ps, G, A, B, C) :- '$lam'(Ps, G, [A, B, C], G1), call(G1).
'>>'(Ps, G, A, B, C, D) :- '$lam'(Ps, G, [A, B, C, D], G1), call(G1).
'>>'(Ps, G, A, B, C, D, E) :- '$lam'(Ps, G, [A, B, C, D, E], G1), call(G1).
'>>'(Ps, G, A, B, C, D, E, F) :- '$lam'(Ps, G, [A, B, C, D, E, F], G1), call(G1).
'$lam'(Ps0, G0, As, G) :- '$lam_copy'(Ps0, G0, Ps, G1), '$lam_bind'(Ps, As, Rest), ( Rest == [] -> G = G1 ; G1 =.. L0, append(L0, Rest, L1), G =.. L1 ).
'$lam_copy'(Ps0, G0, Ps, G) :- ( nonvar(Ps0), Ps0 = Free/_ -> copy_term_nat(Free-Ps0-G0, Free-(_/Ps)-G) ; copy_term_nat(Ps0-G0, Ps-G) ).
'$lam_bind'([], R, R) :- !.
'$lam_bind'([P|Ps], As, R) :- ( As = [A|As1] -> P = A, '$lam_bind'(Ps, As1, R) ; R = [] ).
