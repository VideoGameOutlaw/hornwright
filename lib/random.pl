:- module(random, []).
set_seed(S) :- set_random(seed(S)).
random(L, H, X) :- X is L + random(H - L).
random_member(X, L) :- length(L, N), N > 0, I is random(N), nth0(I, L, X).
random_select(X, L, R) :- length(L, N), N > 0, I is random(N), nth0(I, L, X, R).
random_permutation(L, P) :- '$tag'(L, T), keysort(T, S), pairs_values(S, P).
'$tag'([], []).
'$tag'([X|Xs], [R-X|T]) :- R is random_float, '$tag'(Xs, T).
