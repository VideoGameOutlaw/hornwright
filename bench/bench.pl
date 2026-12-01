% Classic small benchmarks.  Each runs long enough to time; the parser and the
% grammar are this project's own.
:- initialization(main).
app([], L, L).
app([H|T], L, [H|R]) :- app(T, L, R).
nrev([], []).
nrev([H|T], R) :- nrev(T, S), app(S, [H], R).
tak(X, Y, Z, A) :- X =< Y, !, Z = A.
tak(X, Y, Z, A) :- X1 is X - 1, Y1 is Y - 1, Z1 is Z - 1, tak(X1, Y, Z, A1), tak(Y1, Z, X, A2), tak(Z1, X, Y, A3), tak(A1, A2, A3, A).
queens(N, Qs) :- numlist(1, N, Ns), place(Ns, [], Qs).
place([], Qs, Qs).
place(Ns, Safe, Qs) :- sel(Q, Ns, Rest), no_attack(Q, 1, Safe), place(Rest, [Q|Safe], Qs).
sel(X, [X|T], T).
sel(X, [H|T], [H|R]) :- sel(X, T, R).
no_attack(_, _, []).
no_attack(Q, D, [P|Ps]) :- Q =\= P + D, Q =\= P - D, E is D + 1, no_attack(Q, E, Ps).
right_of(X, Y, [Y, X|_]).
right_of(X, Y, [_|T]) :- right_of(X, Y, T).
next_to(X, Y, L) :- right_of(X, Y, L).
next_to(X, Y, L) :- right_of(Y, X, L).
mem(X, [X|_]).
mem(X, [_|T]) :- mem(X, T).
zebra(Owner) :- Hs = [h(_, norwegian, _, _, _), _, h(_, _, _, milk, _), _, _],
    mem(h(red, english, _, _, _), Hs), mem(h(green, _, _, coffee, _), Hs), mem(h(_, spanish, dog, _, _), Hs), mem(h(_, ukrainian, _, tea, _), Hs),
    right_of(h(green, _, _, _, _), h(ivory, _, _, _, _), Hs), mem(h(_, _, snails, _, winston), Hs), mem(h(yellow, _, _, _, kools), Hs),
    next_to(h(_, _, _, _, chesterfield), h(_, _, fox, _, _), Hs), next_to(h(_, _, _, _, kools), h(_, _, horse, _, _), Hs),
    mem(h(_, _, _, juice, lucky), Hs), mem(h(_, japanese, _, _, parliament), Hs), next_to(h(_, norwegian, _, _, _), h(blue, _, _, _, _), Hs), mem(h(_, Owner, zebra, _, _), Hs).
% multiplication puzzle over even and odd digits
odd(1). odd(3). odd(5). odd(7). odd(9).
even(0). even(2). even(4). even(6). even(8).
lefteven(2). lefteven(4). lefteven(6). lefteven(8).
crypt(A, B, C, D, E) :- odd(A), even(B), even(C), even(E), Z1 is (100 * A + 10 * B + C) * E, Z1 >= 1000, T is Z1 // 1000 , lefteven(T), H is Z1 // 100 mod 10, even(H), N is Z1 // 10 mod 10, odd(N), U is Z1 mod 10, even(U),
    lefteven(D), Z2 is (100 * A + 10 * B + C) * D, Z2 >= 100, Z2 < 1000, odd2(Z2), Z3 is Z1 + 10 * Z2, Z3 >= 1000, Q is Z3 mod 10, even(Q).
odd2(Z) :- X is Z // 100, lefteven(X), Y is Z // 10 mod 10, odd(Y), W is Z mod 10, even(W).
d(U + V, X, DU + DV) :- !, d(U, X, DU), d(V, X, DV).
d(U - V, X, DU - DV) :- !, d(U, X, DU), d(V, X, DV).
d(U * V, X, DU * V + U * DV) :- !, d(U, X, DU), d(V, X, DV).
d(U / V, X, (DU * V - U * DV) / (V ^ 2)) :- !, d(U, X, DU), d(V, X, DV).
d(U ^ N, X, DU * N * (U ^ N1)) :- !, integer(N), N1 is N - 1, d(U, X, DU).
d(-U, X, -DU) :- !, d(U, X, DU).
d(exp(U), X, exp(U) * DU) :- !, d(U, X, DU).
d(log(U), X, DU / U) :- !, d(U, X, DU).
d(X, X, 1) :- !.
d(_, _, 0).
deriv :- d((x + 1) * ((x ^ 2 + 2) * (x ^ 3 + 3)), x, _), d(((((x / x) / x) / x) / x) / x, x, _), d(log(log(log(log(x)))), x, _), d(((((x * x) * x) * x) * x) * exp(x), x, _).
% polynomials as sorted lists of Exponent-Coefficient; (1+x+y+z)^n packed in one variable
padd([], Q, Q) :- !.
padd(P, [], P) :- !.
padd([E-A|P], [F-B|Q], R) :- ( E < F -> R = [E-A|R1], padd(P, [F-B|Q], R1) ; E > F -> R = [F-B|R1], padd([E-A|P], Q, R1) ; C is A + B, R = [E-C|R1], padd(P, Q, R1) ).
pmul([], _, []).
pmul([E-A|P], Q, R) :- pscale(Q, E, A, R0), pmul(P, Q, R1), padd(R0, R1, R).
pscale([], _, _, []).
pscale([F-B|Q], E, A, [G-C|R]) :- G is E + F, C is A * B, pscale(Q, E, A, R).
ppow(0, _, [0-1]) :- !.
ppow(N, P, R) :- M is N - 1, ppow(M, P, S), pmul(P, S, R).
poly :- ppow(16, [0-1, 1-1, 100-1, 10000-1], P), length(P, L), L =:= 969.
talk :- phrase(sentence(_), [the, old, patient, carver, cuts, some, patient, old, old, blocks]).
sentence(s(NP, VP)) --> np(N, NP), vp(N, VP).
np(N, np(D, A, X)) --> det(N, D), adjs(A), noun(N, X).
vp(N, vp(V, NP)) --> verb(N, V), np(_, NP).
adjs([A|As]) --> adj(A), adjs(As).
adjs([]) --> [].
det(_, the) --> [the].
det(sing, a) --> [a].
det(plur, some) --> [some].
adj(old) --> [old].
adj(patient) --> [patient].
noun(sing, carver) --> [carver].
noun(plur, block) --> [blocks].
verb(sing, cut) --> [cuts].
verb(plur, cut) --> [cut].
loop(0, _) :- !.
loop(N, G) :- \+ \+ call(G), M is N - 1, loop(M, G).
fib(0, 0).
fib(1, 1).
fib(N, F) :- N > 1, A is N - 1, B is N - 2, fib(A, X), fib(B, Y), F is X + Y.
bench(nrev30, 60000, (numlist(1, 30, L), nrev(L, _))).
bench(tak_24_16_8, 3, tak(24, 16, 8, _)).
bench(queens10_all, 1, (findall(Q, queens(10, Q), Qs), length(Qs, 724))).
bench(zebra, 600, zebra(_)).
bench(crypt, 400, findall(x, crypt(_, _, _, _, _), _)).
bench(deriv, 200000, deriv).
bench(poly_16, 3, poly).
bench(talk, 60000, talk).
bench(fib24, 12, fib(24, _)).
bench(fact_4000, 3, fact(4000, _)).
fact(0, 1) :- !.
fact(N, F) :- M is N - 1, fact(M, G), F is N * G.
main :- format("~w~t~18|~t~w~28|~t~w~42|~t~w~54|~n", [benchmark, ms, inferences, 'million/s']),
    ( bench(Name, N, G), statistics(cputime, T0), statistics(inferences, I0), ( loop(N, G) -> true ; format("~w FAILED~n", [Name]) ), statistics(cputime, T1), statistics(inferences, I1),
      T is T1 - T0, I is I1 - I0, R is I / max(T, 1) / 1000, format("~w~t~18|~t~d~28|~t~d~42|~t~2f~54|~n", [Name, T, I, R]), fail ; true ),
    statistics(gc, GC), statistics(gctime, GT), format("garbage collections: ~d, ~d ms~n", [GC, GT]).
