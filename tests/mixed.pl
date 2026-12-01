% A little of everything; run normally and with the collector at every call.
:- use_module(library(clpfd)).
:- use_module(library(clpb)).
:- table path/2, fib/2.
edge(a, b). edge(b, c). edge(c, a). edge(c, d).
path(X, Y) :- path(X, Z), edge(Z, Y).
path(X, Y) :- edge(X, Y).
fib(0, 0).
fib(1, 1).
fib(N, F) :- N > 1, A is N - 1, B is N - 2, fib(A, X), fib(B, Y), F is X + Y.
nrev([], []).
nrev([H|T], R) :- nrev(T, S), append(S, [H], R).
qs([], []).
qs([H|T], S) :- partition([X] >> (X < H), T, A, B), qs(A, SA), qs(B, SB), append(SA, [H|SB], S).
fact(0, 1) :- !.
fact(N, F) :- M is N - 1, fact(M, G), F is N * G.
:- dynamic(counter/1).
counter(0).
tick(N) :- ( N =:= 0 -> true ; retract(counter(C)), D is C + 1, assertz(counter(D)), M is N - 1, tick(M) ).
expr(X) --> term(X0), expr_rest(X0, X).
expr_rest(A, X) --> "+", !, term(T), { B is A + T }, expr_rest(B, X).
expr_rest(A, X) --> "-", !, term(T), { B is A - T }, expr_rest(B, X).
expr_rest(X, X) --> [].
term(X) --> factor(X0), term_rest(X0, X).
term_rest(A, X) --> "*", !, factor(T), { B is A * T }, term_rest(B, X).
term_rest(X, X) --> [].
factor(X) --> "(", !, expr(X), ")".
factor(X) --> digits(Ds), { Ds = [_|_], number_codes(X, Ds) }.
digits([D|T]) --> [D], { D >= 0'0, D =< 0'9 }, !, digits(T).
digits([]) --> [].
queens(N, Qs) :- length(Qs, N), Qs ins 1..N, safe(Qs), labeling([ff], Qs).
safe([]).
safe([Q|Qs]) :- no_attack(Q, Qs, 1), safe(Qs).
no_attack(_, [], _).
no_attack(Q, [P|Ps], D) :- Q #\= P, Q #\= P + D, Q #\= P - D, E is D + 1, no_attack(Q, Ps, E).
many(A, B, C, D, E, F, G, H) :- X1 = f(A), p(X1), X2 = f(B), p(X2), X3 = f(C), p(X3), X4 = f(D), p(X4), X5 = f(E), p(X5), q(X1, X2, X3, X4, X5), p(F), p(G), p(H), q(X5, X4, X3, X2, X1).
p(_).
q(f(A), f(B), f(C), f(D), f(E)) :- print([A, B, C, D, E]), nl.
wide(L) :- L = [A, B, C, D, E, F, G, H, I, J, K, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, A1, B1, C1, D1, E1, F1, G1, H1, I1, J1, K1, M1, N1, O1, P1, Q1, R1, S1, T1, U1, V1, W1, X1, Y1, Z1, A2, B2, C2, D2, E2, F2, G2, H2, I2, J2, K2, M2, N2, O2, P2, Q2, R2, S2, T2, U2],
    numlist(1, 70, L), p(x), q1([A, B, C, D, E, F, G, H, I, J]), q1([K, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, A1, B1, C1, D1, E1, F1]), ( fail ; q1([G1, H1, I1, J1, K1, M1, N1, O1, P1, Q1, R1, S1, T1, U1, V1, W1, X1, Y1, Z1]) ), q1([A2, B2, C2, D2, E2, F2, G2, H2, I2, J2, K2, M2, N2, O2, P2, Q2, R2, S2, T2, U2]).
q1(L) :- sum_list(L, S), print(S), nl.
main :-
    numlist(1, 25, L), nrev(L, R), print(R), nl, qs([3, 1, 4, 1, 5, 9, 2, 6], S), print(S), nl,
    findall(X-Y, path(X, Y), Ps0), msort(Ps0, Ps), print(Ps), nl, fib(90, F), print(F), nl, fact(60, Fa), print(Fa), nl,
    tick(40), counter(C), print(C), nl, atom_codes('2*(3+4)-5*6', Cs), phrase(expr(V), Cs), print(V), nl,
    queens(6, Q), print(Q), nl, ( member(N, [1, 2, 3, 4]), freeze(Z, Z > 2), Z = N -> print(Z) ; print(none) ), nl,
    many(1, "s", 2.5, 1r3, 100000000000000000000, g, h, i), wide(_),
    catch(( member(M, [1, 2, 3]), M > 1, throw(found(M, [M, M])) ), found(B, K), ( print(B-K), nl )),
    ( setof(A-Bs, setof(W, member(A-W, [x-2, y-1, x-1]), Bs), G), print(G), nl, fail ; true ),
    findall(I-J, ( sat(I + J), labeling([I, J]) ), Sat), print(Sat), nl,
    with_output_to(string(Str), ( write(hello), write(' '), write(world) )), string_length(Str, SL), print(SL), nl,
    b_setval(v, f(H)), H = deep(L), b_getval(v, BV), print(BV), nl, T = t(1, 2, 3), ( setarg(2, T, changed), print(T), nl, fail ; print(T), nl ),
    dif(DX, DY), DX = f(E1), DY = f(E2), E1 = 1, ( E2 = 1 -> print(same) ; print(differ) ), nl,
    list_to_assoc([k-1, a-2, z-3], As), put_assoc(m, As, 4, As2), assoc_to_list(As2, AL), print(AL), nl,
    reset(( shift(one), shift(two), print(end), nl ), Ball, Cont), print(Ball), nl, reset(Cont, Ball2, Cont2), print(Ball2), nl, call(Cont2),
    copy_term([X9, Y9, X9], CT), CT = [1, 2, O9], print(O9), nl, ( X9 = Y9 -> true ; true ), forall(nth1(Ix, [a, b], El), ( print(Ix-El), nl )).
