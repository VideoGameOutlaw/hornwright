:- use_module(library(clpfd)).
:- initialization(main).
queens(N, Qs) :- length(Qs, N), Qs ins 1..N, safe(Qs), labeling([ff], Qs).
safe([]).
safe([Q|Qs]) :- na(Q, Qs, 1), safe(Qs).
na(_, [], _).
na(Q, [P|Ps], D) :- Q #\= P, Q #\= P + D, Q #\= P - D, E is D + 1, na(Q, Ps, E).
smm(V) :- V = [S, E, N, D, M, O, R, Y], V ins 0..9, all_different(V), S * 1000 + E * 100 + N * 10 + D + M * 1000 + O * 100 + R * 10 + E #= M * 10000 + O * 1000 + N * 100 + E * 10 + Y, S #\= 0, M #\= 0, label(V).
sudoku(Rows) :- append(Rows, Vs), Vs ins 1..9, all(Rows), transpose(Rows, Cols), all(Cols), Rows = [A, B, C, D, E, F, G, H, I], blocks(A, B, C), blocks(D, E, F), blocks(G, H, I), labeling([ff], Vs).
all([]).
all([R|Rs]) :- all_distinct(R), all(Rs).
blocks([], [], []).
blocks([A, B, C|X], [D, E, F|Y], [G, H, I|Z]) :- all_distinct([A, B, C, D, E, F, G, H, I]), blocks(X, Y, Z).
p([[_, _, _, _, _, _, _, 1, _], [4, _, _, _, _, _, _, _, _], [_, 2, _, _, _, _, _, _, _], [_, _, _, _, 5, _, 4, _, 7], [_, _, 8, _, _, _, 3, _, _], [_, _, 1, _, 9, _, _, _, _], [3, _, _, 4, _, _, 2, _, _], [_, 5, _, 1, _, _, _, _, _], [_, _, _, 8, _, 6, _, _, _]]).
q([[8, _, _, _, _, _, _, _, _], [_, _, 3, 6, _, _, _, _, _], [_, 7, _, _, 9, _, 2, _, _], [_, 5, _, _, _, 7, _, _, _], [_, _, _, _, 4, 5, 7, _, _], [_, _, _, 1, _, _, _, 3, _], [_, _, 1, _, _, _, _, 6, 8], [_, _, 8, 5, _, _, _, 1, _], [_, 9, _, _, _, _, 4, _, _]]).
b(send_more_money, smm(_)).
b(queens20_ff, queens(20, _)).
b(queens8_all, (findall(Q, queens(8, Q), L), length(L, 92))).
b(sudoku_17_clues, (p(R), sudoku(R))).
b(sudoku_hard, (q(R), sudoku(R))).
main :- ( b(N, G), statistics(cputime, T0), ( once(G) -> S = ok ; S = failed ), statistics(cputime, T1), T is T1 - T0, format("~w~t~20|~t~d~28| ms  ~w~n", [N, T, S]), fail ; true ).
