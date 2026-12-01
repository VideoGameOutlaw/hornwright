% Lists, pairs, ordered sets, higher-order predicates.
append([], L, L).
append([H|T], L, [H|R]) :- append(T, L, R).
append(Ls, L) :- '$append_all'(Ls, L).
'$append_all'([], []).
'$append_all'([L|Ls], As) :- append(L, Ws, As), '$append_all'(Ls, Ws).
member(X, [Y|Ys]) :- '$member'(Ys, X, Y).
'$member'(_, X, X).
'$member'([Y|Ys], X, _) :- '$member'(Ys, X, Y).
memberchk(X, L) :- member(X, L), !.
length(L, N) :- '$list_kind'(L, K, M),
    ( K =:= 0 -> '$len_int'(N), N = M
    ; K =:= 1 -> '$len_int'(N), ( integer(N) -> ( N >= M -> '$len_tail'(L, M, N) ; N < 0 -> throw(error(domain_error(not_less_than_zero, N), length/2)) ; fail ) ; '$list_tail'(L, T), ( T == N -> throw(error(resource_error(infinite_list), length/2)) ; '$len_enum'(L, M, N) ) )
    ; K =:= 3 -> throw(error(type_error(list, L), length/2)) ; throw(error(type_error(list, L), length/2)) ).
'$len_int'(N) :- ( var(N) -> true ; integer(N) -> true ; throw(error(type_error(integer, N), length/2)) ).
'$list_tail'(L, T) :- ( nonvar(L) -> L = [_|R], '$list_tail'(R, T) ; T = L ).
'$len_tail'(L, M, N) :- '$list_tail'(L, T), K is N - M, '$n_vars'(K, T).
'$n_vars'(K, L) :- ( K =:= 0 -> L = [] ; L = [_|T], K1 is K - 1, '$n_vars'(K1, T) ).
'$len_enum'(L, M, N) :- '$list_tail'(L, T), '$len_from'(T, M, N).
'$len_from'([], N, N).
'$len_from'([_|T], M, N) :- M1 is M + 1, '$len_from'(T, M1, N).
reverse(L, R) :- '$reverse'(L, [], R).
'$reverse'([], R, R).
'$reverse'([X|Xs], A, R) :- '$reverse'(Xs, [X|A], R).
nth0(I, L, E) :- integer(I), !, I >= 0, '$nth'(I, L, E).
nth0(I, L, E) :- var(I), '$nth_var'(L, E, 0, I).
nth1(I, L, E) :- integer(I), !, I >= 1, I0 is I - 1, '$nth'(I0, L, E).
nth1(I, L, E) :- var(I), '$nth_var'(L, E, 1, I).
'$nth'(I, [X|Xs], E) :- ( I =:= 0 -> E = X ; I1 is I - 1, '$nth'(I1, Xs, E) ).
'$nth_var'([X|Xs], E, B, I) :- '$nth_var'(Xs, X, E, B, I).
'$nth_var'(_, E, E, B, B).
'$nth_var'([X|Xs], _, E, B, I) :- B1 is B + 1, '$nth_var'(Xs, X, E, B1, I).
nth0(I, L, E, R) :- integer(I), !, I >= 0, '$nth_del'(I, L, E, R).
nth0(I, L, E, R) :- var(I), '$nth_gen'(L, E, R, 0, I).
nth1(I, L, E, R) :- integer(I), !, I0 is I - 1, nth0(I0, L, E, R).
nth1(I, L, E, R) :- nth0(I0, L, E, R), I is I0 + 1.
'$nth_del'(0, [X|Xs], X, Xs) :- !.
'$nth_del'(I, [X|Xs], E, [X|R]) :- I1 is I - 1, '$nth_del'(I1, Xs, E, R).
'$nth_gen'([X|Xs], X, Xs, B, B).
'$nth_gen'([X|Xs], E, [X|R], B, I) :- B1 is B + 1, '$nth_gen'(Xs, E, R, B1, I).
last([X], X) :- !.
last([_|Xs], X) :- last(Xs, X).
select(X, [X|T], T).
select(X, [H|T], [H|R]) :- select(X, T, R).
selectchk(X, L, R) :- select(X, L, R), !.
select(X, Xs, Y, Ys) :- '$select4'(Xs, X, Y, Ys).
'$select4'([X|T], X, Y, [Y|T]).
'$select4'([H|T], X, Y, [H|T2]) :- '$select4'(T, X, Y, T2).
exclude(P, L, R) :- '$exclude'(L, P, R).
'$exclude'([], _, []).
'$exclude'([X|Xs], P, R) :- ( call(P, X) -> R = R1 ; R = [X|R1] ), '$exclude'(Xs, P, R1).
include(P, L, R) :- '$include'(L, P, R).
'$include'([], _, []).
'$include'([X|Xs], P, R) :- ( call(P, X) -> R = [X|R1] ; R = R1 ), '$include'(Xs, P, R1).
partition(P, L, I, O) :- '$partition'(L, P, I, O).
'$partition'([], _, [], []).
'$partition'([X|Xs], P, I, O) :- ( call(P, X) -> I = [X|I1], O = O1 ; I = I1, O = [X|O1] ), '$partition'(Xs, P, I1, O1).
maplist(P, L) :- '$map'(L, P).
'$map'([], _).
'$map'([X|Xs], P) :- call(P, X), '$map'(Xs, P).
maplist(P, L, M) :- '$map'(L, M, P).
'$map'([], [], _).
'$map'([X|Xs], [Y|Ys], P) :- call(P, X, Y), '$map'(Xs, Ys, P).
maplist(P, L, M, N) :- '$map'(L, M, N, P).
'$map'([], [], [], _).
'$map'([X|Xs], [Y|Ys], [Z|Zs], P) :- call(P, X, Y, Z), '$map'(Xs, Ys, Zs, P).
maplist(P, L, M, N, O) :- '$map'(L, M, N, O, P).
'$map'([], [], [], [], _).
'$map'([X|Xs], [Y|Ys], [Z|Zs], [U|Us], P) :- call(P, X, Y, Z, U), '$map'(Xs, Ys, Zs, Us, P).
foldl(P, L, A, B) :- '$foldl'(L, P, A, B).
'$foldl'([], _, A, A).
'$foldl'([X|Xs], P, A, B) :- call(P, X, A, C), '$foldl'(Xs, P, C, B).
foldl(P, L, M, A, B) :- '$foldl'(L, M, P, A, B).
'$foldl'([], [], _, A, A).
'$foldl'([X|Xs], [Y|Ys], P, A, B) :- call(P, X, Y, A, C), '$foldl'(Xs, Ys, P, C, B).
delete([], _, []).
delete([X|Xs], E, R) :- ( X \= E -> R = [X|R1] ; R = R1 ), delete(Xs, E, R1).
subtract([], _, []).
subtract([X|Xs], L, R) :- ( memberchk(X, L) -> R = R1 ; R = [X|R1] ), subtract(Xs, L, R1).
intersection([], _, []).
intersection([X|Xs], L, R) :- ( memberchk(X, L) -> R = [X|R1] ; R = R1 ), intersection(Xs, L, R1).
union([], L, L).
union([X|Xs], L, R) :- ( memberchk(X, L) -> R = R1 ; R = [X|R1] ), union(Xs, L, R1).
list_to_set(L, S) :- '$lts'(L, [], S).
'$lts'([], _, []).
'$lts'([X|Xs], Seen, R) :- ( '$eq_mem'(X, Seen) -> R = R1 ; R = [X|R1] ), '$lts'(Xs, [X|Seen], R1).
'$eq_mem'(X, [Y|Ys]) :- ( X == Y -> true ; '$eq_mem'(X, Ys) ).
sum_list(L, S) :- '$sum'(L, 0, S).
sumlist(L, S) :- '$sum'(L, 0, S).
'$sum'([], S, S).
'$sum'([X|Xs], A, S) :- B is A + X, '$sum'(Xs, B, S).
max_list([X|Xs], M) :- '$max'(Xs, X, M).
'$max'([], M, M).
'$max'([X|Xs], A, M) :- B is max(A, X), '$max'(Xs, B, M).
min_list([X|Xs], M) :- '$min'(Xs, X, M).
'$min'([], M, M).
'$min'([X|Xs], A, M) :- B is min(A, X), '$min'(Xs, B, M).
max_member(M, [X|Xs]) :- '$maxm'(Xs, X, M).
'$maxm'([], M, M).
'$maxm'([X|Xs], A, M) :- ( X @> A -> '$maxm'(Xs, X, M) ; '$maxm'(Xs, A, M) ).
min_member(M, [X|Xs]) :- '$minm'(Xs, X, M).
'$minm'([], M, M).
'$minm'([X|Xs], A, M) :- ( X @< A -> '$minm'(Xs, X, M) ; '$minm'(Xs, A, M) ).
numlist(L, H, R) :- ( L > H -> R = [] ; R = [L|T], L1 is L + 1, numlist(L1, H, T) ).
permutation([], []).
permutation(L, [X|Xs]) :- select(X, L, R), permutation(R, Xs).
flatten(T, F) :- '$flatten'(T, [], F0), !, F = F0.
'$flatten'(V, T, [V|T]) :- var(V), !.
'$flatten'([], T, T) :- !.
'$flatten'([X|Xs], T, F) :- !, '$flatten'(X, F1, F), '$flatten'(Xs, T, F1).
'$flatten'(X, T, [X|T]).
pairs_keys_values([], [], []).
pairs_keys_values([K-V|T], [K|Ks], [V|Vs]) :- pairs_keys_values(T, Ks, Vs).
pairs_keys([], []).
pairs_keys([K-_|T], [K|Ks]) :- pairs_keys(T, Ks).
pairs_values([], []).
pairs_values([_-V|T], [V|Vs]) :- pairs_values(T, Vs).
transpose_pairs(P, T) :- '$flip'(P, F), keysort(F, T).
'$flip'([], []).
'$flip'([K-V|T], [V-K|R]) :- '$flip'(T, R).
group_pairs_by_key([], []).
group_pairs_by_key([K-V|T], [K-[V|Vs]|R]) :- '$same_key'(T, K, Vs, Rest), group_pairs_by_key(Rest, R).
'$same_key'([K1-V|T], K, Vs, R) :- K1 == K, !, Vs = [V|Vs1], '$same_key'(T, K, Vs1, R).
'$same_key'(R, _, [], R).
list_to_ord_set(L, S) :- sort(L, S).
ord_union([], L, L).
ord_union([X|Xs], Ys, R) :- '$ord_union'(Ys, X, Xs, R).
'$ord_union'([], X, Xs, [X|Xs]).
'$ord_union'([Y|Ys], X, Xs, R) :- compare(O, X, Y), '$ord_union'(O, X, Xs, Y, Ys, R).
'$ord_union'(<, X, Xs, Y, Ys, [X|R]) :- '$ord_union'(Xs, Y, Ys, R).
'$ord_union'(>, X, Xs, Y, Ys, [Y|R]) :- '$ord_union'(Ys, X, Xs, R).
'$ord_union'(=, X, Xs, _, Ys, [X|R]) :- ord_union(Xs, Ys, R).
ord_union(Ls, S) :- append(Ls, L), sort(L, S).
ord_subtract([], _, []).
ord_subtract([X|Xs], Ys, R) :- '$ord_sub'(Ys, X, Xs, R).
'$ord_sub'([], X, Xs, [X|Xs]).
'$ord_sub'([Y|Ys], X, Xs, R) :- compare(O, X, Y), ( O = (<) -> R = [X|R1], ord_subtract(Xs, [Y|Ys], R1) ; O = (>) -> '$ord_sub'(Ys, X, Xs, R) ; ord_subtract(Xs, Ys, R) ).
ord_intersection([], _, []).
ord_intersection([X|Xs], Ys, R) :- '$ord_int'(Ys, X, Xs, R).
'$ord_int'([], _, _, []).
'$ord_int'([Y|Ys], X, Xs, R) :- compare(O, X, Y), ( O = (<) -> ord_intersection(Xs, [Y|Ys], R) ; O = (>) -> '$ord_int'(Ys, X, Xs, R) ; R = [X|R1], ord_intersection(Xs, Ys, R1) ).
ord_memberchk(X, [Y|Ys]) :- compare(O, X, Y), ( O = (=) -> true ; O = (>), ord_memberchk(X, Ys) ).
ord_insert(S, E, R) :- ord_union(S, [E], R).
ord_add_element(S, E, R) :- ord_union(S, [E], R).
ord_del_element(S, E, R) :- ord_subtract(S, [E], R).
ord_subset(A, B) :- ord_subtract(A, B, []).
ord_disjoint(A, B) :- ord_intersection(A, B, []).
ord_empty([]).
predsort(P, L, S) :- length(L, N), ( N < 2 -> '$ps_small'(L, S) ; '$predsort'(P, N, L, _, S) ).
'$ps_small'([], []).
'$ps_small'([X], [X]).
'$predsort'(P, 2, [X1, X2|L], L, R) :- !, call(P, D, X1, X2), '$ps2'(D, X1, X2, R).
'$predsort'(_, 1, [X|L], L, [X]) :- !.
'$predsort'(_, 0, L, L, []) :- !.
'$predsort'(P, N, L1, L3, R) :- N1 is N // 2, N2 is N - N1, '$predsort'(P, N1, L1, L2, R1), '$predsort'(P, N2, L2, L3, R2), '$predmerge'(P, R1, R2, R).
'$ps2'(<, X, Y, [X, Y]).
'$ps2'(=, X, _, [X]).
'$ps2'(>, X, Y, [Y, X]).
'$predmerge'(_, [], R, R) :- !.
'$predmerge'(_, R, [], R) :- !.
'$predmerge'(P, [H1|T1], [H2|T2], R) :- call(P, D, H1, H2), !, '$predmerge_'(D, P, H1, H2, T1, T2, R).
'$predmerge_'(<, P, H1, H2, T1, T2, [H1|R]) :- '$predmerge'(P, T1, [H2|T2], R).
'$predmerge_'(=, P, H1, _, T1, T2, [H1|R]) :- '$predmerge'(P, T1, T2, R).
'$predmerge_'(>, P, H1, H2, T1, T2, [H2|R]) :- '$predmerge'(P, [H1|T1], T2, R).
subseq([], []).
subseq([X|Xs], [X|Ys]) :- subseq(Xs, Ys).
subseq([_|Xs], Ys) :- subseq(Xs, Ys).
transpose([], []).
transpose([[]|_], []) :- !.
transpose(M, [H|T]) :- '$heads'(M, H, R), transpose(R, T).
'$heads'([], [], []).
'$heads'([[X|Xs]|M], [X|H], [Xs|R]) :- '$heads'(M, H, R).
