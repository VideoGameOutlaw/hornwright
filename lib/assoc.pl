:- module(assoc, []).
% AVL trees: t or t(Key, Value, Balance, Left, Right), Balance in <, -, >.
empty_assoc(t).
get_assoc(K, t(K1, V1, _, L, R), V) :- compare(O, K, K1), '$get_assoc'(O, K, V, V1, L, R).
'$get_assoc'(=, _, V, V, _, _).
'$get_assoc'(<, K, V, _, L, _) :- get_assoc(K, L, V).
'$get_assoc'(>, K, V, _, _, R) :- get_assoc(K, R, V).
put_assoc(K, A, V, B) :- '$put_assoc'(A, K, V, B, _).
'$put_assoc'(t, K, V, t(K, V, -, t, t), yes).
'$put_assoc'(t(K1, V1, B, L, R), K, V, T, Grew) :- compare(O, K, K1), '$put_assoc'(O, K, V, K1, V1, B, L, R, T, Grew).
'$put_assoc'(=, K, V, _, _, B, L, R, t(K, V, B, L, R), no).
'$put_assoc'(<, K, V, K1, V1, B, L, R, T, Grew) :- '$put_assoc'(L, K, V, L1, G), '$avl_rebal'(G, t(K1, V1, B, L, R), left, L1, T, Grew).
'$put_assoc'(>, K, V, K1, V1, B, L, R, T, Grew) :- '$put_assoc'(R, K, V, R1, G), '$avl_rebal'(G, t(K1, V1, B, L, R), right, R1, T, Grew).
'$avl_rebal'(no, t(K, V, B, _, R), left, L, t(K, V, B, L, R), no).
'$avl_rebal'(no, t(K, V, B, L, _), right, R, t(K, V, B, L, R), no).
'$avl_rebal'(yes, t(K, V, B, L0, R0), Side, New, T, Grew) :- ( Side == left -> L = New, R = R0 ; L = L0, R = New ), '$avl_grow'(B, Side, K, V, L, R, T, Grew).
'$avl_grow'(-, left, K, V, L, R, t(K, V, <, L, R), yes).
'$avl_grow'(-, right, K, V, L, R, t(K, V, >, L, R), yes).
'$avl_grow'(<, right, K, V, L, R, t(K, V, -, L, R), no).
'$avl_grow'(>, left, K, V, L, R, t(K, V, -, L, R), no).
'$avl_grow'(<, left, K, V, L, R, T, no) :- '$avl_left'(L, K, V, R, T).
'$avl_grow'(>, right, K, V, L, R, T, no) :- '$avl_right'(R, K, V, L, T).
'$avl_left'(t(K1, V1, <, A, B), K, V, R, t(K1, V1, -, A, t(K, V, -, B, R))).
'$avl_left'(t(K1, V1, >, A, t(K2, V2, B2, B, C)), K, V, R, t(K2, V2, -, t(K1, V1, BL, A, B), t(K, V, BR, C, R))) :- '$avl_dbl'(B2, BL, BR).
'$avl_right'(t(K1, V1, >, A, B), K, V, L, t(K1, V1, -, t(K, V, -, L, A), B)).
'$avl_right'(t(K1, V1, <, t(K2, V2, B2, A, B), C), K, V, L, t(K2, V2, -, t(K, V, BL, L, A), t(K1, V1, BR, B, C))) :- '$avl_dbl'(B2, BL, BR).
'$avl_dbl'(<, -, >).
'$avl_dbl'(>, <, -).
'$avl_dbl'(-, -, -).
list_to_assoc(L, A) :- '$list_to_assoc'(L, t, A).
'$list_to_assoc'([], A, A).
'$list_to_assoc'([K-V|T], A, B) :- ( get_assoc(K, A, _) -> throw(error(domain_error(unique_key_pairs, K), list_to_assoc/2)) ; true ), put_assoc(K, A, V, A1), '$list_to_assoc'(T, A1, B).
ord_list_to_assoc(L, A) :- list_to_assoc(L, A).
assoc_to_list(A, L) :- '$assoc_list'(A, L, []).
'$assoc_list'(t, L, L).
'$assoc_list'(t(K, V, _, L, R), Out, T) :- '$assoc_list'(L, Out, [K-V|M]), '$assoc_list'(R, M, T).
assoc_to_keys(A, Ks) :- assoc_to_list(A, L), pairs_keys(L, Ks).
assoc_to_values(A, Vs) :- assoc_to_list(A, L), pairs_values(L, Vs).
max_assoc(A, K, V) :- assoc_to_list(A, L), last(L, K-V).
min_assoc(A, K, V) :- assoc_to_list(A, [K-V|_]).
del_assoc(K, A, V, B) :- assoc_to_list(A, L), '$del_pair'(L, K, V, L1), list_to_assoc(L1, B).
'$del_pair'([K1-V1|T], K, V, R) :- ( K1 == K -> V = V1, R = T ; R = [K1-V1|R1], '$del_pair'(T, K, V, R1) ).
map_assoc(_, t, t).
map_assoc(P, t(K, V, B, L, R), t(K, W, B, L1, R1)) :- map_assoc(P, L, L1), call(P, V, W), map_assoc(P, R, R1).
