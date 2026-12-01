:- module(ugraphs, []).
% Graphs as sorted lists of Vertex-SortedNeighbours.
vertices_edges_to_ugraph(Vs, Es, G) :- '$ends'(Es, Ends), append(Vs, Ends, All0), sort(All0, All), sort(Es, Es1), '$group'(All, Es1, G).
'$ends'([], []).
'$ends'([A-B|T], [A, B|R]) :- '$ends'(T, R).
'$group'([], _, []).
'$group'([V|Vs], Es, [V-Ns|G]) :- '$take'(Es, V, Ns, Es1), '$group'(Vs, Es1, G).
'$take'([A-B|Es], V, Ns, R) :- A == V, !, Ns = [B|Ns1], '$take'(Es, V, Ns1, R).
'$take'(Es, _, [], Es).
vertices(G, Vs) :- pairs_keys(G, Vs).
edges(G, Es) :- findall(A-B, ( member(A-Ns, G), member(B, Ns) ), Es).
neighbours(V, G, Ns) :- member(V0-Ns0, G), V0 == V, !, Ns = Ns0.
add_edges(G, Es, G2) :- vertices(G, Vs), edges(G, E0), append(E0, Es, E1), vertices_edges_to_ugraph(Vs, E1, G2).
del_edges(G, Es, G2) :- vertices(G, Vs), edges(G, E0), sort(Es, Es1), ord_subtract(E0, Es1, E1), vertices_edges_to_ugraph(Vs, E1, G2).
transpose_ugraph(G, T) :- vertices(G, Vs), findall(B-A, ( member(A-Ns, G), member(B, Ns) ), Es), vertices_edges_to_ugraph(Vs, Es, T).
reachable(V, G, R) :- '$reach'([V], G, [V], R).
'$reach'([], _, R, R).
'$reach'([V|Vs], G, Seen, R) :- ( neighbours(V, G, Ns) -> true ; Ns = [] ), ord_subtract(Ns, Seen, New), ord_union(Seen, New, Seen1), append(New, Vs, Vs1), '$reach'(Vs1, G, Seen1, R).
transitive_closure(G, C) :- findall(V-R, ( member(V-Ns, G), findall(X, ( member(N, Ns), reachable(N, G, Rs), member(X, Rs) ), L), sort(L, R) ), C).
top_sort(G, Order) :- findall(V, ( member(V-_, G), \+ ( member(_-Ns, G), memberchk(V, Ns) ) ), Roots), '$top_sort'(Roots, G, Order).
'$top_sort'([], [], []).
'$top_sort'([V|Vs], G, [V|O]) :- selectchk(V-Ns, G, G1), findall(N, ( member(N, Ns), \+ ( member(_-Ms, G1), memberchk(N, Ms) ) ), New), append(New, Vs, Vs1), '$top_sort'(Vs1, G1, O).
connect_ugraph(G, Start, [Start-Vs|G]) :- Start = '$before', vertices(G, Vs).
sccs(G, Cs) :- vertices(G, Vs), transpose_ugraph(G, T), '$sccs'(Vs, G, T, Cs).
'$sccs'([], _, _, []).
'$sccs'([V|Vs], G, T, [C|Cs]) :- reachable(V, G, A), reachable(V, T, B), ord_intersection(A, B, C), ord_subtract(Vs, C, Vs1), '$sccs'(Vs1, G, T, Cs).
% breadth-first: shortest_path(From, To, Graph, Path, Length)
shortest_path(A, B, G, Path, N) :- '$bfs'([[A]], B, G, [A], R), reverse(R, Path), length(Path, L), N is L - 1.
'$bfs'([[V|P]|_], B, _, _, [V|P]) :- V == B, !.
'$bfs'([[V|P]|Q], B, G, Seen, R) :- ( neighbours(V, G, Ns) -> true ; Ns = [] ), ord_subtract(Ns, Seen, New), ord_union(Seen, New, Seen1), findall([N, V|P], member(N, New), Ps), append(Q, Ps, Q1), '$bfs'(Q1, B, G, Seen1, R).
