isort([], []).
isort([X|Xs], S) :- isort(Xs, S0), insert(S0, X, S).
insert([], X, [X]).
insert([Y|Ys], X, [X,Y|Ys]) :- X =< Y, !.
insert([Y|Ys], X, [Y|Zs]) :- insert(Ys, X, Zs).
