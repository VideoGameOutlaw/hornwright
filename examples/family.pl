parent(maud, henry).
parent(henry, joan).
parent(henry, richard).
parent(joan, sancha).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).
