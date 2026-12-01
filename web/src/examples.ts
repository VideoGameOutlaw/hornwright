export interface Example { name: string; program: string; query: string; note: string }
export const EXAMPLES: Example[] = [
  { name: "A family line", note: "Each generation asks the same question of the next. Two clauses for ancestor/2 leave an untried branch at every step.", query: "ancestor(maud, Who)",
    program: `% Who descends from whom
parent(maud, henry).
parent(henry, joan).
parent(henry, richard).
parent(joan, sancha).

ancestor(X, Y) :- parent(X, Y).
ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).
` },
  { name: "Cut", note: "max/3 commits with a cut: the second clause is marked as cut away, not merely untried.", query: "member(X, [3,7]), max(X, 5, M)",
    program: `max(X, Y, X) :- X >= Y, !.
max(_, Y, Y).

member(X, [X|_]).
member(X, [_|T]) :- member(X, T).
` },
  { name: "Append, backwards", note: "Run append/3 with an unknown split: every way to divide the list is one branch.", query: "append(Front, Back, [a,b,c])",
    program: `append([], L, L).
append([H|T], L, [H|R]) :- append(T, L, R).
` },
  { name: "Negation", note: "A goal under \\\\+ is proved in its own subtree; success there makes the negation fail.", query: "bachelor(X)",
    program: `man(edmund).
man(thomas).
man(piers).
married(edmund).

bachelor(X) :- man(X), \\+ married(X).
` },
  { name: "If-then-else", note: "The condition may leave choices behind; the arrow cuts them away.", query: "member(X, [1,8]), size(X, S)",
    program: `size(X, S) :- ( X > 5 -> S = large ; S = small ).

member(X, [X|_]).
member(X, [_|T]) :- member(X, T).
` },
  { name: "Four queens", note: "A permutation search: wrong placements fail, the tree shows how much is thrown away.", query: "queens([1,2,3,4], Qs)",
    program: `queens(Ns, Qs) :- place(Ns, [], Qs).

place([], Qs, Qs).
place(Ns, Safe, Qs) :-
    select(Q, Ns, Rest), \\+ attack(Q, Safe, 1),
    place(Rest, [Q|Safe], Qs).

attack(Q, [P|_], D) :- Q =:= P + D.
attack(Q, [P|_], D) :- Q =:= P - D.
attack(Q, [_|Ps], D) :- D1 is D + 1, attack(Q, Ps, D1).

select(X, [X|T], T).
select(X, [H|T], [H|R]) :- select(X, T, R).
` },
  { name: "Exceptions", note: "throw/1 unwinds to the nearest catch/3 whose pattern matches the ball.", query: "catch(check([3, -1, 4]), negative(N), true)",
    program: `check([]).
check([X|Xs]) :- test(X), check(Xs).

test(X) :- X >= 0.
test(X) :- X < 0, throw(negative(X)).
` },
];
export const SUDOKUS: [string, string][] = [
  ["Gentle", "530070000600195000098000060800060003400803001700020006060000280000419005000080079"],
  ["Steady", "000260701680070090190004500820100040004602900050003028009300074040050036703018000"],
  ["Needs guessing", "800000000003600000070090200050007000000045700000100030001000068008500010090000400"],
];
