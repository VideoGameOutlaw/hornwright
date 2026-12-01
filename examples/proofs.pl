% Writes the proofs shown on the page: hornwright examples/proofs.pl -g true
:- consult('examples/family.pl'), consult('examples/sorting.pl'), consult('examples/talk.pl').
:- initialization(main).
key(N, G, L) :- proof_json(G, J), format("\"~w\": ~w", [N, J]), ( L == last -> nl ; write(','), nl ).
main :- write('{'), nl, key('Maud is an ancestor of Sancha', ancestor(maud, sancha), more), key('Sorting three numbers', isort([3, 1, 2], _), more),
    key('Parsing a sentence', parse([the, old, carver, cuts, some, blocks], _), last), write('}'), nl.
