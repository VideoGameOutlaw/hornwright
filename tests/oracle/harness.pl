% Runs the same case files as ref.py and prints the same lines.
:- initialization(main).
:- dynamic('$emitted'/1).
emit(X) :- '$text'(X, A), assertz('$emitted'(A)).
'$text'(T, A) :- copy_term(T, C), term_variables(C, Vs), '$name_vars'(Vs, 0), with_output_to(atom(A), ( current_output(S), '$write'(S, C, o(true, true, true, 0), 1200) )).
'$name_vars'([], _).
'$name_vars'(['$VARNAME'(N)|T], I) :- atom_number(D, I), atom_concat('_', D, N), I1 is I + 1, '$name_vars'(T, I1).
main :- nb_getval(case_file, F), open(F, read, S), repeat, read(S, C), ( C == end_of_file -> !, close(S) ; C = case(Id, Cl, Gl), once(run(Id, Cl, Gl)), fail ).
run(Id, Cl, Gl) :- wipe, load(Cl), goals(Gl, Id, 0).
wipe :- ( '$preds'(user, L), member(N/A, L), sub_atom(N, 0, 1, _, p), functor(H, N, A), '$pred'(H, user, Fs, _), memberchk(dynamic, Fs), abolish(N/A), fail ; true ).
load([]).
load([C|Cs]) :- assertz(C), load(Cs).
goals([], _, _).
goals([G|Gs], Id, I) :- retractall('$emitted'(_)), copy_term(G, G1), term_variables(G1, Vs), nb_setval(status, end), nb_setval(sols, []),
    ( catch(( findall(A, limit12(G1, Vs, A), _) ), E, ( E = error(F, _), compound_or_atom(E) -> '$text'(F, A1), atom_concat('error ', A1, S), nb_setval(status, S) ; '$text'(E, A1), atom_concat('ball ', A1, S), nb_setval(status, S) )) -> true ; true ),
    nb_getval(sols, Rev), reverse(Rev, Sols), findall(X, '$emitted'(X), Log), nb_getval(status, St),
    format("~w.~w ", [Id, I]), join(Sols, ';'), write(' | '), join(Log, ','), format(" | ~w~n", [St]), I1 is I + 1, goals(Gs, Id, I1).
compound_or_atom(error(_, _)).
limit12(G, Vs, A) :- S = c(0), call(G), '$text'(Vs, A), nb_getval(sols, L), nb_setval(sols, [A|L]), arg(1, S, N0), N is N0 + 1, nb_setarg(1, S, N), ( N =:= 12 -> !, nb_setval(status, more) ; true ).
join([], _).
join([X], _) :- !, write(X).
join([X|Xs], Sep) :- write(X), write(Sep), join(Xs, Sep).
