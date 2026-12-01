% Conformity runner.  Case forms, one per fact in the case files:
%   g(Goal, Expect)      ok, no, err(Formal) or sol(Term, Instances)
%   w(Term, Text)        writeq(Term) prints Text
%   r(Text, Expect)      reading Text gives term(T) (up to renaming) or syntax
%   rw(Text, Out)        reading Text and printing it with writeq gives Out
:- initialization(main).
:- '$loading'(Me), '$dir'(Me, D), nb_setval(dir, D).
main :- nb_setval(pass, 0), nb_setval(bad, 0), ( member(F, [control, terms, arith, text, database, streams, syntax, flags]), run_file(F), fail ; true ),
    nb_getval(pass, P), nb_getval(bad, B), format("iso conformity: ~d passed, ~d failed~n", [P, B]), ( B =:= 0 -> halt(0) ; halt(1) ).
run_file(F) :- nb_getval(dir, D), atom_concat(D, F, P0), atom_concat(P0, '.txt', P), open(P, read, S), repeat, catch(read(S, T), E, ( format("~w: cannot read case: ~q~n", [F, E]), bump(bad), fail )), ( T == end_of_file -> !, close(S) ; run_case(T), fail ).
bump(K) :- nb_getval(K, N), N1 is N + 1, nb_setval(K, N1).
run_case(C) :- once(run_one(C)).
run_one(C) :- ( C = (:- G) -> call(G) ; copy_term(C, C1), catch(check(C1, Got), E, Got = raised(E)), ( Got == pass -> bump(pass) ; bump(bad), format("FAIL ~q~n  got ~q~n", [C, Got]) ) ).
check(g(G, X), Got) :- judge(X, G, Got).
check(w(T, X), Got) :- with_output_to(codes(C), writeq(T)), atom_codes(A, C), '$text_codes'(X, XC), atom_codes(B, XC), ( A == B -> Got = pass ; Got = printed(A) ).
check(r(Text, X), Got) :- catch(( term_from_text(Text, T), R = term(T) ), error(Err, _), ( Err = syntax_error(_) -> R = syntax ; R = Err )), ( R =@= X -> Got = pass ; Got = R ).
check(rw(Text, X), Got) :- catch(( term_from_text(Text, T), with_output_to(codes(C), writeq(T)), atom_codes(R, C) ), error(Err, _), R = Err), '$text_codes'(X, XC), atom_codes(B, XC), ( R == B -> Got = pass ; Got = R ).
judge(ok, G, Got) :- ( catch(G, E, ( Got = raised(E) )) -> ( var(Got) -> Got = pass ; true ) ; Got = failed ).
judge(no, G, Got) :- ( catch(G, E, ( Got = raised(E) )) -> ( var(Got) -> Got = succeeded(G) ; true ) ; Got = pass ).
judge(err(F), G, Got) :- ( catch(G, E, true) -> ( nonvar(E), E = error(F1, _) -> ( F1 =@= F -> Got = pass ; Got = F1 ) ; nonvar(E), E =@= ball(F) -> Got = pass ; Got = succeeded(G) ) ; Got = failed ).
judge(sol(T, L), G, Got) :- findall(T, G, L1), ( L1 =@= L -> Got = pass ; Got = L1 ).
