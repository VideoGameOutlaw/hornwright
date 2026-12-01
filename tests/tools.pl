% Tooling: trace, profile, proofs, determinism, listing, disassembly.
:- initialization(main).
p(1). p(2). p(3).
q(X) :- p(X), X > 1, !.
r(X, Y) :- ( X > Y -> write(big) ; \+ X = Y, write(small) ), nl.
:- table t/1.
t(1).
t(X) :- t(Y), Y < 3, X is Y + 1.
s --> [a], s.
s --> [].
check(Name, Goal) :- ( catch(Goal, E, ( print(E), nl, fail )) -> format("ok ~w~n", [Name]) ; format("FAILED ~w~n", [Name]) ).
main :-
    check(trace, ( with_output_to(codes(C), trace(q(_))), atom_codes(A, C), sub_atom(A, _, _, _, 'call: (1) q('), sub_atom(A, _, _, _, 'exit: (2) p(2)'), sub_atom(A, _, _, _, 'redo: (2) p(1)'), sub_atom(A, _, _, _, 'exit: (1) q(2)') )),
    check(trace_once, ( with_output_to(codes(_), findall(X, trace(q(X)), L)), L == [2] )),
    check(trace_fail, ( with_output_to(codes(C2), \+ trace(p(9))), atom_codes(A2, C2), sub_atom(A2, _, _, _, 'fail: (1) p(9)') )),
    check(prove, ( prove(q(2), P), P = proof(q(2), clause(1), [proof(p(2), clause(2), []), proof(2 > 1, builtin, []), proof(!, cut, [])]) )),
    check(prove_grammar, ( prove(phrase(s, [a]), proof(_, grammar, [proof(s([a], []), clause(1), [_, proof(s([], []), clause(2), _)])])) )),
    check(proof_json, ( proof_json(p(1), J), J == '{"goal":"p(1)","by":"clause(1)","children":[]}' )),
    check(proof_escape, ( proof_json('=='('a"b\\', 'a"b\\'), J2), sub_atom(J2, _, _, _, '\\"') )),
    check(profile, ( with_output_to(codes(C3), profile(findall(X3, p(X3), _))), atom_codes(A3, C3), sub_atom(A3, _, _, _, 'p/1') )),
    check(det, ( det_check(p(1), D1), det_check(p(_), D2), det_check(p(9), D3), [D1, D2, D3] == [det, nondet, fail] )),
    check(det_error, catch(det(p(_)), error(determinism_error(_, det, nondet), _), true)),
    check(first_argument_indexing, ( det_check(p(2), D4), D4 == det )),
    check(second_argument_indexing, ( numlist(1, 50, Ns), forall(member(N, Ns), assertz(two(x, N))), det_check(two(x, 25), D5), D5 == det, det_check(two(_, 25), D6), D6 == det )),
    check(listing, ( with_output_to(codes(C4), listing(r/2)), atom_codes(A4, C4), sub_atom(A4, _, _, _, 'r(A,B) :-'), sub_atom(A4, _, _, _, '->  write(big)') )),
    check(disassemble, ( with_output_to(codes(C5), disassemble(q/1)), atom_codes(A5, C5), sub_atom(A5, _, _, _, 'call'), sub_atom(A5, _, _, _, 'cut_y') )),
    check(last_call, ( count(1000000), statistics(env, E), E < 100000 )),
    check(tail_in_branch, ( branch(1000000), statistics(env, E2), E2 < 100000 )),
    check(answers, ( answer_text(['X'=f(_, Y7, Y7), 'Y'=Y7], T), T == 'X = f(_A,Y,Y)' )),
    check(residual, ( dif(X8, a), answer_text(['X'=X8], T8), T8 == 'dif(X,a)' )),
    check(abolish_tables, ( findall(X9, t(X9), L9), msort(L9, [1, 2, 3]), abolish_all_tables, findall(X10, t(X10), L10), msort(L10, [1, 2, 3]) )),
    check(gc_reclaims, ( garbage(300000), garbage_collect, p(1), statistics(heap, H), H < 20000000 )),
    check(clause_gc, ( churn(20000), statistics(heap, H2), H2 < 50000000 )),
    check(memory_flat_findall, ( loop_findall(20000) )).
count(0) :- !.
count(N) :- M is N - 1, count(M).
branch(N) :- ( N =:= 0 -> true ; N mod 2 =:= 0 -> M is N - 1, branch(M) ; M is N - 1, call(branch, M) ).
garbage(0) :- !.
garbage(N) :- length(_, 10), M is N - 1, garbage(M).
:- dynamic(two/2).
:- dynamic(c/1).
churn(0) :- !.
churn(N) :- retractall(c(_)), assertz(c(N)), c(X), X =:= N, M is N - 1, churn(M).
loop_findall(0) :- !.
loop_findall(N) :- findall(X, ( p(X), ( X > 1 ; X < 1 ) ), _), M is N - 1, loop_findall(M).
