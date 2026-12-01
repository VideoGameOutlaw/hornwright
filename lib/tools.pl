:- module(tools, []).
% Listing, tracer, profiler, proof export, determinism checks.
portray_clause(T) :- current_output(S), portray_clause(S, T).
portray_clause(S, T) :- \+ \+ ( numbervars(T, 0, _), '$pc'(T, S) ).
'$pc'((H :- true), S) :- !, '$w'(S, H, 1199), write(S, '.'), nl(S).
'$pc'((H :- B), S) :- !, '$w'(S, H, 1199), write(S, ' :-'), '$pc_body'(B, S, 1, 1199), write(S, '.'), nl(S).
'$pc'((:- B), S) :- !, write(S, ':- '), '$w'(S, B, 1199), write(S, '.'), nl(S).
'$pc'(H, S) :- '$w'(S, H, 1199), write(S, '.'), nl(S).
'$w'(S, T, P) :- '$write'(S, T, o(true, false, true, 0), P).
'$indent'(S, N) :- nl(S), K is N * 4, tab(S, K).
'$pc_body'((A, B), S, I, _) :- !, '$pc_body'(A, S, I, 999), write(S, ','), '$pc_body'(B, S, I, 1000).
'$pc_body'((A ; B), S, I, _) :- !, '$indent'(S, I), write(S, '(   '), I1 is I + 1, '$pc_alt'((A ; B), S, I, I1), '$indent'(S, I), write(S, ')').
'$pc_body'((A -> B), S, I, _) :- !, '$indent'(S, I), write(S, '(   '), I1 is I + 1, '$pc_alt'((A -> B), S, I, I1), '$indent'(S, I), write(S, ')').
'$pc_body'(\+ A, S, I, _) :- !, '$indent'(S, I), write(S, '\\+ '), '$w'(S, A, 900).
'$pc_body'(G, S, I, _) :- '$indent'(S, I), '$w'(S, G, 999).
'$pc_alt'((A ; B), S, I, I1) :- !, '$pc_alt'(A, S, I, I1), '$indent'(S, I), write(S, ';   '), '$pc_alt'(B, S, I, I1).
'$pc_alt'((A -> B), S, I, I1) :- !, '$pc_inline'(A, S, I1), '$indent'(S, I), write(S, '->  '), '$pc_inline'(B, S, I1).
'$pc_alt'(A, S, _, I1) :- '$pc_inline'(A, S, I1).
'$pc_inline'((A, B), S, I) :- !, '$pc_inline'(A, S, I), write(S, ','), '$pc_body'(B, S, I, 1000).
'$pc_inline'(A, S, I) :- ( A = (_ ; _) ; A = (_ -> _) ), !, '$pc_body'(A, S, I, 999).
'$pc_inline'(A, S, _) :- '$w'(S, A, 999).
listing :- '$preds'(user, L0), msort(L0, L), ( member(PI, L), listing(PI), fail ; true ).
listing(Spec) :- ( Spec = N/A -> true ; N = Spec ), '$preds'(all, L),
    ( member(N/A, L), functor(H, N, A), '$pred'(H, user, Fs, _),
      ( memberchk(dynamic, Fs) -> format(":- dynamic ~q.~n", [N/A]) ; true ),
      ( '$clause'(H, B), portray_clause((H :- B)), fail ; nl ), fail ; true ).
disassemble(Spec) :- ( Spec = N/A -> true ; N = Spec ), '$preds'(all, L), ( member(N/A, L), functor(H, N, A), '$disassemble'(H, Cs), format("~q~n~s", [N/A, Cs]), fail ; true ).
time(G) :- '$stat'(cputime, T0), '$stat'(inferences, I0), ( call(G) -> R = true ; R = fail ), '$stat'(cputime, T1), '$stat'(inferences, I1), T is T1 - T0, I is I1 - I0, format(user_error, "~d inferences, ~d ms~n", [I, T]), call(R).
profile(G) :- '$profile_reset', ( call(G) -> R = true ; R = fail ), '$profile'(L), findall(C-p(PI, Rd), ( member(p(PI, C, Rd), L), PI = N/_, \+ sub_atom(N, 0, 1, _, '$') ), L1), keysort(L1, L2), reverse(L2, L3),
    format("~w~t~12|~w~t~24|~w~n", [calls, redos, predicate]), '$prof_lines'(L3, 20), call(R).
'$prof_lines'([], _).
'$prof_lines'([C-p(PI, R)|T], N) :- ( N > 0 -> format("~d~t~12|~d~t~24|~q~n", [C, R, PI]), N1 is N - 1, '$prof_lines'(T, N1) ; true ).

% ---- meta-interpreter with cut, shared by the tracer and the proof exporter ----
'$builtin_goal'(G) :- ( '$pred'(G, K, Fs, _) -> ( K == builtin ; memberchk(system, Fs) ), ! ).
trace(G) :- '$trace'(G, 1).
'$trace'(G, D) :- '$tr'(G, D, _, R), ( R = cut(_) -> ! ; true ).
'$tr'(V, _, _, _) :- var(V), !, throw(error(instantiation_error, trace/1)).
'$tr'(true, _, _, ok) :- !.
'$tr'(!, _, _, cut(_)) :- !.
'$tr'((A, B), D, P, R) :- !, '$tr_conj'(A, B, D, P, R).
'$tr'((C -> A ; B), D, P, R) :- !, ( '$tr'(C, D, P, _) -> '$tr'(A, D, P, R) ; '$tr'(B, D, P, R) ).
'$tr'((C *-> A ; B), D, P, R) :- !, ( '$tr'(C, D, P, _) *-> '$tr'(A, D, P, R) ; '$tr'(B, D, P, R) ).
'$tr'((A ; B), D, P, R) :- !, ( '$tr'(A, D, P, R) ; '$tr'(B, D, P, R) ).
'$tr'((C -> A), D, P, R) :- !, ( '$tr'(C, D, P, _) -> '$tr'(A, D, P, R) ).
'$tr'(\+ G, D, P, ok) :- !, \+ '$tr'(G, D, P, _).
'$tr'(call(G), D, P, ok) :- !, ( '$tr'(G, D, P, R), ( R = cut(_) -> ! ; true ) ).
'$tr'(phrase(G, L), D, P, R) :- !, '$tr'(phrase(G, L, []), D, P, R).
'$tr'(phrase(G, L, R0), D, P, ok) :- !, '$dcg_body'(G, S0, S, B), S0 = L, S = R0, '$tr'(B, D, P, _).
'$tr'(G, D, _, ok) :- '$port'(call, D, G),
    ( catch('$tr_goal'(G, D), E, ( '$port'(exception(E), D, G), throw(E) )), ( '$port'(exit, D, G) ; '$port'(redo, D, G), fail ) ; '$port'(fail, D, G), fail ).
'$tr_conj'(A, B, D, P, R) :- '$tr'(A, D, P, R1), ( R1 = cut(_) -> !, '$tr'(B, D, P, _), R = cut(_) ; '$tr'(B, D, P, R) ).
'$tr_goal'(G, D) :- ( '$builtin_goal'(G) -> call(G) ; '$pred'(G, user, _, _) -> D1 is D + 1, '$clause'(G, B), '$tr'(B, D1, _, R), ( R = cut(_) -> ! ; true ) ; call(G) ).
'$port'(P, D, G) :- K is D * 2, format("~*c~w: (~d) ", [K, 32, P, D]), print(G), nl.

% prove(+Goal, -Proof): proof trees as proof(Goal, How, Children)
prove(G, P) :- '$pr'(G, P0, R), ( R = cut -> ! ; true ), '$unwrap'(P0, P).
'$unwrap'([P], P) :- !.
'$unwrap'(Ps, proof((',') , conj, Ps)).
'$pr'(V, _, _) :- var(V), !, throw(error(instantiation_error, prove/2)).
'$pr'(true, [], ok) :- !.
'$pr'(!, [proof(!, cut, [])], cut) :- !.
'$pr'((A, B), Ps, R) :- !, '$pr_conj'(A, B, Ps, R).
'$pr'((C -> A ; B), Ps, R) :- !, ( '$pr'(C, P1, _) -> '$pr'(A, P2, R), append(P1, P2, Ps) ; '$pr'(B, Ps, R) ).
'$pr'((A ; B), Ps, R) :- !, ( '$pr'(A, Ps, R) ; '$pr'(B, Ps, R) ).
'$pr'((C -> A), Ps, R) :- !, ( '$pr'(C, P1, _) -> '$pr'(A, P2, R), append(P1, P2, Ps) ).
'$pr'(\+ G, [proof(\+ G, naf, [])], ok) :- !, \+ '$pr'(G, _, _).
'$pr'(call(G), Ps, ok) :- !, '$pr'(G, Ps, R), ( R == cut -> ! ; true ).
'$pr'(phrase(G, L), [proof(phrase(G, L), grammar, Ps)], ok) :- !, '$pr'(phrase(G, L, []), [proof(_, _, Ps)], ok).
'$pr'(phrase(G, L, R), [proof(phrase(G, L, R), grammar, Ps)], ok) :- !, '$dcg_body'(G, S0, S, B), S0 = L, S = R, '$pr'(B, Ps, _).
'$pr'(G, [proof(G, builtin, [])], ok) :- '$builtin_goal'(G), !, call(G).
'$pr'(G, [proof(G, clause(N), Ps)], ok) :- ( '$pred'(G, user, _, _) -> true ; throw(error(existence_error(procedure, G), prove/2)) ),
    functor(G, F, A), functor(H, F, A), findall(H-B, '$clause'(H, B), Cs), nth1(N, Cs, G-B), '$pr'(B, Ps, R), ( R == cut -> ! ; true ).
'$pr_conj'(A, B, Ps, R) :- '$pr'(A, P1, R1), ( R1 == cut -> !, '$pr'(B, P2, _), R = cut ; '$pr'(B, P2, R) ), append(P1, P2, Ps).
proof_json(G, A) :- prove(G, P), !, proof_json(G, P, A).
proof_json(_, P, A) :- with_output_to(atom(A), '$json'(P)).
'$json'(proof(G, How, Ps)) :- write('{"goal":'), with_output_to(codes(Cs), writeq(G)), '$json_str'(Cs), write(',"by":'), with_output_to(codes(Hs), write(How)), '$json_str'(Hs), write(',"children":['), '$json_list'(Ps), write(']}').
'$json_list'([]).
'$json_list'([P]) :- !, '$json'(P).
'$json_list'([P|Ps]) :- '$json'(P), write(','), '$json_list'(Ps).
'$json_str'(Cs) :- write('"'), '$json_codes'(Cs), write('"').
'$json_codes'([]).
'$json_codes'([C|Cs]) :- ( C =:= 34 -> write('\\"') ; C =:= 92 -> write('\\\\') ; C < 32 -> format("\\u~|~`0t~16r~4+", [C]) ; put_code(C) ), '$json_codes'(Cs).

% det(Goal): succeed exactly once without leaving choices, or raise.
det(G) :- det_check(G, R), ( R == det -> true ; throw(error(determinism_error(G, det, R), det/1)) ).
% det_check(Goal, Verdict): det, nondet or fail; runs Goal once.
det_check(G, R) :- ( call_cleanup_det(G, D) -> R = D ; R = fail ).
call_cleanup_det(G, D) :- '$choice'(B0), call(G), '$choice'(B1), ( B0 == B1 -> D = det ; D = nondet ).
