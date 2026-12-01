% DCG translation, consult, format/2, listing, top level.
dcg_translate_rule((H, PB --> B), (H1 :- Body)) :- !,
    '$dcg_nonvar'(H), '$dcg_extend'(H, S0, S, H1), '$dcg_body'(B, S0, S1, B1), '$dcg_terminals'(PB, S, S1, B2), Body = (B1, B2).
dcg_translate_rule((H --> B), (H1 :- B1)) :- '$dcg_nonvar'(H), '$dcg_extend'(H, S0, S, H1), '$dcg_body'(B, S0, S, B1).
'$dcg_nonvar'(H) :- ( var(H) -> throw(error(instantiation_error, dcg)) ; callable(H) -> true ; throw(error(type_error(callable, H), dcg)) ).
'$dcg_extend'(H, S0, S, H1) :- ( callable(H) -> true ; throw(error(type_error(callable, H), dcg)) ), H =.. L, append(L, [S0, S], L1), H1 =.. L1.
'$dcg_body'(V, S0, S, phrase(V, S0, S)) :- var(V), !.
'$dcg_body'((A, B), S0, S, (A1, B1)) :- !, '$dcg_body'(A, S0, S1, A1), '$dcg_body'(B, S1, S, B1).
'$dcg_body'((A ; B), S0, S, (A1 ; B1)) :- !, '$dcg_body'(A, S0, S, A1), '$dcg_body'(B, S0, S, B1).
'$dcg_body'((A | B), S0, S, (A1 ; B1)) :- !, '$dcg_body'(A, S0, S, A1), '$dcg_body'(B, S0, S, B1).
'$dcg_body'((A -> B), S0, S, (A1 -> B1)) :- !, '$dcg_body'(A, S0, S1, A1), '$dcg_body'(B, S1, S, B1).
'$dcg_body'((A *-> B), S0, S, (A1 *-> B1)) :- !, '$dcg_body'(A, S0, S1, A1), '$dcg_body'(B, S1, S, B1).
'$dcg_body'(\+ A, S0, S, (\+ A1, S0 = S)) :- !, '$dcg_body'(A, S0, _, A1).
'$dcg_body'(!, S0, S, (!, S0 = S)) :- !.
'$dcg_body'([], S0, S, S0 = S) :- !.
'$dcg_body'({}, S0, S, S0 = S) :- !.
'$dcg_body'({G}, S0, S, (G, S0 = S)) :- !.
'$dcg_body'(L, S0, S, G) :- string(L), !, '$text_codes'(L, Cs), '$dcg_terminals'(Cs, S0, S, G).
'$dcg_body'(L, S0, S, G) :- L = [_|_], !, '$dcg_terminals'(L, S0, S, G).
'$dcg_body'(call(G, As), S0, S, G2) :- !, G2 = call(G, As, S0, S).
'$dcg_body'(G, S0, S, G1) :- G =.. [call|As], !, append(As, [S0, S], As1), G1 =.. [call|As1].
'$dcg_body'(NT, S0, S, G) :- '$dcg_extend'(NT, S0, S, G).
'$dcg_terminals'(L, S0, S, S0 = L1) :- '$list_kind'(L, K, _), ( K =:= 0 -> append(L, S, L1) ; K =:= 1 -> throw(error(instantiation_error, dcg)) ; throw(error(type_error(list, L), dcg)) ).
phrase(G, L) :- phrase(G, L, []).
phrase(G, L, R) :- ( var(G) -> throw(error(instantiation_error, phrase/3)) ; callable(G) -> true ; throw(error(type_error(callable, G), phrase/3)) ),
    '$partial_p'(L), '$partial_p'(R), '$dcg_body'(G, S0, S, B), S0 = L, S = R, call(B).
'$partial_p'(L) :- '$list_kind'(L, K, _), ( K < 2 -> true ; throw(error(type_error(list, L), phrase/3)) ).

expand_term(T, X) :- nonvar(T), term_expansion(T, X0), !, X = X0.
expand_term(T, X) :- nonvar(T), T = (_ --> _), !, dcg_translate_rule(T, X).
expand_term(T, T).

% ---- consult ----
consult(F) :- var(F), !, throw(error(instantiation_error, consult/1)).
consult([]) :- !.
consult([F|Fs]) :- !, consult(F), consult(Fs).
consult(user) :- !, current_input(S), '$load_stream'(S, user).
consult(library(L)) :- !, use_module(library(L)).
consult(F) :- '$resolve'(F, P), open(P, read, S), catch('$load_stream'(S, P), E, ( close(S), throw(E) )), close(S).
[F|Fs] :- consult([F|Fs]).
ensure_loaded(F) :- ( '$loaded'(F) -> true ; assertz('$loaded'(F)), consult(F) ).
'$resolve'(F, P) :- ( '$exists'(F) -> P = F ; atom_concat(F, '.pl', P), '$exists'(P) -> true ; '$loading'(Base), '$dir'(Base, D), atom_concat(D, F, P0), ( '$exists'(P0) -> P = P0 ; atom_concat(P0, '.pl', P), '$exists'(P) ) -> true ; throw(error(existence_error(source_sink, F), consult/1)) ).
'$exists'(F) :- exists_file(F).
'$dir'(B, D) :- ( sub_atom(B, I, 1, _, '/'), J is I + 1, sub_atom(B, J, _, 0, R), \+ sub_atom(R, _, 1, _, '/') -> sub_atom(B, 0, J, _, D) ; D = '' ).
use_module(M) :- use_module(M, all).
use_module(library(L), _) :- !, ( ( '$loaded'(library(L)) ; '$builtin_lib'(L) ) -> true ; '$lib_alias'(L, L1), ( '$library_text'(L1, T) -> assertz('$loaded'(library(L))), '$open_text'(T, S), '$system_mode'(true), '$push_dq'(Old), catch('$load_stream'(S, library(L)), E, ( '$system_mode'(false), set_prolog_flag(double_quotes, Old), throw(E) )), '$system_mode'(false), set_prolog_flag(double_quotes, Old), close(S) ; throw(error(existence_error(library, L), use_module/1)) ) ).
use_module(F, _) :- ensure_loaded(F).
'$push_dq'(Old) :- current_prolog_flag(double_quotes, Old), set_prolog_flag(double_quotes, codes).
'$lib_alias'(L, A) :- ( L == dcg/basics -> A = dcg_basics ; A = L ).
'$builtin_lib'(L) :- memberchk(L, [boot, lists, pairs, ordsets, apply, aggregate, system, error, debug, readutil, dif, when, tabling, strings, option, format, charsio, between, terms]).
'$load_stream'(S, F) :-
    asserta('$loading'(F)), catch('$load_loop'(S), E, ( '$unload'(F), throw(E) )), '$unload'(F),
    findall(G, '$retract'('$init'(G), true), Gs), '$run_inits'(Gs).
'$unload'(F) :- ( '$retract'('$loading'(F), true) -> true ; true ), ( '$loading'(_) -> true ; retractall('$seen'(_, _)) ).
'$run_inits'([]).
'$run_inits'([G|Gs]) :- '$directive'(G), '$run_inits'(Gs).
'$load_loop'(S) :- repeat, '$load_one'(S, E), E == end_of_file, !.
'$load_one'(S, R) :- catch(read_term(S, T, [variable_names(Vs), singletons(Ss), term_position(P)]), E, ( '$load_error'(E), T = '$syntax', Ss = [], Vs = [] )),
    ( T == end_of_file -> R = T ; R = next, ( T == '$syntax' -> true ; '$warn_singletons'(Ss, P), expand_term(T, X), catch('$add_term'(X), E2, '$load_error'(E2)) ) ).
'$warn_singletons'(Ss, L-_) :- ( \+ '$loading'(library(_)), '$flag'(verbose, true), '$named'(Ss, Ns), Ns \== [] -> format(user_error, "Warning: line ~d: singleton variables ~w~n", [L, Ns]) ; true ).
'$named'([], []).
'$named'([N=_|T], R) :- ( sub_atom(N, 0, 1, _, '_') -> R = R1 ; R = [N|R1] ), '$named'(T, R1).
'$load_error'(E) :- '$print_message'('Error', E), nb_setval('$load_failed', true).
'$add_term'(X) :- var(X), !, throw(error(instantiation_error, consult/1)).
'$add_term'([]) :- !.
'$add_term'([X|Xs]) :- !, '$add_term'(X), '$add_term'(Xs).
'$add_term'((:- D)) :- !, '$directive'(D).
'$add_term'((?- D)) :- !, '$directive'(D).
'$add_term'(T) :- '$clause_head'(T, H), '$rename_tabled'(H, T, H1, T1), functor(H1, N, A), '$note_pred'(N, A, H1), '$load_clause'(T1).
'$rename_tabled'(H, T, H1, T1) :- ( callable(H), '$pred'(H, user, Fs, _), memberchk(tabled, Fs) -> H =.. [F|As], atom_concat(F, ' tabled', F2), H1 =.. [F2|As], ( T = (_ :- B) -> T1 = (H1 :- B) ; T1 = H1 ) ; H1 = H, T1 = T ).
'$clause_head'(T, H) :- ( nonvar(T), T = (H0 :- _) -> '$head'(H0, H) ; '$head'(T, H) ), ( var(H) -> throw(error(instantiation_error, consult/1)) ; callable(H) -> true ; throw(error(type_error(callable, H), consult/1)) ).
'$note_pred'(N, A, H) :- ( '$seen'(N, A) -> true ; assertz('$seen'(N, A)), ( '$pred'(H, user, Fs, K), K > 0, \+ memberchk(multifile, Fs), \+ memberchk(dynamic, Fs), \+ memberchk(system, Fs) -> '$erase_all'(H) ; true ), ( '$pred'(H, user, Fs2, _), memberchk(dynamic, Fs2) -> true ; '$set_pred'(H, dynamic, false) ) ).
'$directive'(module(_, _)) :- !.
'$directive'(D) :- catch(( call(D) -> true ; '$print_goal_failed'(D) ), E, '$load_error'(E)).
'$print_goal_failed'(D) :- format(user_error, "Warning: goal (directive) failed: ~q~n", [D]), nb_setval('$load_failed', true).
'$autoload'(N/A) :- '$auto'(Lib, Ps), memberchk(N/A, Ps), \+ '$loaded'(library(Lib)), use_module(library(Lib)).
'$auto'(assoc, [empty_assoc/1, put_assoc/4, get_assoc/3, list_to_assoc/2, assoc_to_list/2, assoc_to_keys/2, assoc_to_values/2, del_assoc/4, max_assoc/3, min_assoc/3, ord_list_to_assoc/2, map_assoc/3]).
'$auto'(ugraphs, [vertices_edges_to_ugraph/3, top_sort/2, reachable/3, transitive_closure/2, neighbours/3, add_edges/3, del_edges/3, vertices/2, edges/2, transpose_ugraph/2, connect_ugraph/3, sccs/2, shortest_path/5]).
'$auto'(yall, [(>>)/2, (>>)/3, (>>)/4, (>>)/5, (>>)/6, (>>)/7, (>>)/8]).
'$auto'(random, [random_member/2, random_permutation/2, random_select/3, set_seed/1, random/3]).
'$auto'(tools, [trace/1, profile/1, prove/2, proof_json/2, proof_json/3, det/1, det_check/2, listing/0, listing/1, portray_clause/1, portray_clause/2, disassemble/1, time/1]).
'$auto'(clpfd, [(#=)/2, (#\=)/2, (#<)/2, (#>)/2, (#=<)/2, (#>=)/2, (in)/2, (ins)/2, label/1, labeling/2, all_different/1, all_distinct/1, sum/3, scalar_product/4, element/3, tuples_in/2, cumulative/2, (#<==>)/2, (#==>)/2, (#<==)/2, (#\/)/2, (#/\)/2, (#\)/1, fd_dom/2, fd_inf/2, fd_sup/2, fd_size/2, circuit/1, lex_le/2]).
'$auto'(clpb, [sat/1, taut/2, labeling/1, sat_count/2, bdd_size/2]).
'$auto'(clpq, [{}/1, sup/2, inf/2, maximize/1, minimize/1, entailed/1, bb_inf/3]).

% ---- format ----
format(F) :- format(F, []).
format(F, As) :- current_output(S), '$format'(S, F, As).
format(Sink, F, As) :- ( nonvar(Sink), ( Sink = atom(_) ; Sink = string(_) ; Sink = codes(_) ; Sink = chars(_) ) -> with_output_to(Sink, format(F, As)) ; '$stream_id'(Sink, S), '$format'(S, F, As) ).
'$format'(S, F, As0) :- ( is_list(As0) -> As = As0 ; As = [As0] ), '$text_codes'(F, Cs), '$column'(S, Col), '$fmt'(Cs, As, S, Col, [], []).
% pending text is kept as reversed items: codes, or fill(Code)
'$fmt'([], As, S, _, Pend, _) :- !, ( As == [] -> true ; throw(error(format('too many arguments'), format/2)) ), '$flush'(Pend, S).
'$fmt'([0'~|Cs], As, S, Col, Pend, Seg) :- !, '$fmt_num'(Cs, As, N, Cs1, As1), '$fmt_dir'(Cs1, N, As1, S, Col, Pend, Seg).
'$fmt'([C|Cs], As, S, Col, Pend, Seg) :- ( C =:= 10 -> '$flush'([10|Pend], S), '$fmt'(Cs, As, S, 0, [], Seg) ; '$fmt'(Cs, As, S, Col, [C|Pend], Seg) ).
'$fmt_num'([0'*|Cs], [N|As], N, Cs, As) :- !.
'$fmt_num'([0'`, C|Cs], As, C, Cs, As) :- !.
'$fmt_num'([C|Cs], As, N, Cs2, As) :- C >= 0'0, C =< 0'9, !, D is C - 0'0, '$fmt_digits'(Cs, D, N, Cs2).
'$fmt_num'(Cs, As, none, Cs, As).
'$fmt_digits'([C|Cs], A, N, R) :- C >= 0'0, C =< 0'9, !, B is A * 10 + C - 0'0, '$fmt_digits'(Cs, B, N, R).
'$fmt_digits'(Cs, N, N, Cs).
'$flush'(Pend, S) :- reverse(Pend, L), '$put_items'(L, S).
'$put_items'([], _).
'$put_items'([X|Xs], S) :- ( integer(X) -> put_code(S, X) ; true ), '$put_items'(Xs, S).
'$fmt_dir'([D|Cs], N, As, S, Col, Pend, Seg) :- char_code(Ch, D), '$fmt_do'(Ch, N, As, As1, Col, Pend, Pend1, S, Col1), !, '$fmt'(Cs, As1, S, Col1, Pend1, Seg).
'$fmt_dir'([D|_], _, As, _, _, _, _) :- char_code(Ch, D), ( As == [] -> throw(error(format('not enough arguments'), format/2)) ; throw(error(format(Ch), format/2)) ).
'$fmt_dir'([], _, _, _, _, _, _) :- throw(error(format('truncated directive'), format/2)).
'$fmt_out'(G, P, P1) :- with_output_to(codes(Cs), G), '$rev_onto'(Cs, P, P1).
'$rev_onto'([], P, P).
'$rev_onto'([C|Cs], P, P1) :- '$rev_onto'(Cs, [C|P], P1).
'$fmt_do'(w, _, [A|As], As, C, P, P1, _, C) :- '$fmt_out'(write(A), P, P1).
'$fmt_do'(p, _, [A|As], As, C, P, P1, _, C) :- '$fmt_out'(print(A), P, P1).
'$fmt_do'(q, _, [A|As], As, C, P, P1, _, C) :- '$fmt_out'(writeq(A), P, P1).
'$fmt_do'(k, _, [A|As], As, C, P, P1, _, C) :- '$fmt_out'(write_canonical(A), P, P1).
'$fmt_do'(a, _, [A|As], As, C, P, P1, _, C) :- ( var(A) -> throw(error(instantiation_error, format/2)) ; true ), '$fmt_out'(write(A), P, P1).
'$fmt_do'(i, _, [_|As], As, C, P, P, _, C).
'$fmt_do'(s, _, [A|As], As, C, P, P1, _, C) :- '$text_codes'(A, Cs), '$rev_onto'(Cs, P, P1).
'$fmt_do'(c, N, [A|As], As, C, P, P1, _, C) :- ( N == none -> K = 1 ; K = N ), '$fmt_int'(A, Ch), '$rep'(K, Ch, P, P1).
'$fmt_do'(n, N, As, As, _, P, [], S, 0) :- ( N == none -> K = 1 ; K = N ), '$rep'(K, 10, P, P1), '$flush'(P1, S).
'$fmt_do'(~, _, As, As, C, P, [0'~|P], _, C).
'$fmt_do'(d, N, [A|As], As, C, P, P1, _, C) :- '$fmt_int'(A, V), '$text_codes'(V, Cs0), ( N == none -> Cs = Cs0 ; N =:= 0 -> Cs = Cs0 ; '$point'(Cs0, N, Cs) ), '$rev_onto'(Cs, P, P1).
'$fmt_do'('D', N, [A|As], As, C, P, P1, _, C) :- '$fmt_int'(A, V), '$text_codes'(V, Cs0), ( N == none -> '$thousands'(Cs0, Cs) ; '$point'(Cs0, N, Cs1), append(I, [0'.|F], Cs1), '$thousands'(I, I1), append(I1, [0'.|F], Cs) ), '$rev_onto'(Cs, P, P1).
'$fmt_do'(r, N, [A|As], As, C, P, P1, _, C) :- ( N == none -> throw(error(format('no radix'), format/2)) ; true ), '$radix'(A, N, Cs), '$rev_onto'(Cs, P, P1).
'$fmt_do'('R', N, [A|As], As, C, P, P1, _, C) :- '$radix'(A, N, Cs), '$case'(upper, Cs, U), '$text_codes'(U, Us), '$rev_onto'(Us, P, P1).
'$fmt_do'(f, N, [A|As], As, C, P, P1, _, C) :- ( N == none -> K = 6 ; K = N ), V is A, ( integer(V) -> '$int_fixed'(V, K, Cs) ; '$fmt_float'(f, K, V, Cs) ), '$rev_onto'(Cs, P, P1).
'$fmt_do'(e, N, [A|As], As, C, P, P1, _, C) :- ( N == none -> K = 6 ; K = N ), '$fmt_float'(e, K, A, Cs), '$rev_onto'(Cs, P, P1).
'$fmt_do'(g, N, [A|As], As, C, P, P1, _, C) :- ( N == none -> K = 6 ; K = N ), '$fmt_float'(g, K, A, Cs), '$rev_onto'(Cs, P, P1).
'$fmt_do'(t, N, As, As, C, P, [fill(F)|P], _, C) :- ( N == none -> F = 32 ; F = N ).
'$fmt_do'('|', N, As, As, C, P, [], S, C1) :- '$seg_len'(P, 0, L), ( N == none -> C1 is C + L ; C1 = N ), '$pad'(P, L, C, C1, P1), '$flush'(P1, S).
'$fmt_do'(+, N, As, As, C, P, [], S, C1) :- ( N == none -> K = 8 ; K = N ), C0 is C + K, '$seg_len'(P, 0, L), C1 is max(C0, C + L), '$pad'(P, L, C, C1, P1), '$flush'(P1, S).
'$seg_len'([], L, L).
'$seg_len'([X|Xs], A, L) :- ( integer(X) -> B is A + 1 ; B = A ), '$seg_len'(Xs, B, L).
'$pad'(P, L, C, C1, P1) :- Gap is C1 - C - L, ( Gap =< 0 -> P1 = P ; '$fills'(P, 0, K), ( K =:= 0 -> '$rep'(Gap, 32, P, P1) ; '$spread'(P, K, Gap, P1) ) ).
'$fills'([], K, K).
'$fills'([X|Xs], A, K) :- ( integer(X) -> B = A ; B is A + 1 ), '$fills'(Xs, B, K).
'$spread'([], _, _, []).
'$spread'([X|Xs], K, Gap, R) :- ( X = fill(F) -> M is Gap // K, G1 is Gap - M, K1 is K - 1, '$spread'(Xs, K1, G1, R0), '$rep'(M, F, R0, R) ; R = [X|R0], '$spread'(Xs, K, Gap, R0) ).
'$rep'(N, C, L, R) :- ( N =< 0 -> R = L ; N1 is N - 1, '$rep'(N1, C, [C|L], R) ).
'$fmt_int'(A, V) :- ( integer(A) -> V = A ; var(A) -> throw(error(instantiation_error, format/2)) ; throw(error(type_error(integer, A), format/2)) ).
'$point'([0'-|Cs], N, [0'-|R]) :- !, '$point'(Cs, N, R).
'$point'(Cs, N, R) :- ( N =:= 0 -> R = Cs ; length(Cs, L), K is N + 1 - L, ( K > 0 -> '$rep'(K, 0'0, Cs, Cs1) ; Cs1 = Cs ), length(Cs1, L1), I is L1 - N, length(A, I), append(A, B, Cs1), append(A, [0'.|B], R) ).
'$int_fixed'(V, K, Cs) :- ( K =:= 0 -> '$text_codes'(V, Cs) ; W is V * 10 ^ K, '$text_codes'(W, C0), '$point'(C0, K, Cs) ).
'$thousands'([0'-|Cs], [0'-|R]) :- !, '$thousands'(Cs, R).
'$thousands'(Cs, R) :- reverse(Cs, X), '$thou'(X, 0, Y), reverse(Y, R).
'$thou'([], _, []).
'$thou'([C|Cs], N, R) :- ( N =:= 3 -> R = [0',, C|R1], '$thou'(Cs, 1, R1) ; R = [C|R1], N1 is N + 1, '$thou'(Cs, N1, R1) ).

% ---- messages and top level ----
must_be(T, X) :- '$must_be'(T, X).
'$must_be'(integer, X) :- !, '$must_int'(X).
'$must_be'(positive_integer, X) :- !, '$must_int'(X), ( X > 0 -> true ; throw(error(type_error(positive_integer, X), _)) ).
'$must_be'(nonneg, X) :- !, '$must_int'(X), ( X >= 0 -> true ; throw(error(type_error(nonneg, X), _)) ).
'$must_be'(list, X) :- !, ( is_list(X) -> true ; throw(error(type_error(list, X), _)) ).
'$must_be'(boolean, X) :- !, ( var(X) -> throw(error(instantiation_error, _)) ; ( X == true ; X == false ) -> true ; throw(error(type_error(bool, X), _)) ).
'$must_be'(T, X) :- ( var(X) -> throw(error(instantiation_error, _)) ; G =.. [T, X], call(G) -> true ; throw(error(type_error(T, X), _)) ).
type_error(T, X) :- throw(error(type_error(T, X), _)).
domain_error(T, X) :- throw(error(domain_error(T, X), _)).
existence_error(T, X) :- throw(error(existence_error(T, X), _)).
permission_error(A, T, C) :- throw(error(permission_error(A, T, C), _)).
instantiation_error(_) :- throw(error(instantiation_error, _)).
resource_error(R) :- throw(error(resource_error(R), _)).
'$print_message'(K, E) :- flush_output(user_output), '$message'(E, F, As), format(user_error, "~w: ", [K]), format(user_error, F, As), nl(user_error).
'$message'(error(syntax_error(M), read(L, C)), "syntax error at line ~w column ~w: ~w", [L, C, M]) :- !.
'$message'(error(existence_error(procedure, PI), _), "unknown procedure ~q", [PI]) :- !.
'$message'(error(F, C), "~q", [F]) :- var(C), !.
'$message'(error(F, C), "~q in ~q", [F, C]) :- !.
'$message'('$interrupt', "interrupted", []) :- !.
'$message'(E, "uncaught exception ~q", [E]).
'$toplevel' :- repeat, catch('$query', E, ( '$print_message'('Error', E), fail )), !.
'$query' :- ( '$flag'(prompt_off, true) -> true ; write(user_output, '?- ') ), flush_output(user_output),
    read_term(user_input, G, [variable_names(Vs)]), '$eat_line',
    ( G == end_of_file -> nl, halt ; '$answer'(G, Vs), fail ).
'$answer'(G, Vs) :- expand_term(G, G1), ( '$choice'(B0), catch(G1, E, ( '$print_message'('Error', E), E1 = err )), '$choice'(B1), ( E1 == err -> true ; '$show'(Vs), ( B0 == B1 -> write('.'), nl ; '$more' ) ), ! ; write('false.'), nl ).
'$eat_line' :- ( peek_char(user_input, '\n') -> get_char(user_input, _) ; true ).
'$more' :- write(' '), flush_output(user_output), read_term_line(C), ( ( C == (;) ; C == ' ' ; C == n ) -> write(';'), nl, fail ; write('.'), nl ).
read_term_line(C) :- get_char(user_input, C0), ( C0 == '\n' -> C = '.' ; C0 == end_of_file -> C = '.' ; C = C0, '$skip_line' ).
'$skip_line' :- peek_char(user_input, C), ( C == '\n' -> get_char(user_input, _) ; C == end_of_file -> true ; C == ';' -> true ; get_char(user_input, _), '$skip_line' ).
'$show'(Vs) :- answer_text(Vs, A), write(A).
% answer_text(+Bindings, -Atom): variables get letters, residual goals follow.
answer_text(Vs0, A) :- '$visible'(Vs0, Vs), '$values'(Vs, Ts), copy_term(Ts, Ts1, Gs0), '$user_goals'(Gs0, Gs), '$rezip'(Vs, Ts1, Vs1),
    '$alias'(Vs1, [], Vs2), term_variables(Vs2-Gs, Free), '$letters'(Free, 0), '$bindings'(Vs2, Bs), append(Bs, Gs, All),
    ( All == [] -> A = true ; with_output_to(atom(A), '$print_conj'(All)) ).
'$visible'([], []).
'$visible'([N=V|T], R) :- ( sub_atom(N, 0, 1, _, '_') -> R = R1 ; R = [N=V|R1] ), '$visible'(T, R1).
'$values'([], []).
'$values'([_=V|T], [V|Vs]) :- '$values'(T, Vs).
'$rezip'([], [], []).
'$rezip'([N=_|T], [V|Vs], [N=V|R]) :- '$rezip'(T, Vs, R).
'$user_goals'([], []).
'$user_goals'([G|Gs], R) :- ( nonvar(G), G = put_attr(_, _, _) -> R = R1 ; R = [G|R1] ), '$user_goals'(Gs, R1).
% a variable bound to nothing is named after itself; later ones print as equations
'$alias'([], _, []).
'$alias'([N=V|T], Seen, R) :- ( var(V) -> V = '$VARNAME'(N), R = R1 ; R = [N=V|R1] ), '$alias'(T, Seen, R1).
'$letters'([], _).
'$letters'(['$VARNAME'(N)|T], I) :- C is 0'A + I mod 26, K is I // 26, char_code(Ch, C), ( K =:= 0 -> atom_concat('_', Ch, N) ; atom_concat('_', Ch, N0), atom_concat(N0, K, N) ), I1 is I + 1, '$letters'(T, I1).
'$bindings'(Vs, Vs).
'$print_conj'([X]) :- !, '$print_ans'(X).
'$print_conj'([X|Xs]) :- '$print_ans'(X), write(', '), '$print_conj'(Xs).
'$print_ans'(N='$VARNAME'(M)) :- !, write(N), write(' = '), write(M).
'$print_ans'(N=V) :- atom(N), !, write(N), write(' = '), current_output(S), ( acyclic_term(V) -> D = 0 ; D = 8 ), '$write'(S, V, o(true, false, true, D), 699).
'$print_ans'(G) :- current_output(S), '$write'(S, G, o(true, false, true, 0), 999).
'$main'(Args) :- catch('$main_args'(Args, none), E, ( '$print_message'('Error', E), halt(2) )), ( nb_getval('$load_failed', true) -> true ; true ).
'$main_args'([], none) :- !, '$flag'(verbose, _), format("Hornwright Prolog. Type halt. to leave.~n", []), '$toplevel'.
'$main_args'([], loaded) :- !, '$toplevel'.
'$main_args'([], done) :- ( nb_getval('$load_failed', true) -> halt(1) ; halt ).
'$main_args'(['-g', G|As], _) :- !, term_from_text(G, T), ( catch(T, E, ( '$print_message'('Error', E), halt(2) )) -> true ; format(user_error, "Warning: goal failed: ~w~n", [G]), halt(1) ), '$main_args'(As, done).
'$main_args'(['-q'|As], S) :- !, set_prolog_flag(verbose, false), '$main_args'(As, S).
'$main_args'(['-i'|As], _) :- !, '$main_args'(As, loaded).
'$main_args'(['-'|As], _) :- !, consult(user), '$main_args'(As, done).
'$main_args'([F|As], S) :- consult(F), ( S == done -> S1 = done ; S1 = loaded ), '$main_args'(As, S1).
:- nb_setval('$load_failed', false).
