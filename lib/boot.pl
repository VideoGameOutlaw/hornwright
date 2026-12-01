% Hornwright core library: control, all-solutions, consult, streams, flags.
% Loaded clause by clause at start-up, so nothing here may use DCG notation.

'$wakeup'(L, G) :- '$run_wake'(L), call(G).
'$run_wake'(L) :- '$rev_wake'(L, [], R), '$wake_each'(R).
'$rev_wake'([], R, R).
'$rev_wake'([X|Xs], A, R) :- '$rev_wake'(Xs, [X|A], R).
'$wake_each'([]).
'$wake_each'([wakeup(Atts, Value)|T]) :- '$wake_atts'(Atts, Value), '$wake_each'(T).
'$wake_atts'([], _).
'$wake_atts'(att(M, V, Rest), Value) :- '$unify_hook'(M, V, Value), '$wake_atts'(Rest, Value).
'$unify_hook'(M, V, Value) :- attr_unify_hook(M, V, Value), !.

'$undefined'(PI, G) :- '$autoload'(PI), !, call(G).
'$undefined'(PI, _) :- current_prolog_flag(unknown, F), '$undefined_flag'(F, PI).
'$undefined_flag'(error, PI) :- throw(error(existence_error(procedure, PI), PI)).
'$undefined_flag'(fail, _) :- fail.
'$undefined_flag'(warning, PI) :- format(user_error, "Warning: unknown procedure ~q~n", [PI]), fail.

% ---- control ----
(A, B) :- call((A, B)).
(A ; B) :- call((A ; B)).
(A -> B) :- call((A -> B)).
(A *-> B) :- call((A *-> B)).
\+ G :- \+ call(G).
_:G :- call(G).
once(G) :- call(G), !.
ignore(G) :- (call(G) -> true ; true).
not(G) :- \+ call(G).
forall(C, A) :- \+ (call(C), \+ call(A)).
repeat.
repeat :- repeat.
X \= Y :- \+ X = Y.
apply(G, Xs) :- G =.. L0, append(L0, Xs, L1), G2 =.. L1, call(G2).
halt :- halt(0).
halt(X) :- flush_output(user_output), '$halt'(X).
call_cleanup(G, C) :- setup_call_cleanup(true, G, C).
setup_call_cleanup(S, G, C) :-
    once(S),
    catch(G, E, true) -> ( ignore(C), ( nonvar(E) -> throw(E) ; true ) ) ; ( ignore(C), fail ).
findall(T, G, L) :- findall(T, G, L, []).
findall(T, G, L, Tail) :- '$partial'(L), '$partial'(Tail), '$fa_push', '$findall'(T, G, L, Tail).
'$findall'(T, G, _, _) :- call(G), '$fa_add'(T), fail.
'$findall'(_, _, L, Tail) :- '$fa_pop'(L0, Tail), L = L0.
'$partial'(L) :- '$list_kind'(L, K, _), ( K < 2 -> true ; throw(error(type_error(list, L), _)) ).
findnsols(N, T, G, L) :- findall(T, limit(N, G), L).
limit(N, G) :- N > 0, S = c(0), call(G), arg(1, S, C0), C is C0 + 1, ( C =:= N -> ! ; nb_setarg(1, S, C) ).
call_nth(G, N) :- S = c(0), call(G), arg(1, S, C0), C is C0 + 1, nb_setarg(1, S, C), ( integer(N) -> C =:= N, ! ; N = C ).
aggregate_all(count, G, C) :- !, findall(x, G, L), length(L, C).
aggregate_all(count(T), G, C) :- !, findall(T, G, L), length(L, C).
aggregate_all(sum(E), G, S) :- !, findall(E, G, L), sum_list(L, S).
aggregate_all(max(E, W), G, max(M, X)) :- !, findall(E-W, G, L), L \== [], '$max_pair'(L, M, X).
aggregate_all(min(E, W), G, min(M, X)) :- !, findall(E-W, G, L), L \== [], '$min_pair'(L, M, X).
aggregate_all(max(E), G, M) :- !, findall(E, G, L), L \== [], max_list(L, M).
aggregate_all(min(E), G, M) :- !, findall(E, G, L), L \== [], min_list(L, M).
aggregate_all(bag(E), G, L) :- !, findall(E, G, L).
aggregate_all(set(E), G, S) :- findall(E, G, L), sort(L, S).
'$max_pair'([E-W|T], M, X) :- V is E, '$max_pair'(T, V, W, M, X).
'$max_pair'([], M, X, M, X).
'$max_pair'([E-W|T], M0, X0, M, X) :- V is E, ( V > M0 -> '$max_pair'(T, V, W, M, X) ; '$max_pair'(T, M0, X0, M, X) ).
'$min_pair'([E-W|T], M, X) :- V is E, '$min_pair'(T, V, W, M, X).
'$min_pair'([], M, X, M, X).
'$min_pair'([E-W|T], M0, X0, M, X) :- V is E, ( V < M0 -> '$min_pair'(T, V, W, M, X) ; '$min_pair'(T, M0, X0, M, X) ).

% ---- bagof and setof ----
_ ^ G :- call(G).
'$strip_carets'(G, G, []) :- var(G), !.
'$strip_carets'(V^G, Goal, [V|Vs]) :- !, '$strip_carets'(G, Goal, Vs).
'$strip_carets'(_:G, Goal, Vs) :- !, '$strip_carets'(G, Goal, Vs).
'$strip_carets'(G, G, []).
bagof(T, G, L) :-
    '$partial'(L), '$strip_carets'(G, Goal, Bound),
    ( var(Goal) -> throw(error(instantiation_error, bagof/3)) ; true ),
    ( callable(Goal) -> true ; throw(error(type_error(callable, Goal), bagof/3)) ),
    term_variables(Goal, GV), term_variables(T-Bound, BV), '$var_subtract'(GV, BV, Ws),
    ( Ws == [] -> findall(T, Goal, L0), L0 \== [], L = L0
    ; W =.. [v|Ws], findall(W-T, Goal, Ps), Ps \== [], keysort(Ps, Sorted), '$bag_pick'(Sorted, W, L) ).
'$bag_pick'([W1-T1|Ps], W, L) :-
    '$bag_same'(Ps, W1, Ts, Rest),
    ( Rest == [] -> W = W1, L = [T1|Ts]
    ; ( W = W1, L = [T1|Ts] ; '$bag_pick'(Rest, W, L) ) ).
'$bag_same'([], _, [], []).
'$bag_same'([W-T|Ps], W1, Ts, Rest) :-
    ( W =@= W1 -> W = W1, Ts = [T|Ts1], '$bag_same'(Ps, W1, Ts1, Rest)
    ; Rest = [W-T|Rest1], '$bag_same'(Ps, W1, Ts, Rest1) ).
'$var_subtract'([], _, []).
'$var_subtract'([V|Vs], Bs, R) :- ( '$var_memq'(V, Bs) -> R = R1 ; R = [V|R1] ), '$var_subtract'(Vs, Bs, R1).
'$var_memq'(V, [X|Xs]) :- ( V == X -> true ; '$var_memq'(V, Xs) ).
setof(T, G, S) :- '$partial'(S), bagof(T, G, L), sort(L, S0), S = S0.

% ---- term construction ----
arg(N, T, A) :- integer(N), !, '$arg'(N, T, A).
arg(N, T, A) :- var(N), !,
    ( var(T) -> throw(error(instantiation_error, arg/3)) ; true ),
    ( compound(T) -> true ; throw(error(type_error(compound, T), arg/3)) ),
    functor(T, _, K), between(1, K, N), '$arg'(N, T, A).
arg(N, _, _) :- throw(error(type_error(integer, N), arg/3)).
compound_name_arguments(T, N, As) :- T =.. [N|As].
compound_name_arity(T, N, A) :- functor(T, N, A).
between(L, H, X) :- integer(X), !, '$must_int'(L), '$must_inth'(H), X >= L, ( H == inf -> true ; H == infinite -> true ; X =< H ).
between(L, H, X) :- '$must_int'(L), '$must_inth'(H), ( var(X) -> true ; throw(error(type_error(integer, X), between/3)) ),
    ( integer(H) -> L =< H, '$between'(L, H, X) ; '$from'(L, X) ).
'$between'(L, H, X) :- ( L =:= H -> X = L ; '$between2'(L, H, X) ).
'$between2'(L, _, L).
'$between2'(L, H, X) :- L1 is L + 1, '$between'(L1, H, X).
'$from'(L, L).
'$from'(L, X) :- L1 is L + 1, '$from'(L1, X).
'$must_int'(X) :- ( integer(X) -> true ; var(X) -> throw(error(instantiation_error, _)) ; throw(error(type_error(integer, X), _)) ).
'$must_inth'(X) :- ( X == inf -> true ; X == infinite -> true ; '$must_int'(X) ).
succ(X, Y) :- integer(X), !, ( X < 0 -> throw(error(type_error(not_less_than_zero, X), succ/2)) ; Y is X + 1 ).
succ(X, Y) :- integer(Y), !, ( var(X) -> true ; throw(error(type_error(integer, X), succ/2)) ), ( Y < 0 -> throw(error(type_error(not_less_than_zero, Y), succ/2)) ; Y > 0, X is Y - 1 ).
succ(X, Y) :- ( nonvar(X) -> '$must_int'(X) ; true ), '$must_int'(Y), '$must_int'(X).
plus(X, Y, Z) :- ( var(Z) -> Z is X + Y ; var(Y) -> Y is Z - X ; X is Z - Y ).
tab(N) :- current_output(S), tab(S, N).
tab(S, N) :- K is N, '$tab'(K, S).
'$tab'(K, S) :- ( K > 0 -> put_char(S, ' '), K1 is K - 1, '$tab'(K1, S) ; true ).
numbervars(T, S, E) :- term_variables(T, Vs), '$numvars'(Vs, S, E).
'$numvars'([], E, E).
'$numvars'(['$VAR'(S)|Vs], S, E) :- S1 is S + 1, '$numvars'(Vs, S1, E).
subsumes_term(G, S) :- \+ \+ ( term_variables(S, V1), unify_with_occurs_check(G, S), term_variables(V1, V2), V2 == V1 ).
cyclic_term(T) :- \+ acyclic_term(T).

% ---- atoms and strings ----
atom_concat(A, B, C) :- nonvar(A), nonvar(B), !, '$concat'(A, B, C0), ( var(C) -> C = C0 ; atomic(C) -> C = C0 ; throw(error(type_error(atomic, C), atom_concat/3)) ).
atom_concat(A, B, C) :- var(C), !, ( nonvar(A), \+ atomic(A) -> throw(error(type_error(atomic, A), atom_concat/3)) ; nonvar(B), \+ atomic(B) -> throw(error(type_error(atomic, B), atom_concat/3)) ; throw(error(instantiation_error, atom_concat/3)) ).
atom_concat(_, _, C) :- \+ atomic(C), !, throw(error(type_error(atomic, C), atom_concat/3)).
atom_concat(A, B, C) :- nonvar(A), !, ( atomic(A) -> true ; throw(error(type_error(atomic, A), atom_concat/3)) ), '$strip_prefix'(C, A, B).
atom_concat(A, B, C) :- nonvar(B), !, ( atomic(B) -> true ; throw(error(type_error(atomic, B), atom_concat/3)) ), '$strip_suffix'(C, B, A).
atom_concat(A, B, C) :- atom_length(C, N), between(0, N, I), J is N - I, '$slice'(C, 0, I, A), '$slice'(C, I, J, B).
sub_atom(A, B, L, R, S) :- '$sub_check'(A, B, L, R, S), '$sub_text'(A, B, L, R, S).
'$sub_check'(A, B, L, R, S) :-
    ( var(A) -> throw(error(instantiation_error, sub_atom/5)) ; atom(A) -> true ; string(A) -> true ; throw(error(type_error(atom, A), sub_atom/5)) ),
    '$opt_nat'(B), '$opt_nat'(L), '$opt_nat'(R),
    ( var(S) -> true ; atom(S) -> true ; string(S) -> true ; throw(error(type_error(atom, S), sub_atom/5)) ).
'$opt_nat'(X) :- ( var(X) -> true ; integer(X) -> ( X < 0 -> throw(error(domain_error(not_less_than_zero, X), sub_atom/5)) ; true ) ; throw(error(type_error(integer, X), sub_atom/5)) ).
'$sub_text'(A, B, L, R, S) :- nonvar(S), !, string_length(S, L), string_length(A, N),
    ( integer(B) -> '$slice'(A, B, L, S0), S0 == S, R is N - B - L
    ; integer(R) -> B is N - L - R, B >= 0, '$slice'(A, B, L, S0), S0 == S
    ; '$sub_find'(A, S, 0, B), R is N - B - L ).
'$sub_text'(A, B, L, R, S) :- string_length(A, N),
    ( integer(B) -> B =< N, ( integer(L) -> R is N - B - L, R >= 0 ; integer(R) -> L is N - B - R, L >= 0 ; M is N - B, between(0, M, L), R is N - B - L )
    ; integer(L) -> ( integer(R) -> B is N - L - R, B >= 0 ; M is N - L, M >= 0, between(0, M, B), R is N - B - L )
    ; integer(R) -> M is N - R, M >= 0, between(0, M, B), L is N - B - R
    ; between(0, N, B), M is N - B, between(0, M, L), R is N - B - L ),
    '$slice'(A, B, L, S).
'$sub_find'(A, S, F, B) :- '$find'(A, S, F, P), '$sub_find2'(A, S, P, B).
'$sub_find2'(_, _, P, P).
'$sub_find2'(A, S, P, B) :- F is P + 1, '$sub_find'(A, S, F, B).
sub_string(A0, B, L, R, S) :- text_to_atom(A0, A), ( var(S) -> '$sub_text'(A, B, L, R, S0), '$to_string'(S0, S) ; text_to_atom(S, S1), '$sub_text'(A, B, L, R, S1) ).
atom_string(A, S) :- ( var(A) -> text_to_atom(S, A) ; '$to_string'(A, S) ).
number_string(N, S) :- ( var(S) -> '$to_string'(N, S) ; text_to_atom(S, A), atom_number(A, N) ).
string_concat(A, B, C) :- ( nonvar(A), nonvar(B) -> '$string_concat'(A, B, C) ; atom_concat(A1, B1, C), atom_string(A1, A), atom_string(B1, B) ).
string_chars(S, Cs) :- ( var(S) -> '$to_string'(Cs, S) ; '$text_chars'(S, Cs) ).
string_codes(S, Cs) :- ( var(S) -> '$to_string'(Cs, S) ; '$text_codes'(S, Cs) ).
string_code(I, S, C) :- I1 is I - 1, '$slice'(S, I1, 1, A), char_code(A, C).
term_to_atom(T, A) :- ( var(T), nonvar(A) -> term_from_text(A, T) ; with_output_to(atom(A), writeq(T)) ).
term_string(T, S) :- ( var(T), nonvar(S) -> term_from_text(S, T) ; with_output_to(string(S), writeq(T)) ).
term_from_text(X, T) :- term_from_text(X, T, _).
term_from_text(X, T, Bs) :- '$text_codes'(X, Cs0), append(Cs0, " .", Cs), '$open_text'(Cs, S), catch(read_term(S, T, [variable_names(Bs)]), E, (close(S), throw(E))), close(S).
read_term_from_atom(A, T, _) :- term_from_text(A, T).
sformat(S, F, A) :- format(string(S), F, A).
upcase_atom(A, U) :- '$case'(upper, A, U).
downcase_atom(A, U) :- '$case'(lower, A, U).
string_upper(A, U) :- '$case'(upper, A, B), '$to_string'(B, U).
string_lower(A, U) :- '$case'(lower, A, B), '$to_string'(B, U).
atomic_list_concat(L, A) :- atomic_list_concat(L, '', A).
atomic_list_concat(L, Sep, A) :- ground(L), is_list(L), !, '$join'(L, Sep, A).
atomic_list_concat(L, Sep, A) :- Sep \== '', '$split'(A, Sep, L0), L = L0.
'$join'([], _, '').
'$join'([X|Xs], Sep, A) :- with_output_to(atom(A), '$join_out'(Xs, X, Sep)).
'$join_out'([], X, _) :- write(X).
'$join_out'([Y|Ys], X, Sep) :- write(X), write(Sep), '$join_out'(Ys, Y, Sep).
'$split'(A, Sep, [H|T]) :- ( '$find'(A, Sep, 0, P) -> '$slice'(A, 0, P, H), string_length(Sep, L), string_length(A, N), B is P + L, R is N - B, '$slice'(A, B, R, Rest), '$split'(Rest, Sep, T) ; H = A, T = [] ).
split_string(S, Sep, Pad, Parts) :- '$text_codes'(S, Cs), '$text_codes'(Sep, Ss), '$text_codes'(Pad, Ps), '$split_codes'(Cs, Ss, Fs), '$strip_all'(Fs, Ps, Parts).
'$split_codes'(Cs, [], [Cs]) :- !.
'$split_codes'([], _, [[]]).
'$split_codes'([C|Cs], Ss, Fs) :- ( memberchk(C, Ss) -> Fs = [[]|Fs1], '$split_codes'(Cs, Ss, Fs1) ; '$split_codes'(Cs, Ss, [F|Fs1]), Fs = [[C|F]|Fs1] ).
'$strip_all'([], _, []).
'$strip_all'([F|Fs], Ps, [S|Ss]) :- '$lstrip'(F, Ps, F1), reverse(F1, R), '$lstrip'(R, Ps, R1), reverse(R1, F2), '$to_string'(F2, S), '$strip_all'(Fs, Ps, Ss).
'$lstrip'([C|Cs], Ps, R) :- memberchk(C, Ps), !, '$lstrip'(Cs, Ps, R).
'$lstrip'(Cs, _, Cs).
char_conversion(X, Y) :- '$one_char'(X), '$one_char'(Y), '$char_conversion'(X, Y).
'$one_char'(X) :- ( var(X) -> throw(error(instantiation_error, char_conversion/2)) ; atom(X), atom_length(X, 1) -> true ; throw(error(type_error(character, X), char_conversion/2)) ).
current_char_conversion(X, Y) :- ( nonvar(X) -> '$one_char'(X) ; between(0, 127, C), char_code(X, C) ), '$cur_char_conversion'(X, Y).
char_type(C, T) :- char_code(C, N), code_type(N, T).
code_type(N, digit(W)) :- !, N >= 0'0, N =< 0'9, W is N - 0'0.
code_type(C, T) :- ( atom(C) -> char_code(C, N) ; N = C ), '$ctype'(T, N).
'$ctype'(digit, N) :- N >= 0'0, N =< 0'9.
'$ctype'(alpha, N) :- ( N >= 0'a, N =< 0'z -> true ; N >= 0'A, N =< 0'Z -> true ; N =:= 0'_ -> true ; N >= 0'0, N =< 0'9 ).
'$ctype'(alnum, N) :- ( N >= 0'a, N =< 0'z -> true ; N >= 0'A, N =< 0'Z -> true ; N >= 0'0, N =< 0'9 ).
'$ctype'(csym, N) :- '$ctype'(alpha, N).
'$ctype'(space, N) :- ( N =:= 32 -> true ; N >= 9, N =< 13 ).
'$ctype'(white, N) :- ( N =:= 32 -> true ; N =:= 9 ).
'$ctype'(upper, N) :- N >= 0'A, N =< 0'Z.
'$ctype'(lower, N) :- N >= 0'a, N =< 0'z.
'$ctype'(punct, N) :- N > 32, N < 127, \+ '$ctype'(alnum, N).
'$ctype'(end_of_line, N) :- N >= 10, N =< 13.

% ---- operators and flags ----
op(P, T, Os) :-
    ( var(P) -> throw(error(instantiation_error, op/3)) ; integer(P) -> true ; throw(error(type_error(integer, P), op/3)) ),
    ( var(T) -> throw(error(instantiation_error, op/3)) ; atom(T) -> true ; throw(error(type_error(atom, T), op/3)) ),
    ( P >= 0, P =< 1200 -> true ; throw(error(domain_error(operator_priority, P), op/3)) ),
    ( memberchk(T, [xfx, xfy, yfx, fx, fy, xf, yf]) -> true ; throw(error(domain_error(operator_specifier, T), op/3)) ),
    '$op_list'(Os, L), '$op_check'(L, P, T), '$op_each'(L, P, T).
'$op_list'(Os, _) :- var(Os), !, throw(error(instantiation_error, op/3)).
'$op_list'([], [[]]) :- !.
'$op_list'(_:O, L) :- !, '$op_list'(O, L).
'$op_list'(O, [O]) :- atom(O), !.
'$op_list'(L, L) :- L = [_|_], !, '$list_kind'(L, K, _), ( K =:= 0 -> true ; K =:= 1 -> throw(error(instantiation_error, op/3)) ; throw(error(type_error(list, L), op/3)) ).
'$op_list'(O, _) :- throw(error(type_error(list, O), op/3)).
'$op_check'([], _, _).
'$op_check'([O|Os], P, T) :-
    ( var(O) -> throw(error(instantiation_error, op/3)) ; atom(O) -> true ; throw(error(type_error(atom, O), op/3)) ),
    ( O == (',') -> throw(error(permission_error(modify, operator, ','), op/3)) ; true ),
    ( ( O == [] ; O == {} ) -> throw(error(permission_error(create, operator, O), op/3)) ; true ),
    ( O == ('|'), ( \+ memberchk(T, [xfx, xfy, yfx]) ; P < 1001, P > 0 ) -> throw(error(permission_error(create, operator, '|'), op/3)) ; true ),
    '$op_get'(O, Cur),
    ( memberchk(T, [xfx, xfy, yfx]), member(op(_, U, _), Cur), memberchk(U, [xf, yf]) -> throw(error(permission_error(create, operator, O), op/3)) ; true ),
    ( memberchk(T, [xf, yf]), member(op(_, U2, _), Cur), memberchk(U2, [xfx, xfy, yfx]) -> throw(error(permission_error(create, operator, O), op/3)) ; true ),
    '$op_check'(Os, P, T).
'$op_each'([], _, _).
'$op_each'([O|Os], P, T) :- '$op'(P, T, O), '$op_each'(Os, P, T).
current_op(P, T, O) :-
    ( var(P) -> true ; integer(P), P >= 0, P =< 1200 -> true ; throw(error(domain_error(operator_priority, P), current_op/3)) ),
    ( var(T) -> true ; memberchk(T, [xfx, xfy, yfx, fx, fy, xf, yf]) -> true ; throw(error(domain_error(operator_specifier, T), current_op/3)) ),
    ( var(O) -> '$ops'(L) ; atom(O) -> '$op_get'(O, L) ; throw(error(type_error(atom, O), current_op/3)) ),
    member(op(P, T, O), L).
:- '$set_pred'('$flag'(_, _), dynamic, true).
'$flag'(bounded, false).
'$flag'(integer_rounding_function, toward_zero).
'$flag'(char_conversion, off).
'$flag'(debug, off).
'$flag'(max_arity, unbounded).
'$flag'(unknown, error).
'$flag'(double_quotes, codes).
'$flag'(occurs_check, false).
'$flag'(gc_stress, false).
'$flag'(verbose, true).
'$flag_values'(char_conversion, [on, off]).
'$flag_values'(debug, [on, off]).
'$flag_values'(unknown, [error, fail, warning]).
'$flag_values'(double_quotes, [codes, chars, atom, string]).
'$flag_values'(occurs_check, [true, false, error]).
'$flag_values'(gc_stress, [true, false]).
'$flag_values'(verbose, [true, false]).
current_prolog_flag(F, V) :- ( var(F) -> true ; atom(F) -> ( '$flag'(F, _) -> true ; throw(error(domain_error(prolog_flag, F), current_prolog_flag/2)) ) ; throw(error(type_error(atom, F), current_prolog_flag/2)) ), '$flag'(F, V).
set_prolog_flag(F, V) :-
    ( ( var(F) ; var(V) ) -> throw(error(instantiation_error, set_prolog_flag/2)) ; atom(F) -> true ; throw(error(type_error(atom, F), set_prolog_flag/2)) ),
    ( '$flag'(F, _) -> true ; throw(error(domain_error(prolog_flag, F), set_prolog_flag/2)) ),
    ( '$flag_values'(F, Vs) -> ( memberchk(V, Vs) -> true ; throw(error(domain_error(flag_value, F+V), set_prolog_flag/2)) ) ; throw(error(permission_error(modify, flag, F), set_prolog_flag/2)) ),
    '$retract'('$flag'(F, _), true), !, assertz('$flag'(F, V)), '$set_flag'(F, V).
statistics(K, V) :- atom(K), memberchk(K, [inferences, cputime, walltime, gc, gctime, heap, trail, env, choice, atoms]), !, '$stat'(K, V).
statistics(runtime, [T, T]) :- '$stat'(cputime, T).
set_random(seed(X)) :- '$seed'(X).
random(X) :- X is random_float.
random_between(L, H, X) :- X is L + random(H - L + 1).

% ---- database ----
clause(H, B) :- '$head'(H, H1),
    ( var(H1) -> throw(error(instantiation_error, clause/2)) ; callable(H1) -> true ; throw(error(type_error(callable, H1), clause/2)) ),
    ( var(B) -> true ; callable(B) -> true ; throw(error(type_error(callable, B), clause/2)) ),
    ( '$pred'(H1, K, Fs, _), ( K \== user, K \== undefined ; memberchk(system, Fs) ) -> functor(H1, N, A), throw(error(permission_error(access, private_procedure, N/A), clause/2)) ; true ),
    '$clause'(H1, B).
retract(C) :- '$head'(C, C1), ( var(C1) -> throw(error(instantiation_error, retract/1)) ; C1 = (H0 :- B) -> '$head'(H0, H) ; H = C1, B = true ),
    ( var(H) -> throw(error(instantiation_error, retract/1)) ; callable(H) -> true ; throw(error(type_error(callable, H), retract/1)) ),
    '$must_dynamic'(H, modify, retract/1), '$retract'(H, B).
'$must_dynamic'(H, Act, Ctx) :- ( '$pred'(H, K, Fs, _), K \== undefined, \+ memberchk(dynamic, Fs) -> functor(H, N, A), throw(error(permission_error(Act, static_procedure, N/A), Ctx)) ; true ).
retractall(H0) :- '$head'(H0, H), ( var(H) -> throw(error(instantiation_error, retractall/1)) ; callable(H) -> true ; throw(error(type_error(callable, H), retractall/1)) ),
    '$must_dynamic'(H, modify, retractall/1), '$set_pred'(H, dynamic, true), ( '$retract'(H, _), fail ; true ).
abolish(PI0) :- '$head'(PI0, PI), '$pi_check'(PI, abolish/1, N, A), functor(H, N, A), '$must_dynamic'(H, modify, abolish/1), '$erase_all'(H), '$undefine'(H).
'$pi_check'(PI, C, N, A) :-
    ( var(PI) -> throw(error(instantiation_error, C)) ; PI = N/A -> true ; throw(error(type_error(predicate_indicator, PI), C)) ),
    ( ( var(N) ; var(A) ) -> throw(error(instantiation_error, C)) ; true ),
    ( integer(A) -> true ; throw(error(type_error(integer, A), C)) ),
    ( atom(N) -> true ; throw(error(type_error(atom, N), C)) ),
    ( A < 0 -> throw(error(domain_error(not_less_than_zero, A), C)) ; true ),
    ( A > 900 -> throw(error(representation_error(max_arity), C)) ; true ).
current_predicate(PI0) :- ( nonvar(PI0), PI0 = _:PI -> true ; PI = PI0 ),
    ( var(PI) -> true ; PI = N/A -> ( var(N) -> true ; atom(N) -> true ; throw(error(type_error(predicate_indicator, PI), current_predicate/1)) ), ( var(A) -> true ; integer(A) -> true ; throw(error(type_error(predicate_indicator, PI), current_predicate/1)) ) ; throw(error(type_error(predicate_indicator, PI), current_predicate/1)) ),
    PI = N/A,
    ( atom(N), integer(A) -> A >= 0, functor(H, N, A), '$pred'(H, user, Fs, K), \+ memberchk(system, Fs), K > 0
    ; '$preds'(user, L), member(N/A, L), functor(H, N, A), '$pred'(H, user, _, K), K > 0 ).
predicate_property(H, P) :- '$head'(H, H1), callable(H1), '$pred'(H1, K, Fs, N), K \== undefined,
    ( P = defined ; K == user, P = number_of_clauses(N) ; memberchk(system, Fs), P = built_in ; memberchk(dynamic, Fs), P = dynamic ; \+ memberchk(dynamic, Fs), P = static ; memberchk(tabled, Fs), P = tabled ).
'$pis'(X, _) :- var(X), !, throw(error(instantiation_error, _)).
'$pis'([], []) :- !.
'$pis'([X|Xs], L) :- !, '$pis'(X, L1), '$pis'(Xs, L2), append(L1, L2, L).
'$pis'((X, Y), L) :- !, '$pis'(X, L1), '$pis'(Y, L2), append(L1, L2, L).
'$pis'(_:X, L) :- !, '$pis'(X, L).
'$pis'(N//A, L) :- !, B is A + 2, '$pis'(N/B, L).
'$pis'(PI, [H]) :- '$pi_check'(PI, dynamic/1, N, A), functor(H, N, A).
'$mark'(Spec, Flag) :- '$pis'(Spec, Hs), '$mark_each'(Hs, Flag).
'$mark_each'([], _).
'$mark_each'([H|Hs], F) :- '$set_pred'(H, F, true), '$mark_each'(Hs, F).
dynamic(S) :- '$mark'(S, dynamic).
discontiguous(S) :- '$mark'(S, discontiguous).
multifile(S) :- '$mark'(S, multifile).
module_transparent(_).
meta_predicate(_).
initialization(G) :- ( '$loading'(_) -> assertz('$init'(G)) ; call(G) ).
initialization(G, _) :- initialization(G).
:- '$set_pred'('$init'(_), dynamic, true), '$set_pred'('$loading'(_), dynamic, true), '$set_pred'('$seen'(_, _), dynamic, true), '$set_pred'('$loaded'(_), dynamic, true), '$set_pred'('$op_undo'(_, _, _), dynamic, true).
:- '$set_pred'(term_expansion(_, _), dynamic, true), '$set_pred'(goal_expansion(_, _), dynamic, true), '$set_pred'(term_expansion(_, _), system, false).
:- '$set_pred'(attr_unify_hook(_, _, _), dynamic, true), '$set_pred'(attribute_goals(_, _, _), dynamic, true), '$set_pred'(portray(_), dynamic, true), '$set_pred'('$table_mode'(_, _), dynamic, true).
:- '$set_pred'(attr_unify_hook(_, _, _), multifile, true), '$set_pred'(attribute_goals(_, _, _), multifile, true), '$set_pred'('$table_mode'(_, _), multifile, true), '$set_pred'(term_expansion(_, _), multifile, true).

% ---- streams ----
open(F, M, S) :- open(F, M, S, []).
open(F, M, S, Opts) :-
    ( ( var(F) ; var(M) ) -> throw(error(instantiation_error, open/4)) ; true ),
    '$list_kind'(Opts, K, _), ( K =:= 1 -> throw(error(instantiation_error, open/4)) ; K > 1 -> throw(error(type_error(list, Opts), open/4)) ; true ),
    '$open_opts'(Opts, text, Ty, [], Al, eof_code, Eof),
    ( atom(M) -> true ; throw(error(type_error(atom, M), open/4)) ),
    ( var(S) -> true ; throw(error(uninstantiation_error(S), open/4)) ),
    ( memberchk(M, [read, write, append]) -> true ; throw(error(domain_error(io_mode, M), open/4)) ),
    ( ( atom(F) ; string(F) ) -> true ; throw(error(domain_error(source_sink, F), open/4)) ),
    ( Al \== [], catch('$stream_id'(Al, _), _, fail) -> throw(error(permission_error(open, source_sink, alias(Al)), open/4)) ; true ),
    '$open'(F, M, S, Ty, Al, Eof).
'$open_opts'([], T, T, A, A, E, E).
'$open_opts'([O|Os], T0, T, A0, A, E0, E) :-
    ( var(O) -> throw(error(instantiation_error, open/4)) ; true ),
    ( O = type(X), memberchk(X, [text, binary]) -> '$open_opts'(Os, X, T, A0, A, E0, E)
    ; O = alias(X), atom(X) -> '$open_opts'(Os, T0, T, X, A, E0, E)
    ; O = eof_action(X), memberchk(X, [error, eof_code, reset]) -> '$open_opts'(Os, T0, T, A0, A, X, E)
    ; O = reposition(X), memberchk(X, [true, false]) -> '$open_opts'(Os, T0, T, A0, A, E0, E)
    ; O = encoding(_) -> '$open_opts'(Os, T0, T, A0, A, E0, E)
    ; compound(O), arg(1, O, X), var(X) -> throw(error(instantiation_error, open/4))
    ; throw(error(domain_error(stream_option, O), open/4)) ).
close(S) :- close(S, []).
close(S, Opts) :- '$list_kind'(Opts, K, _), ( K =:= 1 -> throw(error(instantiation_error, close/2)) ; K > 1 -> throw(error(type_error(list, Opts), close/2)) ; true ),
    ( member(O, Opts), O \= force(true), O \= force(false) -> ( var(O) -> throw(error(instantiation_error, close/2)) ; throw(error(domain_error(close_option, O), close/2)) ) ; true ), '$close'(S).
flush_output :- current_output(S), flush_output(S).
at_end_of_stream :- current_input(S), at_end_of_stream(S).
get_char(C) :- current_input(S), get_char(S, C).
peek_char(C) :- current_input(S), peek_char(S, C).
get_code(C) :- current_input(S), get_code(S, C).
peek_code(C) :- current_input(S), peek_code(S, C).
get_byte(C) :- current_input(S), get_byte(S, C).
peek_byte(C) :- current_input(S), peek_byte(S, C).
put_char(C) :- current_output(S), put_char(S, C).
put_code(C) :- current_output(S), put_code(S, C).
put_byte(C) :- current_output(S), put_byte(S, C).
stream_property(S, P) :-
    ( var(S) -> true ; S = '$stream'(_) -> true ; throw(error(domain_error(stream, S), stream_property/2)) ),
    ( var(P) -> true ; '$known_prop'(P) -> true ; throw(error(domain_error(stream_property, P), stream_property/2)) ),
    ( nonvar(S) -> '$stream_id'(S, _) ; '$streams'(L), member(S, L) ), '$stream_props'(S, Ps), member(P, Ps).
'$known_prop'(P) :- callable(P), functor(P, N, A), memberchk(N/A, [type/1, reposition/1, position/1, line_count/1, alias/1, file_name/1, mode/1, input/0, output/0, end_of_stream/1, eof_action/1]).
set_stream_position(S, P) :- ( ( var(S) ; var(P) ) -> throw(error(instantiation_error, set_stream_position/2)) ; '$stream_id'(S, S1) -> ( P = '$pos'(_, _, _) -> throw(error(permission_error(reposition, stream, S1), set_stream_position/2)) ; throw(error(domain_error(stream_position, P), set_stream_position/2)) ) ).
current_stream(S) :- '$streams'(L), member(S, L).
read(T) :- current_input(S), read_term(S, T, []).
read(S, T) :- read_term(S, T, []).
read_term(T, O) :- current_input(S), read_term(S, T, O).
read_term(S, T, Opts) :- '$list_kind'(Opts, K, _), ( K =:= 1 -> throw(error(instantiation_error, read_term/3)) ; K > 1 -> throw(error(type_error(list, Opts), read_term/3)) ; true ),
    '$read_opts'(Opts, O), '$read'(S, T, V, N, G, P), '$read_fill'(O, V, N, G, P).
'$read_opts'([], []).
'$read_opts'([O|Os], R) :- ( var(O) -> throw(error(instantiation_error, read_term/3)) ; O = variables(_) -> R = [O|R1] ; O = variable_names(_) -> R = [O|R1] ; O = singletons(_) -> R = [O|R1] ; O = term_position(_) -> R = [O|R1] ; throw(error(domain_error(read_option, O), read_term/3)) ), '$read_opts'(Os, R1).
'$read_fill'([], _, _, _, _).
'$read_fill'([O|Os], V, N, G, P) :- ( O = variables(V) -> true ; O = variable_names(N) -> true ; O = singletons(G) -> true ; O = term_position(P) ), '$read_fill'(Os, V, N, G, P).
write_term(T, O) :- current_output(S), write_term(S, T, O).
write_term(S, T, Opts) :- '$list_kind'(Opts, K, _), ( K =:= 1 -> throw(error(instantiation_error, write_term/3)) ; K > 1 -> throw(error(type_error(list, Opts), write_term/3)) ; true ),
    '$write_opts'(Opts, false, Q, false, I, false, N, 0, D, [], VN),
    ( VN == [] -> '$write'(S, T, o(Q, I, N, D), 1200) ; \+ \+ ( '$bind_names'(VN), '$write'(S, T, o(Q, I, true, D), 1200) ) ).
'$bind_names'([]).
'$bind_names'([N=V|T]) :- ( var(V) -> V = '$VARNAME'(N) ; true ), '$bind_names'(T).
'$write_opts'([], Q, Q, I, I, N, N, D, D, V, V).
'$write_opts'([O|Os], Q0, Q, I0, I, N0, N, D0, D, V0, V) :-
    ( var(O) -> throw(error(instantiation_error, write_term/3))
    ; O = quoted(B), '$bool'(B, O) -> '$write_opts'(Os, B, Q, I0, I, N0, N, D0, D, V0, V)
    ; O = ignore_ops(B), '$bool'(B, O) -> '$write_opts'(Os, Q0, Q, B, I, N0, N, D0, D, V0, V)
    ; O = numbervars(B), '$bool'(B, O) -> '$write_opts'(Os, Q0, Q, I0, I, B, N, D0, D, V0, V)
    ; O = max_depth(B), integer(B) -> '$write_opts'(Os, Q0, Q, I0, I, N0, N, B, D, V0, V)
    ; O = variable_names(B), is_list(B) -> '$write_opts'(Os, Q0, Q, I0, I, N0, N, D0, D, B, V)
    ; ( O = spacing(_) ; O = fullstop(_) ; O = portray(_) ; O = cycles(_) ; O = attributes(_) ) -> '$write_opts'(Os, Q0, Q, I0, I, N0, N, D0, D, V0, V)
    ; throw(error(domain_error(write_option, O), write_term/3)) ).
'$bool'(B, O) :- ( var(B) -> throw(error(instantiation_error, write_term/3)) ; B == true -> true ; B == false -> true ; throw(error(domain_error(write_option, O), write_term/3)) ).
writeln(X) :- write(X), nl.
writeln(S, X) :- write(S, X), nl(S).
with_output_to(Sink, G) :- current_output(Old), '$open_buffer'(S), set_output(S),
    ( catch(G, E, ( set_output(Old), '$close'(S), throw(E) )) -> set_output(Old), '$buffer_codes'(S, Cs), '$close'(S), '$sink'(Sink, Cs) ; set_output(Old), '$close'(S), fail ).
'$sink'(atom(A), Cs) :- atom_codes(A, Cs).
'$sink'(string(A), Cs) :- '$to_string'(Cs, A).
'$sink'(codes(Cs), Cs).
'$sink'(chars(L), Cs) :- '$to_string'(Cs, A), '$text_chars'(A, L).
read_line_to_codes(S, L) :- get_code(S, C), ( C =:= -1 -> L = end_of_file ; '$rest_line'(C, S, L) ).
'$rest_line'(C, S, L) :- ( C =:= 10 -> L = [] ; C =:= -1 -> L = [] ; L = [C|L1], get_code(S, C1), '$rest_line'(C1, S, L1) ).
read_stream_to_codes(S, L) :- get_code(S, C), ( C =:= -1 -> L = [] ; L = [C|L1], read_stream_to_codes(S, L1) ).
read_file_to_terms(F, Ts, _) :- open(F, read, S), '$read_all'(S, Ts), close(S).
'$read_all'(S, Ts) :- read(S, T), ( T == end_of_file -> Ts = [] ; Ts = [T|R], '$read_all'(S, R) ).

% ---- attributed variables ----
put_attr(V, M, A) :- ( var(V) -> true ; throw(error(uninstantiation_error(V), put_attr/3)) ), ( '$get_attrs'(V, As) -> true ; As = [] ), '$put_att'(As, M, A, Bs), '$put_attrs'(V, Bs).
'$put_att'([], M, A, att(M, A, [])).
'$put_att'(att(M0, A0, R), M, A, B) :- ( M0 == M -> B = att(M, A, R) ; B = att(M0, A0, R1), '$put_att'(R, M, A, R1) ).
get_attr(V, M, A) :- attvar(V), '$get_attrs'(V, As), '$get_att'(As, M, A).
'$get_att'(att(M0, A0, R), M, A) :- ( M0 == M -> A = A0 ; '$get_att'(R, M, A) ).
del_attr(V, M) :- ( attvar(V) -> '$get_attrs'(V, As), '$del_att'(As, M, Bs), ( Bs == [] -> '$del_attrs'(V) ; '$put_attrs'(V, Bs) ) ; true ).
'$del_att'([], _, []).
'$del_att'(att(M0, A0, R), M, B) :- ( M0 == M -> B = R ; B = att(M0, A0, R1), '$del_att'(R, M, R1) ).
copy_term(T, C, Gs) :- term_attvars(T, Vs), '$att_goals'(Vs, G0), sort(G0, G1), copy_term_nat(T-G1, C-Gs).
'$att_goals'([], []).
'$att_goals'([V|Vs], Gs) :- '$get_attrs'(V, As), '$att_goals'(As, V, G1), '$att_goals'(Vs, G2), append(G1, G2, Gs).
'$att_goals'([], _, []).
'$att_goals'(att(M, A, R), V, Gs) :- ( attribute_goals(M, V, G1) -> true ; G1 = [put_attr(V, M, A)] ), '$att_goals'(R, V, G2), append(G1, G2, Gs).

freeze(V, G) :- ( nonvar(V) -> call(G) ; get_attr(V, frozen, G0) -> put_attr(V, frozen, (G0, G)) ; put_attr(V, frozen, G) ).
frozen(V, G) :- ( attvar(V), get_attr(V, frozen, G0) -> G = freeze(V, G0) ; G = true ).
attr_unify_hook(frozen, G, Y) :- ( attvar(Y) -> ( get_attr(Y, frozen, G2) -> put_attr(Y, frozen, (G2, G)) ; put_attr(Y, frozen, G) ) ; var(Y) -> put_attr(Y, frozen, G) ; call(G) ).
attribute_goals(frozen, V, [freeze(V, G)]) :- get_attr(V, frozen, G).

dif(X, Y) :- ( '$unifiable'(X, Y, Vs) -> Vs \== [], D = '$dif'(X, Y, _), '$dif_suspend'(Vs, D) ; true ).
'$dif_suspend'([], _).
'$dif_suspend'([V|Vs], D) :- ( get_attr(V, dif, L) -> put_attr(V, dif, [D|L]) ; put_attr(V, dif, [D]) ), '$dif_suspend'(Vs, D).
attr_unify_hook(dif, L, Y) :- ( attvar(Y) -> ( get_attr(Y, dif, L2) -> append(L, L2, L3) ; L3 = L ), put_attr(Y, dif, L3) ; true ), '$dif_again'(L).
'$dif_again'([]).
'$dif_again'(['$dif'(X, Y, Done)|Ds]) :- ( Done == true -> true ; Done = true, dif(X, Y) ), '$dif_again'(Ds).
attribute_goals(dif, V, Gs) :- get_attr(V, dif, L), '$dif_goals'(L, Gs).
'$dif_goals'([], []).
'$dif_goals'(['$dif'(X, Y, Done)|Ds], Gs) :- ( Done == true -> Gs = R ; Gs = [dif(X, Y)|R] ), '$dif_goals'(Ds, R).

when(C, G) :- ( var(C) -> throw(error(instantiation_error, when/2)) ; true ), '$when'(C, G, _).
'$when'(C, G, Done) :- ( Done == true -> true ; '$when_vars'(C, Vs) -> '$when_suspend'(Vs, '$w'(C, G, Done)) ; Done = true, call(G) ).
'$when_vars'(nonvar(X), [X]) :- var(X).
'$when_vars'(ground(T), [V]) :- term_variables(T, [V|_]).
'$when_vars'(?=(X, Y), Vs) :- '$unifiable'(X, Y, Vs), Vs \== [].
'$when_vars'((A, B), Vs) :- ( '$when_vars'(A, Vs) -> true ; '$when_vars'(B, Vs) ).
'$when_vars'((A ; B), Vs) :- '$when_vars'(A, V1), '$when_vars'(B, V2), append(V1, V2, Vs).
'$when_suspend'([], _).
'$when_suspend'([V|Vs], W) :- ( var(V) -> ( get_attr(V, when, L) -> append(L, [W], L1) ; L1 = [W] ), put_attr(V, when, L1) ; true ), '$when_suspend'(Vs, W).
attr_unify_hook(when, L, Y) :- ( attvar(Y) -> ( get_attr(Y, when, L2) -> append(L2, L, L3) ; L3 = L ), put_attr(Y, when, L3) ; var(Y) -> put_attr(Y, when, L) ; true ), '$when_again'(L).
'$when_again'([]).
'$when_again'(['$w'(C, G, Done)|Ws]) :- '$when'(C, G, Done), '$when_again'(Ws).
attribute_goals(when, V, Gs) :- get_attr(V, when, L), '$when_goals'(L, Gs).
'$when_goals'([], []).
'$when_goals'(['$w'(C, G, Done)|Ws], Gs) :- ( Done == true -> Gs = R ; Gs = [when(C, G)|R] ), '$when_goals'(Ws, R).
'?='(A, B) :- ( '$unifiable'(A, B, Vs) -> Vs == [] ; true ).

% ---- tabling ----
'$tbl_call'(G, W) :- '$tbl_split'(G, Key, _),
    '$tbl_variant'(Key, Id, St),
    ( St == complete -> '$tbl_answer'(Id, G)
    ; St == incomplete -> '$tbl_merge'(Id), shift(call_info(G, Id))
    ; '$tbl_run'(Id, G, W), '$tbl_variant'(Key, Id2, St2), ( St2 == complete -> '$tbl_answer'(Id2, G) ; '$tbl_merge'(Id2), shift(call_info(G, Id2)) ) ).
'$tbl_answer'(Id, G) :- '$tbl_enum'(Id, 0, G).
'$tbl_enum'(Id, F, G) :- '$tbl_next'(Id, F, A, N), '$tbl_enum'(Id, N, A, G).
'$tbl_enum'(Id, N, A, G) :- ( '$tbl_next'(Id, N, _, _) -> ( G = A ; '$tbl_enum'(Id, N, G) ) ; G = A ).
'$tbl_run'(Id, G0, W0) :- copy_term_nat(G0-W0, G1-W1), '$tbl_free_modes'(G1, W1, G, W),
    '$tbl_begin'(Id, Comp),
    catch('$tbl_activate'(Id, G, W, Comp), E, ( '$tbl_abolish'(incomplete), throw(E) )), '$tbl_end'.
'$tbl_activate'(Id, G, W, Comp) :- '$tbl_delim'(Id, G, W), '$tbl_comp'(Id, C), ( C == Comp -> '$tbl_drain'(Comp), '$tbl_comp'(Id, C2), ( C2 == Comp -> '$tbl_complete'(Comp) ; true ) ; true ).
'$tbl_drain'(Comp) :- '$tbl_work'(Comp, dep(A, K, TG, TId), A), !, '$tbl_delim'(TId, TG, K), '$tbl_drain'(Comp).
'$tbl_drain'(_).
'$tbl_delim'(Id, G, Goal) :- '$tbl_delim2'(Id, G, Goal), fail.
'$tbl_delim'(_, _, _).
'$tbl_delim2'(Id, G, Goal) :- reset(Goal, Info, Cont),
    ( Cont == 0 -> '$tbl_add'(Id, G) ; Info = call_info(SG, SId), '$tbl_cont'(SId, dep(SG, Cont, G, Id)) ).
'$tbl_split'(G, Key, Modes) :- ( '$table_mode'(G, M) -> Modes = M, G =.. [F|As], M =.. [_|Ms], '$tbl_key'(As, Ms, Ks), Key =.. [F|Ks] ; Modes = none, Key = G ).
'$tbl_key'([], [], []).
'$tbl_key'([A|As], [M|Ms], [K|Ks]) :- ( M == index -> K = A ; true ), '$tbl_key'(As, Ms, Ks).
'$tbl_free_modes'(G, W, G2, W2) :- ( '$table_mode'(G, M) -> M =.. [_|Ms], G =.. [F|As], W =.. [WF|_], '$tbl_key'(As, Ms, Ks), G2 =.. [F|Ks], W2 =.. [WF|Ks] ; G2 = G, W2 = W ).
'$tbl_add'(Id, G) :- ( '$table_mode'(G, M) -> G =.. [_|As], M =.. [_|Ms], '$tbl_key'(As, Ms, Ks), copy_term_nat(Ks, K),
      ( '$tbl_lookup'(Id, K, Old) -> Old =.. [F|Os], '$tbl_join'(Ms, As, Os, Ns), New =.. [F|Ns], '$tbl_put'(Id, K, New) ; '$tbl_put'(Id, K, G) )
    ; '$tbl_put'(Id, G, G) ).
'$tbl_join'([], [], [], []).
'$tbl_join'([M|Ms], [A|As], [O|Os], [N|Ns]) :- '$tbl_join1'(M, A, O, N), '$tbl_join'(Ms, As, Os, Ns).
'$tbl_join1'(index, A, _, A).
'$tbl_join1'(min, A, O, N) :- ( A < O -> N = A ; N = O ).
'$tbl_join1'(max, A, O, N) :- ( A > O -> N = A ; N = O ).
'$tbl_join1'(first, _, O, O).
'$tbl_join1'(last, A, _, A).
'$tbl_join1'(sum, A, O, N) :- N is A + O.
'$tbl_join1'(lattice(P), A, O, N) :- ( call(P, O, A, N) -> true ).
'$tbl_join1'(po(P), A, O, N) :- ( call(P, O, A) -> N = A ; N = O ).
tnot(G) :- ( '$tabled_goal'(G, W) -> true ; throw(error(type_error(tabled_goal, G), tnot/1)) ),
    '$tbl_variant'(G, Id, St),
    ( St == complete -> \+ '$tbl_next'(Id, 0, _, _)
    ; St == incomplete -> throw(error(tabling_error(not_stratified, G), tnot/1))
    ; '$tbl_run'(Id, G, W), '$tbl_variant'(G, Id2, St2), ( St2 == complete -> \+ '$tbl_next'(Id2, 0, _, _) ; throw(error(tabling_error(not_stratified, G), tnot/1)) ) ).
'$tabled_goal'(G, W) :- '$pred'(G, user, Fs, _), memberchk(tabled, Fs), G =.. [F|As], atom_concat(F, ' tabled', F2), W =.. [F2|As].
abolish_all_tables :- ( '$tbl_abolish'(all) -> true ; throw(error(permission_error(abolish, table, incomplete), abolish_all_tables/0)) ).
table(S) :- var(S), !, throw(error(instantiation_error, table/1)).
table((A, B)) :- !, table(A), table(B).
table([]) :- !.
table([A|As]) :- !, table(A), table(As).
table(N/A) :- !, functor(H, N, A), '$table_decl'(H).
table(N//A) :- !, B is A + 2, functor(H, N, B), '$table_decl'(H).
table(Spec) :- Spec =.. [F|Ms0], '$table_modes'(Ms0, Ms, Moded), functor(Spec, F, A), functor(H, F, A),
    ( Moded == true -> M =.. [F|Ms], ( '$retract'('$table_mode'(H, _), true), fail ; true ), assertz('$table_mode'(H, M)) ; true ), '$table_decl'(H).
'$table_modes'([], [], _).
'$table_modes'([M|Ms], [N|Ns], F) :- ( var(M) -> N = index ; M == index -> N = index ; M = lattice(P0) -> F = true, ( P0 = P/_ -> true ; P = P0 ), N = lattice(P) ; M = po(P0) -> F = true, ( P0 = P/_ -> true ; P = P0 ), N = po(P) ; memberchk(M, [min, max, first, last, sum]) -> F = true, N = M ; M == (-) -> F = true, N = first ; throw(error(domain_error(table_mode, M), table/1)) ), '$table_modes'(Ms, Ns, F).
'$table_decl'(H) :- '$set_pred'(H, tabled, true), '$tabled_goal2'(H, W), '$set_pred'(W, discontiguous, true), '$set_pred'(W, dynamic, false), '$load_clause'((H :- '$tbl_call'(H, W))).
'$tabled_goal2'(G, W) :- G =.. [F|As], atom_concat(F, ' tabled', F2), W =.. [F2|As].
