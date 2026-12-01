:- module(dcg_basics, []).
white --> [C], { C =:= 32 ; C =:= 9 }.
whites --> white, !, whites.
whites --> [].
blank --> [C], { nonvar(C), ( C =:= 32 -> true ; C >= 9, C =< 13 ) }.
blanks --> blank, !, blanks.
blanks --> [].
nonblank(C) --> [C], { C > 32 }.
nonblanks([C|Cs]) --> [C], { C > 32 }, !, nonblanks(Cs).
nonblanks([]) --> [].
digit(C) --> [C], { C >= 0'0, C =< 0'9 }.
digits([C|Cs]) --> digit(C), !, digits(Cs).
digits([]) --> [].
integer(I, S0, S) :- nonvar(I), !, number_codes(I, Cs), append(Cs, S, S0).
integer(I) --> "-", !, digits([D|Ds]), { number_codes(N, [D|Ds]), I is -N }.
integer(I) --> digits([D|Ds]), { number_codes(I, [D|Ds]) }.
number(N) --> integer(I), ( ".", digits([D|Ds]) -> { number_codes(I, C0), append(C0, [0'., D|Ds], Cs), number_codes(N, Cs) } ; { N = I } ).
string([]) --> [].
string([C|Cs]) --> [C], string(Cs).
string_without(End, [C|Cs]) --> [C], { '$text_codes'(End, E), \+ memberchk(C, E) }, !, string_without(End, Cs).
string_without(_, []) --> [].
eos([], []).
eol --> "\n", !.
eol --> "\r\n", !.
eol --> eos.
remainder(R, R, []).
