% A small sentence parser in the manner of the classic chat programs.
sentence(s(NP, VP)) --> noun_phrase(N, NP), verb_phrase(N, VP).
noun_phrase(N, np(D, A, Nn)) --> determiner(N, D), adjectives(A), noun(N, Nn).
noun_phrase(sing, np(P)) --> proper(P).
verb_phrase(N, vp(V, NP)) --> transitive(N, V), noun_phrase(_, NP).
verb_phrase(N, vp(V)) --> intransitive(N, V).
adjectives([A|As]) --> adjective(A), adjectives(As).
adjectives([]) --> [].
determiner(_, the) --> [the].
determiner(sing, a) --> [a].
determiner(plur, some) --> [some].
adjective(old) --> [old].
adjective(patient) --> [patient].
noun(sing, carver) --> [carver].
noun(plur, carver) --> [carvers].
noun(sing, block) --> [block].
noun(plur, block) --> [blocks].
proper(maud) --> [maud].
transitive(sing, cut) --> [cuts].
transitive(plur, cut) --> [cut].
intransitive(sing, rest) --> [rests].
intransitive(plur, rest) --> [rest].
parse(Words, Tree) :- phrase(sentence(Tree), Words).
