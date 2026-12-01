# Libraries

Core predicates are always present. Other libraries load on first use or with
`use_module(library(Name))`. Operators of the constraint libraries only exist
after the library is loaded, so programs should say `use_module`.

| Library | Contents |
|---|---|
| core | ISO builtins, lists, pairs, ordered sets, `format/2`, DCGs, strings, `freeze/2`, `dif/2`, `when/2`, tabling, `reset/3` and `shift/1` |
| `clpfd` | `#=` and friends over linear and nonlinear expressions, `all_different/1`, `all_distinct/1` (Régin), `element/3`, `tuples_in/2`, `cumulative/2`, `circuit/1`, reification, `labeling/2` with `min/1` and `max/1` |
| `clpb` | `sat/1`, `taut/2`, `sat_count/2`, `labeling/1`, `bdd_size/2` |
| `clpq` | `{}/1`, `sup/2`, `inf/2`, `maximize/1`, `minimize/1`, `entailed/1`, `bb_inf/3` |
| `assoc`, `ugraphs`, `yall`, `random`, `dcg/basics` | the usual predicates |
| `tools` | `trace/1`, `profile/1`, `time/1`, `listing/1`, `disassemble/1`, `prove/2`, `proof_json/2`, `det/1`, `det_check/2` |

Attribute hooks are clauses of `attr_unify_hook(Module, Value, Other)` and
`attribute_goals(Module, Var, Goals)`; the module name is an ordinary first
argument because there is one predicate name space.

Tabling modes: `:- table path(_, _, min)`. Available modes are `min`, `max`,
`sum`, `first`, `last`, `lattice(PI)` with a three-argument join and `po(PI)`
with a two-argument order.

`prove/2` returns `proof(Goal, How, Children)`; `proof_json(Goal, Atom)`
writes the first proof as JSON objects with `goal`, `by` and `children`.
