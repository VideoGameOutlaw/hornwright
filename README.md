# Hornwright

Hornwright is an ISO Prolog system with constraint solvers and tabling, written in C11 with no dependencies, and a page that draws Prolog search as a growing family tree.

[Open the live demo](https://videogameoutlaw.github.io/hornwright/)

![The search tree of a small program with a cut, drawn as a pedigree chart](docs/page.jpg)

> Built by Claude Opus 5.5, published as an experiment.

## What is here

- **Prolog.** The ISO reader, writer, control constructs, builtins and error terms, with unbounded integers, rationals and shortest round-trip floats. Strings, DCGs, lambda expressions, global variables, delimited continuations (`reset/3`, `shift/1`) and attributed variables (`freeze/2`, `dif/2`, `when/2`) are added.
- **An abstract machine in the WAM family.** Register allocation, hash indexes on any of the first four arguments built on demand, last-call optimisation, environment trimming, inline arithmetic and a precise sliding garbage collector.
- **Tabling.** SLG-style evaluation with mutual recursion, completion by components, stratified negation (`tnot/1`) and answer subsumption (`min`, `max`, `sum`, user lattices).
- **Constraints.** CLP(FD) with linear, nonlinear, element, table, circuit and cumulative propagators, Régin's `all_distinct/1`, reification and optimisation; CLP(B) on binary decision diagrams; CLP(Q) by an exact simplex.
- **Tools.** Top level with residual goals, four-port tracer, call profiler, disassembler, determinism checks, and a proof exporter that writes JSON.
- **A page.** An independent TypeScript interpreter that grows the search tree step by step, shows unifications, untried branches and what a cut removes; a domain view for queens and sudoku; and drawings of proofs exported by the C system.

## Build and run

```
make
build/hornwright                                  # top level
build/hornwright file.pl -g goal                  # load, run a goal, exit
build/hornwright -g "X is 2 ** 0.5, print(X), nl"
```

Any C11 compiler with GNU make will do; the Makefile adds an ad hoc code signature on macOS. `HORNWRIGHT_HEAP_MB` sets the heap limit (default 1024).

```
?- use_module(library(clpfd)).
?- X in 1..20, X mod 7 #= 3, X #> 5, label([X]).
X = 10
```

The page:

```
cd web && npm ci && npm run check && npm test && npm run build    # output in web/dist
```

## How it works

A clause is copied out of the heap into a record and compiled from there. Variables that live across a call get environment slots, ordered so that each call can drop the ones no longer needed; every call site also carries a mask of the slots that are live. All variables are heap cells, which removes the unsafe-variable machinery of the classic WAM. Body terms are built by copying a template of cells.

A call computes keys for its first four arguments, finds the first visible clause that can match and looks ahead for another. A choice point is made only if there is one. Larger predicates get hash indexes per argument the first time they help. Clauses carry birth and death generations, which gives the logical update view.

The collector marks with a bit per cell and an explicit stack, starting from registers, live environment slots and choice points from the youngest down. It resets trailed cells nobody reached, then slides the heap: the new address of a cell is its rank among marked cells. Order is preserved, so backtracking and the age order of variables keep working. No term operation recurses on the C stack; all of them finish on cyclic terms by remembering visited pairs after a step budget.

Binding an attributed variable queues goals that run before the next call, return, cut or test. Tabling captures the continuation of a variant call as records of environment frames and pairs it with answers until the component is complete.

[docs/machine.md](docs/machine.md) has the details and [docs/library.md](docs/library.md) lists the libraries.

## Tests

`make test` runs everything below; `make asan` builds with AddressSanitizer and UndefinedBehaviorSanitizer into `build-asan`.

| Check | Oracle | Size |
|---|---|---|
| ISO conformity: syntax, errors, streams, database | cases written from the standard | 1,305 cases |
| Random programs: cut, if-then-else, soft cut, exceptions, negation, `bagof`, `assert` | interpreter in Python (`tests/oracle/ref.py`) | 8,600 goals per default seed |
| The same with a collection at every call | same | 542 goals |
| Integers, rationals, float printing | Python | 8,956 checks |
| Tabling | naive bottom-up Datalog, shortest paths | 1,140 relations |
| CLP(FD) | brute force | 861 problems |
| CLP(B) | truth tables | 2,500 checks |
| CLP(Q) | vertex enumeration over fractions | 1,528 checks |
| Writer and reader | 6,000 random terms read back; 6,000 fuzzed texts | |
| Depth | terms and lists a million deep, cyclic terms | 25 checks |
| Regressions | goals that once crashed, hung or were wrong | 20 checks |
| Resource limits, tools, scripted top level | known answers | 45 checks |
| Planted bugs | 24 deliberate faults, each must be caught | `python3 tests/mutants.py` |
| Page | Python oracle and C system on 1,000 random programs, brute force for the domain solver | `npm test` |

## Speed

Measured once on a busy Intel Mac Pro with Apple clang 17 at `-O2`, `bench/bench.pl`:

| Benchmark | Time | Million inferences/s |
|---|---|---|
| nrev30, 60,000 runs | 1678 ms | 18.9 |
| tak 24 16 8, 3 runs | 650 ms | 11.5 |
| all 724 solutions of 10 queens | 70 ms | 9.2 |
| zebra, 600 runs | 1192 ms | 7.7 |
| crypt, 400 runs | 68 ms | 5.0 |
| deriv, 200,000 runs | 1056 ms | 8.3 |
| sentence parser, 60,000 runs | 237 ms | 10.6 |

An inference is a call to a predicate that is not compiled inline. `bench/fd.pl` solves 20 queens in 18 ms and a 17-clue sudoku in 12 ms. No comparison with other systems was made.

## Limitations

- One predicate name space. `Module:Goal` is accepted and the module is ignored; `module/2` and import lists have no effect.
- Programs that are not stratified raise an error in `tnot/1`; there is no well-founded semantics. Tables are not updated when dynamic predicates change; use `abolish_all_tables/0`.
- The reader recurses on the C stack for nested terms, on a 512 MB stack, and raises `resource_error` beyond roughly 200,000 levels. Long lists are not nested.
- `setup_call_cleanup/3` commits to the first solution of its goal.
- Streams cannot be repositioned. Case conversion and character classes beyond ASCII are partial.
- Predicates take at most about 990 arguments; terms have no such limit.
- An atom used as an operand, such as `X = :-`, is accepted without parentheses, which is more lenient than the standard.
- The exact simplex binds a variable when its row is fixed, not whenever the constraints imply a single value; `entailed/1` and `sup/2` decide that exactly.
- `all_distinct/1` and the other CLP(FD) propagators are written in Prolog except for Régin's filtering, so large models are slow. Nonlinear constraints use bounds reasoning only.
- A continuation captured by `shift/1` or tabling does not carry active `catch/3` frames.
- `findall/3` and its relatives cannot be interrupted by `shift/1`; a tabled predicate that collects its own incomplete answers raises an error.
- Cyclic terms can be built, compared, copied and collected, but not asserted, called as goals that contain control constructs, or evaluated.
- Atoms are never garbage collected.
- The tracer, profiler and proof exporter work on interpreted source: they follow clauses, not machine instructions.
- The page interpreter covers a core subset (no streams, tabling, constraints or grammar rules) and stops at 600 plates.

## License

MIT
