# The machine

This describes the abstract machine as it is implemented, file by file.

## Terms (`src/hw.h`, `src/term.c`)

A term is a 64-bit word with a three-bit tag: reference, attributed variable,
structure, list cell, atom, 60-bit integer, box, and header. Headers start
structures and boxes and never appear as values. Boxes hold floats, big
integers, rationals and strings as raw words, so the collector copies them
without looking inside.

Every variable lives on the heap. Environments and argument registers only
hold values, so there are no unsafe variables, no references into the
environment stack, and a younger variable is always bound to an older one by
comparing addresses.

Unification, comparison, copying, groundness and variable collection use
explicit stacks. After 200,000 steps each of them starts remembering the pairs
(or cells) it has visited, which makes them terminate on cyclic terms without
charging ordinary terms for it.

Terms leave the heap as *records*: a breadth-first copy with relative pointers
and numbered variables. Reading one back is a single relocating pass. Clauses,
`findall/3` results, exception balls, global variables and table entries are
all records, and two records are variants exactly when their bytes are equal.

## Compiler (`src/compile.c`)

The compiler works on the record of a clause. A first pass numbers goals and
finds chunks; a chunk ends at a call and at the edge of every control
construct. A variable that occurs in more than one chunk gets an environment
slot, the rest get registers. Slots are ordered by last use, so a call can
trim the environment to the slots still needed. Each call site also carries a
bit mask of the slots that are initialised and live, which is what makes the
collector precise after backtracking has left stale values behind.

Head unification compiles to the usual get and unify instructions. Body terms
compile to one `build` instruction with a template of cells that is copied to
the heap and relocated. Arguments are then moved into place with a parallel
move, breaking cycles with a scratch register.

Disjunction, if-then-else, soft cut and negation are compiled in place. A
condition made only of tests (type tests, comparisons, arithmetic) branches
without creating a choice point. A cut in a condition is local to it.
Arithmetic, comparison, type tests and `=/2` are inline.

`disassemble/1` prints the result.

## Choice points, indexing and the database (`src/vm.c`, `src/db.c`)

Clauses are not chained by instructions. A call computes keys for its first
four arguments, looks for the first visible clause whose keys agree, and looks
ahead for a second; only then is a choice point pushed. Predicates with more
than eight clauses get hash indexes, built per argument the first time that
argument is bound in a call, and the shortest candidate list wins. Asserting
keeps the indexes up to date at both ends.

Each clause has birth and death generations, so a call sees the database as it
was when it started. Erased clauses are unlinked at a safe point when no
choice point iterates over their predicate, and freed when no continuation
returns into them.

## Attributed variables

Binding an attributed variable queues its goals. They run before the next
call, before returning from a fact, and before a cut or a test: the `wake`
instruction saves the live registers in a frame of their own, so nothing is
committed before the constraints have been consulted.

## Garbage collection (`src/gc.c`)

Marking uses a bit per cell and an explicit stack, starting from registers,
environments (through the liveness masks) and choice points, youngest first.
A trailed cell that nothing younger reached is reset early and its entry is
dropped. The new address of a cell is its rank among marked cells, computed
from a count per 64 cells and a population count. The heap then slides down in
order, so heap marks in choice points and the age order of variables survive.

The four areas are reserved once as address space and committed by the
operating system on first touch, so growth never moves anything.
`HORNWRIGHT_HEAP_MB` sets the heap limit (1024 by default); hitting a limit
raises a catchable `resource_error`.

## Tabling (`lib/boot.pl`, `src/control.c`)

A variant call to a tabled predicate that is already being evaluated captures
its continuation up to the nearest `reset/3`: one record per environment
frame. Answers and continuations are paired until nothing is left. A component
is completed by its leader; a call into an older unfinished table merges the
components. Moded arguments join each new answer with the stored one.
`tnot/1` requires its table to complete and raises an error when the program
is not stratified.
