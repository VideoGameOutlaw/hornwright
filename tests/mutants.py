"""Planted bugs: each mutation must be caught by at least one suite.

usage: mutants.py [text]   only mutants whose description contains text."""
import os, resource, shutil, signal, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ISO, DIFF, STRESS = "iso", "diff", "stress"
MUTANTS = [
    ("cut keeps one choice point", "src/vm.c", "case OP_NECK_CUT: cut_to(M.B0); break;", "case OP_NECK_CUT: if (M.B && OFF(M.B) > M.B0 && OFF(M.B->prev) > M.B0) cut_to(M.B0); break;", [DIFF, ISO]),
    ("condition cut removes its own barrier", "src/compile.c", "gen(cond, (int)cn.inner, false)", "gen(cond, (int)lv, false)", [ISO]),
    ("collector forgets the argument registers", "src/gc.c", "for (uint32_t i = 0; i < nargs; i++) root(&M.X[i]);", "for (uint32_t i = 1; i < nargs; i++) root(&M.X[i]);", [STRESS]),
    ("collector ignores trailed old values", "src/gc.c", "mark(old); nt[ntn++] = e; nt[ntn++] = old;\n      }", "nt[ntn++] = e; nt[ntn++] = old;\n      }", [STRESS]),
    ("liveness mask misses a slot", "src/compile.c", "if (!V[i].perm || V[i].last <= p) continue;", "if (!V[i].perm || V[i].last <= p + 1) continue;", [STRESS, DIFF]),
    ("binding never trailed below the heap mark", "src/vm.c", "if (p < M.HB) { if (M.tr >= M.trmax) trail_grow(); M.TR0[M.tr++] = MK(p, 0); }", "if (p + 1 < M.HB) { if (M.tr >= M.trmax) trail_grow(); M.TR0[M.tr++] = MK(p, 0); }", [DIFF]),
    ("logical update view broken", "src/vm.c", "return c->birth <= g && g < c->death;", "return g < c->death || c->death == ALIVE_FOREVER;", [ISO]),
    ("index drops clauses with a variable key", "src/db.c", "for (Node *n = x->vars.head; n; n = n->next) if (n->c != c) bucket_add(b, n->c, false);", "", [ISO, "tabling"]),
    ("second argument key ignored when matching", "src/hw.h", "if (k[0] && c->key[0] && k[0] != c->key[0]) return false;", "if (k[0] && c->key[0] && k[0] == c->key[0]) return false;", [ISO]),
    ("long division correction step missing", "src/big.c", "if (t < 0) {", "if (t < -1) {", ["bignum"]),
    ("Karatsuba middle term wrong", "src/big.c", "limbshl(z1, k)), limbshl(z2, 2 * k)", "limbshl(z1, k)), limbshl(z2, 2 * k - (k > 25))", ["bignum"]),
    ("right shift does not floor", "src/big.c", "if (a.neg && lost)", "if (a.neg && lost && s)", ["bignum"]),
    ("float printing stops a digit early", "src/arith.c", "for (int p = 1; p <= 17; p++)", "for (int p = 1; p <= 16; p++)", ["floats"]),
    ("prefix minus before a number loses its space", "src/write.c", "space = ((a == A_minus || a == A_plus) && IS_NUMBER(x));", "space = false;", ["roundtrip", ISO]),
    ("wrong associativity when writing", "src/write.c", "int lp = ty == OP_YFX ? pri : pri - 1, rp", "int lp = pri, rp", ["roundtrip"]),
    ("tabling loses one continuation", "src/control.c", "t->ans[t->n++] = (Ans){k, v, h}; t->cur = 0;", "t->ans[t->n++] = (Ans){k, v, h};", ["tabling"]),
    ("lattice answers not joined", "lib/boot.pl", "'$tbl_join1'(min, A, O, N) :- ( A < O -> N = A ; N = O ).", "'$tbl_join1'(min, A, _, A).", ["tabling"]),
    ("all_distinct prunes matched edges too", "src/regin.c", "if (to[e] != mx[i] && comp", "if (comp", ["clpfd"]),
    ("linear bound off by one", "lib/clpfd.pl", "H1 is L + S div A, ( '$le'(H, H1)", "H1 is L + (S - 1) div A, ( '$le'(H, H1)", ["clpfd"]),
    ("cumulative jumps too far", "lib/clpfd.pl", "Sum + H > LH -> N is P + 1 ;", "Sum + H > LH -> N is P + 2 ;", ["clpfd"]),
    ("BDD restriction swaps branches", "lib/clpb.pl", "( B =:= 0 -> N = L ; N = H ), M = M0", "( B =:= 0 -> N = H ; N = L ), M = M0", ["clpb"]),
    ("strict bounds treated as weak", "lib/clpq.pl", "'$q_bound'(lt, S, V) :- '$q_upper'(S, q(V, -1))", "'$q_bound'(lt, S, V) :- '$q_upper'(S, q(V, 0))", ["clpq"]),
    ("pivot forgets to move the entering variable", "lib/clpq.pl", "put_assoc(Y, V1, q(YA1, YE1), V2)", "put_assoc(Y, V1, q(YA, YE), V2)", ["clpq"]),
    ("wakeups dropped before a cut", "src/vm.c", "          W mask = *P; bool env", "          M.wake = 0; P = after; break; W mask = *P; bool env", [ISO]),
]
def run(cmd, **kw): return subprocess.run(cmd, capture_output=True, text=True, **kw)
def suite(name, binary, t):
    tests = os.path.join(t, "tests")
    if name == ISO: cmd = [binary, os.path.join(tests, "iso", "run.pl"), "-g", "true"]
    elif name == DIFF: cmd = [sys.executable, os.path.join(tests, "oracle", "diff.py"), binary, "1", "400"]
    elif name == STRESS: cmd = [sys.executable, os.path.join(tests, "suites.py"), binary, "gcstress"]
    else: cmd = [sys.executable, os.path.join(tests, "suites.py"), binary, name]
    # A mutant may loop or eat memory: bound both, and stop its whole process group when time is up.
    p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True,
                         preexec_fn=limit_memory, env={**os.environ, "HORNWRIGHT_HEAP_MB": "512"})
    try: return p.wait(timeout=90) != 0
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
        return True
def limit_memory():
    try: resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    except (ValueError, OSError): pass  # macOS does not support this limit
def main():
    missed = 0
    todo = [m for m in MUTANTS if len(sys.argv) < 2 or sys.argv[1] in m[0]]
    # The unmutated program must pass under the same limits, or every "caught" below would mean nothing.
    todo.insert(0, ("no mutation", "src/vm.c", "", "", sorted({x for m in todo for x in m[4]})))
    for name, path, old, new, suites in todo:
        t = tempfile.mkdtemp(prefix="hornwright-mutant-")
        for d in ("src", "lib", "tools", "tests"): shutil.copytree(os.path.join(ROOT, d), os.path.join(t, d))
        shutil.copy(os.path.join(ROOT, "Makefile"), t)
        p = os.path.join(t, path)
        s = open(p).read()
        assert s.count(old) >= 1, "mutation no longer applies: " + name
        open(p, "w").write(s.replace(old, new, 1))
        b = run(["make", "-j4", "-C", t, "CFLAGS=-O1 -Wno-unused -Wno-unused-parameter -Wno-unreachable-code"])
        if b.returncode: print("build failed:", name, b.stderr[-300:]); missed += 1
        else:
            if name == "no mutation":
                bad = [x for x in suites if suite(x, os.path.join(t, "build", "hornwright"), t)]
                print("baseline %s" % ("fails: " + " ".join(bad) if bad else "passes %d suites" % len(suites)), flush=True)
                shutil.rmtree(t)
                if bad: sys.exit(1)
                continue
            by = next((x for x in suites if suite(x, os.path.join(t, "build", "hornwright"), t)), None)
            print("%-8s %-48s %s" % ("caught" if by else "MISSED", name, by or ""), flush=True)
            missed += by is None
        shutil.rmtree(t)
    print("planted bugs: %d of %d caught" % (len(todo) - 1 - missed, len(todo) - 1))
    return 1 if missed else 0
sys.exit(main())
