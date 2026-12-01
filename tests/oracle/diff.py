"""Differential run: diff.py BINARY SEED CASES [--stress] -- compare C with ref.py."""
import os, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
def main():
    binary, seed, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    stress = "--stress" in sys.argv
    f = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False)
    f.write(subprocess.run([sys.executable, os.path.join(here, "gen.py"), str(seed), str(n)], capture_output=True, text=True, check=True).stdout)
    f.close()
    ref = subprocess.run([sys.executable, os.path.join(here, "ref.py"), f.name, f.name + ".kept"], capture_output=True, text=True, timeout=500)
    if ref.returncode:
        print(ref.stderr[-2000:])
        return 1
    goal = "nb_setval(case_file,'%s')%s" % (f.name + ".kept", ",set_prolog_flag(gc_stress,true)" if stress else "")
    c = subprocess.run([binary, "-q", "-g", goal, os.path.join(here, "harness.pl")], capture_output=True, text=True, timeout=500)
    a, b = ref.stdout.splitlines(), c.stdout.splitlines()
    bad = [(x, y) for x, y in zip(a, b) if x != y]
    if c.returncode or len(a) != len(b):
        print("exit", c.returncode, "lines", len(a), len(b), c.stderr[-1500:])
    for x, y in bad[:int(os.environ.get("SHOW", "5"))]:
        print("ref:", x[:600]); print("c:  ", y[:600])
    print("seed %d: %d goals, %d differences%s" % (seed, len(a), len(bad), " (gc at every call)" if stress else ""))
    if not bad and len(a) == len(b): os.unlink(f.name); os.unlink(f.name + ".kept")
    else: print("cases kept in", f.name + ".kept")
    return 1 if bad or len(a) != len(b) or c.returncode else 0
sys.exit(main())
