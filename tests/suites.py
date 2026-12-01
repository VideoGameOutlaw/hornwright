"""Randomised suites against independent oracles written here in plain Python.

usage: suites.py BINARY [suite ...]   (default: all)"""
import itertools, os, random, subprocess, sys, tempfile
from fractions import Fraction
BIN = sys.argv[1]
def run(program, goal="main", timeout=300, env=None, args=()):
    f = tempfile.NamedTemporaryFile("w", suffix=".pl", delete=False)
    f.write(program)
    f.close()
    p = subprocess.run([BIN, "-q", *args, f.name, "-g", goal], capture_output=True, timeout=timeout, env={**os.environ, **(env or {})})
    os.unlink(f.name)
    return p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace"), p.returncode
def compare(name, program, expected, **kw):
    out, err, rc = run(program, **kw)
    got = out.splitlines()
    bad = [(i, a, b) for i, (a, b) in enumerate(zip(expected, got)) if a != b]
    ok = rc == 0 and len(got) == len(expected) and not bad
    print("%-12s %6d checks  %s" % (name, len(expected), "ok" if ok else "FAILED"))
    if not ok:
        print("  rc", rc, "lines", len(got), "of", len(expected), err[-400:])
        src = [l for l in program.splitlines() if l.startswith("g(")]
        for i, a, b in bad[:5]: print("  line", i, src[i][:400] if i < len(src) else "", "expected", a[:200], "got", b[:200])
    return ok
def facts(goals, body="g(I, T, G), ( catch(G, E, true) -> ( nonvar(E) -> ( E = error(F, _) -> R = F ; R = E ) ; R = T ) ; R = no ), print(R), nl, fail"):
    return ":- discontiguous(g/3).\n" + "".join("g(%d, %s, (%s)).\n" % (i, t, g) for i, (t, g) in enumerate(goals)) + "main :- %s.\nmain.\n" % body

def bignum():
    r = random.Random(7)
    goals, exp = [], []
    def num():
        k = r.random()
        n = r.getrandbits(r.choice([8, 30, 59, 60, 61, 62, 63, 64, 65, 120, 400, 3000])) if k < 0.8 else (1 << r.choice([59, 60, 61, 63, 64, 128])) + r.randint(-2, 2)
        return n if r.random() < 0.5 else -n
    def trunc(a, b):
        q = abs(a) // abs(b)
        return q if (a < 0) == (b < 0) else -q
    for _ in range(4000):
        a, b = num(), num()
        op, f = r.choice([("+", lambda: a + b), ("-", lambda: a - b), ("*", lambda: a * b), ("//", lambda: trunc(a, b)), ("mod", lambda: a % b), ("rem", lambda: a - b * trunc(a, b)), ("div", lambda: a // b),
                          ("/\\", lambda: a & b), ("\\/", lambda: a | b), ("xor", lambda: a ^ b), (">>", lambda: a >> s), ("<<", lambda: a << s), ("gcd", lambda: __import__("math").gcd(a, b))])
        s = r.randint(0, 200)
        e = "X is gcd(%d,%d)" % (a, b) if op == "gcd" else "X is %d %s %d" % (a, op, s if op in (">>", "<<") else b)
        goals.append(("X", e))
        try: exp.append(str(f()))
        except ZeroDivisionError: exp.append("evaluation_error(zero_divisor)")
    for _ in range(400):
        a, b = num(), num()
        goals.append(("X", "compare(X, %d, %d)" % (a, b))); exp.append("<=>"[(a > b) - (a < b) + 1])
        goals.append(("X", "X is %d ^ %d" % (a % 1000, b % 200))); exp.append(str((a % 1000) ** (b % 200)))
        fa = float(r.choice([a >> 2, a]) if abs(a) < 1 << 1000 else a >> 2900)
        goals.append(("X", "X is float(%d)" % a if abs(a) < 1 << 1000 else "X is 0.0"))
        exp.append(pl_float(float(a)) if abs(a) < 1 << 1000 else "0.0")
        if b:
            q = Fraction(a, b) * 3 - Fraction(b, 7)
            goals.append(("X", "X is (%d rdiv %d) * 3 - (%d rdiv 7)" % (a, b, b))); exp.append(str(q.numerator) if q.denominator == 1 else "%dr%d" % (q.numerator, q.denominator))
            if abs(a) < 1 << 900 and abs(b) < 1 << 900: goals.append(("X", "X is float(%d rdiv %d)" % (a, b))); exp.append(pl_float(a / b))
    return compare("bignum", facts(goals), exp)
def pl_float(x):
    s = repr(x)
    if "e" in s:
        m, e = s.split("e")
    else:
        m, e = s, None
    d = x
    from decimal import Decimal
    sign, digits, ex = Decimal(s).as_tuple()
    digits = "".join(map(str, digits)).rstrip("0") or "0"
    full = len(Decimal(s).as_tuple().digits) + ex - 1 if x else 0
    neg = "-" if str(s).startswith("-") else ""
    if -4 <= full < 15:
        t = format(Decimal(s), "f")
        if "." not in t: t += ".0"
        t = t.rstrip("0")
        return t + "0" if t.endswith(".") else t
    return "%s%s.%se%s%02d" % (neg, digits[0], digits[1:] or "0", "-" if full < 0 else "+", abs(full))
def floats():
    import struct
    r = random.Random(11)
    goals, exp = [], []
    while len(goals) < 3000:
        x = struct.unpack("<d", struct.pack("<Q", r.getrandbits(64)))[0] if r.random() < 0.6 else r.choice([r.uniform(-1e6, 1e6), r.randint(-10 ** 9, 10 ** 9) / 1000, r.random() * 10 ** r.randint(-8, 20)])
        if x != x or x in (float("inf"), float("-inf")) : continue
        goals.append(("X", "atom_number('%s', X)" % ("%.17e" % x))); exp.append(pl_float(x))
    return compare("floats", facts(goals), exp)

def tabling():
    r = random.Random(3)
    prog, exp, mains = [":- discontiguous(m/1)."], [], []
    for k in range(60):
        n = r.randint(3, 9)
        edges = sorted({(r.randrange(n), r.randrange(n)) for _ in range(r.randint(2, 2 * n))})
        # naive bottom-up evaluation of the same rules
        t, u, ev, od = set(), set(), {0}, set()
        while True:
            nt = t | {(a, b) for a, b in edges} | {(a, c) for a, b in t for b2, c in t if b == b2}
            nu = u | {(a, b) for a, b in t if a < b} | {(a, c) for a, b in u for b2, c in edges if b == b2}
            nev = ev | {b for a, b in edges if a in od}
            nod = od | {b for a, b in edges if a in ev}
            if (nt, nu, nev, nod) == (t, u, ev, od): break
            t, u, ev, od = nt, nu, nev, nod
        dist = {}
        w = {(a, b): (a * 7 + b * 3) % 5 + 1 for a, b in edges}
        for (a, b), c in w.items(): dist[a, b] = min(c, dist.get((a, b), 99))
        ch = True
        while ch:
            ch = False
            for (a, b), c in list(dist.items()):
                for (x, y), d in w.items():
                    if x == b and c + d < dist.get((a, y), 10 ** 9): dist[a, y] = c + d; ch = True
        un = sorted(a for a in range(n) if not any(x == a for x, _ in t))
        p = []
        for a, b in edges: p.append("e%d(%d,%d). w%d(%d,%d,%d)." % (k, a, b, k, a, b, w[a, b]))
        forms = ["t{k}(X,Y) :- t{k}(X,Z), t{k}(Z,Y).\nt{k}(X,Y) :- e{k}(X,Y).", "t{k}(X,Y) :- e{k}(X,Y).\nt{k}(X,Y) :- e{k}(X,Z), t{k}(Z,Y).", "t{k}(X,Y) :- t{k}(X,Z), e{k}(Z,Y).\nt{k}(X,Y) :- e{k}(X,Y)."]
        p.append((":- discontiguous(e{k}/2), discontiguous(w{k}/3).\n:- table t{k}/2, u{k}/2, ev{k}/1, od{k}/1, d{k}(_,_,min), un{k}/1.\n" + r.choice(forms) +
                  "\nu{k}(X,Z) :- u{k}(X,Y), e{k}(Y,Z).\nu{k}(X,Y) :- t{k}(X,Y), X < Y.\nev{k}(0).\nev{k}(Y) :- od{k}(X), e{k}(X,Y).\nod{k}(Y) :- ev{k}(X), e{k}(X,Y).\n"
                  "d{k}(X,Y,C) :- d{k}(X,Z,A), w{k}(Z,Y,B), C is A + B.\nd{k}(X,Y,C) :- w{k}(X,Y,C).\n:- table reach{k}/1.\nreach{k}(X) :- t{k}(X,_).\nun{k}(X) :- between(0,{m},X), tnot(reach{k}(X)).").format(k=k, m=n - 1))
        prog.append("\n".join(p[-1:] + p[:-1]))
        for g, e in [("t%d(A,B),R=A-B" % k, ["%d-%d" % x for x in sorted(t)]), ("u%d(A,B),R=A-B" % k, ["%d-%d" % x for x in sorted(u)]), ("ev%d(R)" % k, map(str, sorted(ev))), ("od%d(R)" % k, map(str, sorted(od))),
                     ("d%d(A,B,C),R=f(A,B,C)" % k, ["f(%d,%d,%d)" % (a, b, c) for (a, b), c in sorted(dist.items())]), ("un%d(R)" % k, map(str, un)), ("t%d(%d,R)" % (k, edges[0][0]), [str(b) for a, b in sorted(t) if a == edges[0][0]])]:
            mains.append("findall(R,(%s),L), msort(L,S), print(S), nl" % g.replace("A", "A").replace("L", "L")); exp.append("[" + ",".join(e) + "]")
    # random mutually recursive Datalog, every predicate tabled
    for k in range(120):
        n, preds = r.randint(3, 6), ["a%d" % k, "b%d" % k, "c%d" % k]
        edb = {"x%d" % k: {(r.randrange(n), r.randrange(n)) for _ in range(r.randint(2, 8))}}
        rules = []
        for h in preds:
            for _ in range(r.randint(1, 3)):
                body = [(r.choice(preds + list(edb)), (r.choice("XYZW"), r.choice("XYZW"))) for _ in range(r.randint(1, 3))]
                vs = sorted({v for _, a in body for v in a})
                rules.append((h, (r.choice(vs), r.choice(vs)), body))
        rules.append((preds[0], ("X", "Y"), [("x%d" % k, ("X", "Y"))]))
        db = {**edb, **{q: set() for q in preds}}
        while True:
            new = {q: set(db[q]) for q in preds}
            for h, ha, body in rules:
                envs = [{}]
                for q, args in body:
                    nxt = []
                    for e in envs:
                        for tup in db[q]:
                            e2 = dict(e)
                            if all(e2.setdefault(v, x) == x for v, x in zip(args, tup)): nxt.append(e2)
                    envs = nxt
                new[h] |= {(e[ha[0]], e[ha[1]]) for e in envs}
            if all(new[q] == db[q] for q in preds): break
            db.update(new)
        prog.append(":- table %s.\n" % ", ".join(q + "/2" for q in preds) + "".join("x%d(%d,%d).\n" % (k, a, b) for a, b in sorted(edb["x%d" % k])) +
                    "".join("%s(%s,%s) :- %s.\n" % (h, ha[0], ha[1], ", ".join("%s(%s,%s)" % (q, a, b) for q, (a, b) in body)) for q0 in preds for h, ha, body in rules if h == q0))
        for q in preds:
            mains.append("findall(A-B,%s(A,B),L), msort(L,S), print(S), nl" % q); exp.append("[" + ",".join("%d-%d" % t for t in sorted(db[q])) + "]")
            c = r.randrange(n)
            mains.append("findall(A,%s(A,%d),L), msort(L,S), print(S), nl" % (q, c)); exp.append("[" + ",".join(str(a) for a, b in sorted(db[q]) if b == c) + "]")
    prog.append("main :- m(G), call(G), fail.\nmain.\n" + "".join("m((%s)).\n" % m for m in mains))
    return compare("tabling", "\n".join(prog), exp)

def clpfd():
    r = random.Random(5)
    goals, exp = [], []
    for _ in range(700):
        n = r.randint(2, 4)
        vs = ["V%d" % i for i in range(n)]
        lo, hi = r.choice([(0, 3), (-2, 2), (1, 4)])
        cons, tests = [], []
        def lin():
            cs = [r.choice([-2, -1, 0, 1, 1, 2, 3]) for _ in vs]
            k = r.randint(-3, 6)
            return " + ".join("%d*%s" % (c, v) for c, v in zip(cs, vs)), (lambda a, cs=cs: sum(c * x for c, x in zip(cs, a))), k
        ops = {"#=": lambda a, b: a == b, "#\\=": lambda a, b: a != b, "#<": lambda a, b: a < b, "#>": lambda a, b: a > b, "#=<": lambda a, b: a <= b, "#>=": lambda a, b: a >= b}
        def rel():
            e, f, k = lin(); o = r.choice(list(ops))
            return "%s %s %d" % (e, o, k), (lambda a, f=f, o=o, k=k: ops[o](f(a), k))
        for _ in range(r.randint(1, 3)):
            k = r.random()
            i, j, l = [r.randrange(n) for _ in range(3)]
            if k < 0.25: c, t = rel()
            elif k < 0.35: c, t = "all_different([%s])" % ",".join(vs), lambda a: len(set(a)) == len(a)
            elif k < 0.45: c, t = "all_distinct([%s])" % ",".join(vs), lambda a: len(set(a)) == len(a)
            elif k < 0.52: c, t = "V%d*V%d #= V%d" % (i, j, l), lambda a, i=i, j=j, l=l: a[i] * a[j] == a[l]
            elif k < 0.58: c, t = "abs(V%d) #= V%d" % (i, j), lambda a, i=i, j=j: abs(a[i]) == a[j]
            elif k < 0.63: c, t = "max(V%d,V%d) #= V%d" % (i, j, l), lambda a, i=i, j=j, l=l: max(a[i], a[j]) == a[l]
            elif k < 0.68: c, t = "V%d mod 3 #= V%d" % (i, j), lambda a, i=i, j=j: a[i] % 3 == a[j]
            elif k < 0.73: c, t = "V%d // 2 #= V%d" % (i, j), lambda a, i=i, j=j: (abs(a[i]) // 2) * (1 if a[i] >= 0 else -1) == a[j]
            elif k < 0.79:
                ls = [r.randint(-2, 4) for _ in range(4)]
                c, t = "element(V%d,%s,V%d)" % (i, ls, j), lambda a, i=i, j=j, ls=ls: 1 <= a[i] <= 4 and ls[a[i] - 1] == a[j]
            elif k < 0.85:
                ts = sorted({tuple(r.randint(lo, hi) for _ in range(2)) for _ in range(5)})
                c, t = "tuples_in([[V%d,V%d]],%s)" % (i, j, [list(x) for x in ts]), lambda a, i=i, j=j, ts=ts: (a[i], a[j]) in ts
            elif k < 0.95:
                (c1, t1), (c2, t2) = rel(), rel()
                o = r.choice(["#<==>", "#==>", "#\\/", "#/\\", "#\\"])
                f = {"#<==>": lambda x, y: x == y, "#==>": lambda x, y: not x or y, "#\\/": lambda x, y: x or y, "#/\\": lambda x, y: x and y, "#\\": lambda x, y: x != y}[o]
                c, t = "(%s) %s (%s)" % (c1, o, c2), lambda a, t1=t1, t2=t2, f=f: bool(f(t1(a), t2(a)))
            else:
                ds = [r.randint(1, 3) for _ in vs]; hs = [r.randint(1, 2) for _ in vs]; lim = r.randint(2, 3)
                c = "cumulative([%s],[limit(%d)])" % (",".join("task(%s,%d,_,%d,%d)" % (v, d, h, q) for q, (v, d, h) in enumerate(zip(vs, ds, hs))), lim)
                t = lambda a, ds=ds, hs=hs, lim=lim: all(sum(h for x, d, h in zip(a, ds, hs) if x <= p < x + d) <= lim for p in range(-3, 9))
            cons.append(c); tests.append(t)
        sols = [a for a in itertools.product(range(lo, hi + 1), repeat=n) if all(t(a) for t in tests)]
        opt = r.choice(["", "ff", "ffc", "min", "max", "down", "enum", "bisect"])
        goals.append(("S", "findall([%s],([%s] ins %d..%d,%s,labeling([%s],[%s])),L),msort(L,S)" % (",".join(vs), ",".join(vs), lo, hi, ",".join(cons), opt, ",".join(vs))))
        exp.append("[" + ",".join("[" + ",".join(map(str, a)) + "]" for a in sols) + "]")
        if sols and r.random() < 0.3:
            e, f, _ = lin(); best = max(f(a) for a in sols)
            goals.append(("M", "[%s] ins %d..%d,%s,M #= %s,once(labeling([max(M)],[%s]))" % (",".join(vs), lo, hi, ",".join(cons), e, ",".join(vs)))); exp.append(str(best))
    return compare("clpfd", ":- use_module(library(clpfd)).\n" + facts(goals), exp)

def clpb():
    r = random.Random(9)
    goals, exp = [], []
    for _ in range(500):
        n = r.randint(2, 5)
        vs = ["V%d" % i for i in range(n)]
        def ex(d):
            if d == 0 or r.random() < 0.15:
                i = r.randrange(n)
                return vs[i], lambda a, i=i: a[i]
            k = r.random()
            if k < 0.2:
                e, f = ex(d - 1); return "~(%s)" % e, lambda a: 1 - f(a)
            (e, f), (g, h) = ex(d - 1), ex(d - 1)
            o, fn = r.choice([("*", lambda x, y: x & y), ("+", lambda x, y: x | y), ("#", lambda x, y: x ^ y), ("=:=", lambda x, y: int(x == y)), ("=<", lambda x, y: int(x <= y))])
            return "((%s)%s(%s))" % (e, o, g), lambda a: fn(f(a), h(a))
        (e, f), (g, h) = ex(3), ex(2)
        allv = list(itertools.product((0, 1), repeat=n))
        sols = [a for a in allv if f(a) and h(a)]
        goals.append(("S", "findall([%s],(sat(%s),sat(%s),labeling([%s])),L),msort(L,S)" % (",".join(vs), e, g, ",".join(vs)))); exp.append("[" + ",".join("[" + ",".join(map(str, a)) + "]" for a in sols) + "]")
        goals.append(("C", "sat_count(+[1,%s]*(%s),C)" % (",".join(vs), e))); exp.append(str(sum(f(a) for a in allv)))
        t = "1" if all(f(a) for a in allv) else "0" if not any(f(a) for a in allv) else "no"
        goals.append(("T", "taut(%s,T)" % e)); exp.append(t)
        i, j = r.sample(range(n), 2)
        s2 = [a for a in allv if f(a) and a[i] == a[j]]
        goals.append(("S", "findall([%s],(sat(%s),V%d=V%d,labeling([%s])),L),msort(L,S)" % (",".join(vs), e, i, j, ",".join(vs)))); exp.append("[" + ",".join("[" + ",".join(map(str, a)) + "]" for a in s2) + "]")
        a = r.choice(allv)
        goals.append(("R", "(sat(%s),[%s]=[%s]->R=1;R=0)" % (e, ",".join(vs), ",".join(map(str, a))))); exp.append(str(f(a)))
    return compare("clpb", ":- use_module(library(clpb)).\n" + facts(goals), exp)

def simplex_oracle(ineqs, obj, n):
    """Vertex enumeration over Fractions: max obj.x subject to a.x <= b, box bounded."""
    best = None
    def solve(rows):
        m = [list(map(Fraction, a)) + [Fraction(b)] for a, b in rows]
        for c in range(n):
            p = next((i for i in range(c, n) if m[i][c]), None)
            if p is None: return None
            m[c], m[p] = m[p], m[c]
            m[c] = [x / m[c][c] for x in m[c]]
            for i in range(n):
                if i != c and m[i][c]: m[i] = [x - m[i][c] * y for x, y in zip(m[i], m[c])]
        return [row[-1] for row in m]
    for rows in itertools.combinations(ineqs, n):
        x = solve(rows)
        if x is not None and all(sum(a * y for a, y in zip(c, x)) <= b for c, b in ineqs):
            v = sum(a * y for a, y in zip(obj, x))
            best = v if best is None or v > best else best
    return best
def clpq():
    r = random.Random(13)
    goals, exp = [], []
    fr = lambda q: str(q.numerator) if q.denominator == 1 else "%dr%d" % (q.numerator, q.denominator)
    for _ in range(400):
        n = r.randint(2, 3)
        vs = ["V%d" % i for i in range(n)]
        ineqs = []
        for i in range(n):
            ineqs.append((tuple(int(i == j) for j in range(n)), 10)); ineqs.append((tuple(-int(i == j) for j in range(n)), 10))
        cons = ["V%d=<10" % i for i in range(n)] + ["V%d>= -10" % i for i in range(n)]
        for _ in range(r.randint(1, 4)):
            a = tuple(r.randint(-4, 4) for _ in range(n)); b = r.randint(-12, 15)
            s = " + ".join("%d*%s" % (x, v) for x, v in zip(a, vs))
            k = r.random()
            if k < 0.6: ineqs.append((a, b)); cons.append("%s =< %d" % (s, b))
            elif k < 0.85: ineqs.append((tuple(-x for x in a), -b)); cons.append("%s >= %d" % (s, b))
            else: ineqs += [(a, b), (tuple(-x for x in a), -b)]; cons.append("%s = %d" % (s, b))
        obj = tuple(r.randint(-5, 5) for _ in range(n))
        os_ = " + ".join("%d*%s" % (x, v) for x, v in zip(obj, vs))
        hi, lo = simplex_oracle(ineqs, obj, n), simplex_oracle(ineqs, tuple(-x for x in obj), n)
        r.shuffle(cons)
        goals.append(("S-I", "{%s},sup(%s,S),inf(%s,I)" % (",".join(cons), os_, os_)))
        exp.append("no" if hi is None else "%s-%s%s" % (fr(hi), " " if -lo < 0 else "", fr(-lo)))
        if hi is not None and hi > -lo:
            mid = (hi - lo) / 2
            goals.append(("R", "{%s},{%s = %s},(\\+{%s > %s}->R=y;R=n)" % (",".join(cons), os_, "%d/%d" % (mid.numerator, mid.denominator), os_, "%d/%d" % (mid.numerator, mid.denominator)))); exp.append("y")
            goals.append(("R", "({%s},{%s > %d/%d}->R=y;R=n)" % (",".join(cons), os_, hi.numerator, hi.denominator))); exp.append("n")
            goals.append(("R", "({%s},{%s >= %d/%d},{%s =\\= %d/%d}->R=y;R=n)" % (",".join(cons), os_, hi.numerator, hi.denominator, os_, hi.numerator, hi.denominator))); exp.append("n")
        # integer optimum by brute force
        if r.random() < 0.25:
            pts = [x for x in itertools.product(range(-10, 11), repeat=n) if all(sum(a * y for a, y in zip(c, x)) <= b for c, b in ineqs)]
            goals.append(("B", "{%s},bb_inf([%s],%s,B)" % (",".join(cons), ",".join(vs), os_))); exp.append(str(min(sum(a * y for a, y in zip(obj, x)) for x in pts)) if pts else "no")
    return compare("clpq", ":- use_module(library(clpq)).\n" + facts(goals), exp)

def roundtrip():
    """Random terms with random operators: write, read back, compare; then fuzz the reader."""
    r = random.Random(21)
    atoms = ["a", "foo", "'A b'", "[]", "{}", "'\\n'", "+", "-", "*", "\\+", ":-", "(',')", "('|')", "mod", "is", "'don''t'", "é", "!", ";", "dynamic", "xx", "yy", "'/*'", "'.'", "@", "=.."]
    ops = [("-", 1), ("+", 1), ("\\", 1), ("\\+", 1), (":-", 1), ("dynamic", 1), ("pre", 1), ("pof", 1), ("-", 2), ("+", 2), ("*", 2), ("^", 2), ("**", 2), (":-", 2), ("','", 2), (";", 2), ("->", 2), ("=", 2), ("is", 2), ("mod", 2), ("xx", 2), ("yy", 2), ("'|'", 2), (":", 2), ("{}", 1), ("-->", 2), ("@", 1)]
    def t(d):
        k = r.random()
        if d == 0 or k < 0.18: return r.choice(atoms)
        if k < 0.3: return r.choice(["1", "-1", "0", "2.5", "-0.5", "100000000000000000000", "-7", "1r3", "X", "Y", "_"])
        if k < 0.4: return "'[|]'" if False else "[%s%s]" % (",".join(t(d - 1) for _ in range(r.randint(1, 3))), "|" + t(d - 1) if r.random() < 0.3 else "")
        if k < 0.5: return "f(%s)" % ",".join(t(d - 1) for _ in range(r.randint(1, 3)))
        o, n = r.choice(ops)
        return "'%s'(%s)" % (o.strip("'"), ",".join(t(d - 1) for _ in range(n))) if o != "\\" and o != "\\+" else "'\\%s'(%s)" % (o, ",".join(t(d - 1) for _ in range(n)))
    ts = [t(5) for _ in range(6000)]
    ts = [x.replace("(',')", "','").replace("('|')", "'|'") for x in ts]
    prog = ":- op(150, xfx, xx), op(700, yfx, yy), op(300, fy, pre), op(400, yf, pof).\n" + "".join("c(%d, %s).\n" % (i, "T" if False else "[%s]" % x) for i, x in enumerate(ts))
    prog += "main :- c(I, [T]), ( catch(rt(T), E, (print(I-E), nl)) -> true ; print(bad(I, T)), nl ), fail.\nmain :- write(done), nl.\nrt(T) :- with_output_to(codes(Cs), writeq(T)), append(Cs, \" .\", C2), '$open_text'(C2, S), read(S, T2), '$close'(S), T =@= T2, with_output_to(codes(D), write_canonical(T)), append(D, \" .\", D2), '$open_text'(D2, S2), read(S2, T3), '$close'(S2), T =@= T3.\n"
    ok = compare("roundtrip", prog, ["done"])
    print("%-12s %6d terms written and read back" % ("", len(ts)))
    alphabet = list("abXY_ 0'1.5e\"`()[]{}|,;!\\+-*:/=<>@#&^~?$%\n\t") + ["0x", "0'", "/*", "*/", ":-", "-->", "\\x41\\", "''", ". ", "foo(", "é", "∀"]
    lines = []
    for _ in range(6000):
        s = "".join(r.choice(alphabet) for _ in range(r.randint(1, 25)))
        lines.append("c([%s])." % ",".join(str(ord(c)) for c in s))
    prog = "\n".join(lines) + "\nmain :- c(Cs), catch(rt(Cs), E, true), ( var(E) -> true ; E = error(syntax_error(_), _) -> true ; E = error(representation_error(_), _) -> true ; print(Cs-E), nl ), fail.\nmain :- write(done), nl.\nrt(Cs) :- append(Cs, \" .\", C2), '$open_text'(C2, S), catch(read(S, T), E, ('$close'(S), throw(E))), '$close'(S), with_output_to(codes(D), writeq(T)), append(D, \" .\", D2), '$open_text'(D2, S2), catch(read(S2, T2), E2, (print(unreadable(T, E2)), nl)), '$close'(S2), ( T =@= T2 -> true ; print(changed(Cs, T, T2)), nl ).\n"
    return compare("readfuzz", prog, ["done"]) and ok

def deep():
    """Terms far deeper than any C stack, and cyclic terms."""
    n = 1000000
    prog = """
mk(0, x) :- !.
mk(N, T) :- M is N - 1, mk2(M, f(x), T).
mk2(0, T, T) :- !.
mk2(N, A, T) :- M is N - 1, mk2(M, f(A), T).
len([], 0).
len([_|T], N) :- len(T, M), N is M + 1.
main :- mk(%d, A), mk(%d, B), ( A = B -> writeln(unify) ; true ), ( A == B -> writeln(equal) ; true ), copy_term(A, C), compare(O, A, C), writeln(O),
  ( ground(A) -> writeln(ground) ; true ), term_variables(f(A, X, X), Vs), length(Vs, K), writeln(K), assertz(stored(A)), stored(D), ( A == D -> writeln(stored) ; true ),
  findall(A, true, [E]), ( E == A -> writeln(findall) ; true ), ( acyclic_term(A) -> writeln(acyclic) ; true ), with_output_to(atom(W), write(A)), atom_length(W, WL), writeln(WL),
  ( unify_with_occurs_check(Z, f(A)) -> writeln(occurs) ; true ), garbage_collect, nonvar(Z), Z = f(F), ( F == A -> writeln(gc) ; true ), catch(throw(A), G, true), ( G == A -> writeln(thrown) ; true ),
  numlist(1, %d, L), len(L, LN), writeln(LN), sum_list(L, Sum), writeln(Sum), msort(L, L2), ( L == L2 -> writeln(sorted) ; true ),
  plus(L, Expr), V is Expr, writeln(V),
  P = g(P, Q), Q = h(Q, P), R = g(R, S), S = h(S, R), ( P = R -> writeln(cyclic_unify) ; true ), ( P == R -> writeln(cyclic_equal) ; true ), copy_term(P, P2), ( P2 = P -> writeln(cyclic_copy) ; true ),
  ( ground(P) -> writeln(cyclic_ground) ; true ), ( acyclic_term(P) -> writeln(wrong) ; writeln(cyclic) ), garbage_collect, ( P = g(_, h(_, g(_, _))) -> writeln(cyclic_gc) ; true ), LL = [a|LL], catch(length(LL, _), error(type_error(T, _), _), writeln(T)),
  compare(O2, P, R), writeln(O2), findall(P, true, [P3]), ( P3 = R -> writeln(cyclic_findall) ; true ).
plus([], 0).
plus([X|Xs], E) :- pl(Xs, X, E).
pl([], E, E).
pl([X|Xs], A, E) :- pl(Xs, A + X, E).
""" % (n, n, n)
    exp = ["unify", "equal", "=", "ground", "1", "stored", "findall", "acyclic", str(3 * (n - 1) + 4 - 0), "occurs", "gc", "thrown", str(n), str(n * (n + 1) // 2), "sorted", str(n * (n + 1) // 2),
           "cyclic_unify", "cyclic_equal", "cyclic_copy", "cyclic_ground", "cyclic", "cyclic_gc", "list", "=", "cyclic_findall"]
    exp[8] = str(3 * n + 1)
    return compare("deep", prog, exp, timeout=200)

def resources():
    """Exhaustion raises catchable resource errors and leaves a working system."""
    prog = """
inf(X) :- inf(f(X)), true.
lst(L) :- lst([a|L]).
ch :- repeat2, ch.
repeat2. repeat2 :- repeat2.
main :- catch(inf(a), error(resource_error(_), _), writeln(env)), catch(lst([]), error(resource_error(_), _), writeln(heap)), catch(ch, error(resource_error(_), _), writeln(choice)),
  catch(atom_length(1, _), error(E, _), (print(E), nl)), catch(X is 7 ^ 7 ^ 7 ^ 7, error(resource_error(_), _), writeln(power)), findall(Y, member(Y, [1, 2]), L), writeln(L).
"""
    return compare("resources", prog, ["env", "heap", "choice", "type_error(atom,1)", "power", "[1,2]"], env={"HORNWRIGHT_HEAP_MB": "48"}, timeout=200)
def gcstress():
    """A program mixing everything, with the collector run at every call."""
    prog = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "mixed.pl")).read()
    a, _, rc = run(prog)
    out, err, rc2 = run(prog, goal="set_prolog_flag(gc_stress,true),main", timeout=500)
    ok = rc == 0 and rc2 == 0 and a == out and len(a) > 100
    print("%-12s %6d lines    %s" % ("gcstress", len(a.splitlines()), "ok" if ok else "FAILED " + err[-300:]))
    return ok
def tools():
    out, err, rc = run(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tools.pl")).read(), goal="true")
    n, bad = out.count("ok "), [l for l in out.splitlines() if l.startswith("FAILED")]
    ok = rc == 0 and n == 22 and not bad
    print("%-12s %6d checks  %s" % ("tools", n, "ok" if ok else "FAILED %s %s" % (bad, err[-300:])))
    return ok
def toplevel():
    """A scripted session, compared line by line."""
    script = """X = 1.
member(X, [a, b]).
;
member(X, [a, b]).

fail.
use_module(library(clpfd)).
X in 1..5, X #> 2.
[A,B] ins 1..3, A #< B.
length(L, 2).
X = f(_, Y, Y).
freeze(X, true).
dif(X, f(Y)).
foo(.
atom_length(X, Y).
undefined_zz.
throw(my).
X is 2 ** 0.5.
assertz(cell(1)), cell(X).
X = "ab".
X = 'A b'.
"""
    want = """?- X = 1.
?- X = a ;
X = b.
?- X = a .
?- false.
?- true.
?- X in 3..5.
?- A+1#=<B, A in 1..2, B in 2..3.
?- L = [_A,_B].
?- X = f(_A,Y,Y).
?- freeze(X,true).
?- dif(X,f(Y)).
?- ?- ?- ?- ?- X = 1.4142135623730951.
?- X = 1.
?- X = [97,98].
?- X = 'A b'.
?- 
"""
    p = subprocess.run([BIN, "-q"], input=script, capture_output=True, text=True, timeout=60)
    got = p.stdout.split("\n", 1)[1] if p.stdout.startswith("Hornwright") else p.stdout
    errs = p.stderr.splitlines()
    ok = got == want and len(errs) == 4 and "line 14" in errs[0] and errs[1].endswith("instantiation_error in atom_length/2") and "unknown procedure undefined_zz/0" in errs[2]
    print("%-12s %6d lines    %s" % ("toplevel", len(want.splitlines()), "ok" if ok else "FAILED"))
    if not ok: print(got, errs)
    return ok
def libraries():
    """Loading a library, even one that is already there, must not add clauses, and a later syntax error is reported once."""
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lib")
    libs = sorted(f[:-3] for f in os.listdir(here) if f.endswith(".pl")) + ["pairs", "apply", "aggregate"]
    bad = []
    for l in libs:
        goal = "use_module(library(%s)), use_module(library(%s)), findall(X, member(X, [1, 2]), L), findall(Y, append(Y, _, [a]), M), print(L-M), nl, halt" % (l, l)
        p = subprocess.run([BIN, "-g", goal], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
        if p.stdout.strip() != "[1,2]-[[],[a]]": bad.append((l, p.stdout[:80], p.stderr[:80]))
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "x.pl")
        with open(f, "w") as h: h.write(":- use_module(library(lists)).\nz :- foo(b c).\n")
        p = subprocess.run([BIN, f, "-g", "halt"], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
        if p.stderr.count("syntax error") != 1: bad.append(("syntax error", p.stderr[:80]))
    print("%-12s %6d loads    %s" % ("libraries", len(libs) + 1, "FAILED" if bad else "ok"))
    for b in bad: print(b)
    return not bad
def regress():
    """Goals that once crashed, hung or gave a wrong answer."""
    cases = [
        # a destructively stored term must survive backtracking
        ("T = c(0), ( member(X, [1, 2, 3]), Y is X / 4, nb_setarg(1, T, g(X, Y)), fail ; true ), length(_, 300), atom_codes(abc, _)", "T", "c(g(3,0.75))"),
        ("T = c(0), ( nb_setarg(1, T, f(Z, Z)), fail ; true ), garbage_collect, T = c(f(1, W))", "W", "1"),
        # comparisons with special floats, and exact ones with rationals
        ("X is inf, X > 1 << 70, \\+ X < 1 << 70, -X < -(1 << 70)", "ok", "ok"),
        ("X is nan, \\+ X =:= X, X =\\= 1.0, \\+ X > 1, \\+ X >= 1 << 70, \\+ X =< 1 rdiv 3, \\+ call(>, X, 1)", "ok", "ok"),
        ("\\+ 1 rdiv 3 =:= 0.3333333333333333, 1 rdiv 3 > 0.3333333333333333, 1 rdiv 2 =:= 0.5", "ok", "ok"),
        ("X is rational(inf)", "X", "evaluation_error(undefined)"),
        ("X is nan, msort([1.0, X, 0.0, -0.0, 2], [_, A, B|_]), msort([0.0, -0.0], L)", "[A,B]-L", "[-0.0,0.0]-[-0.0,0.0]"),
        # cyclic goals, clauses and expressions are refused
        ("X = [X], Y is X", "Y", "representation_error(cyclic_term)"), ("X = 1 + X, Y is X", "Y", "representation_error(cyclic_term)"),
        ("X = (true, X), call(X)", "ok", "representation_error(cyclic_term)"), ("X = a:X, call(X)", "ok", "representation_error(cyclic_term)"),
        ("X = f(X), assertz(p(X))", "ok", "representation_error(cyclic_term)"), ("X = (a :- X), assertz(X)", "ok", "representation_error(cyclic_term)"),
        # findall/3 cannot be resumed through a captured continuation
        ("reset(findall(X, shift(X), _), _, _)", "ok", "permission_error(capture,findall,_)"), ("fa(_)", "ok", "permission_error(capture,findall,_)"),
        ("format(\"~1r\", [5])", "ok", "domain_error(radix,1)"), ("format(\"~40r\", [5])", "ok", "domain_error(radix,40)"),
        ("with_output_to(atom(A), format(\"~150f\", [0.5])), atom_length(A, N)", "N", "152"), ("format(\"~c\", [a])", "ok", "type_error(integer,a)"),
        ("atom_number('0''\u00e9', X)", "X", "233"),
    ]
    goals = [(i, t, g) for i, (g, t, _) in enumerate(cases)]
    prog = ":- dynamic(p/1).\n:- table fa/1.\nfa(X) :- findall(Y, fa(Y), L), length(L, X).\n" + "\n".join("g(%d, %s, (%s))." % g for g in goals)
    prog += "\nmain :- g(_, T, G), ( catch(G, E, true) -> ( nonvar(E) -> ( E = error(F, _) -> R = F ; R = E ) ; R = T ) ; R = no ), ( R = permission_error(A, B, _) -> print(permission_error(A, B, '_')) ; print(R) ), nl, fail.\nmain.\n"
    return compare("regress", prog, [c[2].replace("_)", "'_')") if c[2].endswith("_)") else c[2] for c in cases], timeout=60)
def main():
    names = sys.argv[2:] or ["regress", "bignum", "floats", "tabling", "clpfd", "clpb", "clpq", "roundtrip", "deep", "resources", "gcstress", "tools", "toplevel", "libraries"]
    res = [globals()[n]() for n in names]
    return 0 if all(res) else 1
sys.exit(main())
