"""Random terminating programs and goals for the differential tests.

Predicate p0..p5 only calls higher-numbered ones (or itself on a shorter list
or smaller number), so everything terminates.  Output is canonical syntax."""
import random, sys
ATOMS = ["a", "b", "c", "[]", "foo"]
class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
    def term(self, vs, d=2):
        r = self.r
        k = r.random()
        if k < 0.42 and vs: return r.choice(vs)
        if k < 0.6 or d == 0: return r.choice(ATOMS)
        if k < 0.72: return str(r.randint(-3, 6))
        if k < 0.75: return r.choice(["0.5", "1.0", "-2.5"])
        if k < 0.88: return "%s(%s)" % (r.choice(["f", "g"]), ",".join(self.term(vs, d - 1) for _ in range(r.randint(1, 2))))
        n = r.randint(0, 3)
        tail = "|" + r.choice(vs) if vs and n and r.random() < 0.25 else ""
        return "[%s%s]" % (",".join(self.term(vs, d - 1) for _ in range(n)), tail)
    def expr(self, vs, d=2):
        r = self.r
        k = r.random()
        if d == 0 or k < 0.35: return str(r.randint(-4, 9))
        if k < 0.6 and vs: return r.choice(vs)
        if k < 0.64: return r.choice(["a", "foo(1)", "1.5"])
        if k < 0.72: return "%s(%s)" % (r.choice(["'-'", "abs", "sign", "'\\\\'"]), self.expr(vs, d - 1))
        op = r.choice(["'+'", "'-'", "'*'", "'//'", "mod", "rem", "div", "min", "max", "'/\\\\'", "'\\\\/'", "xor", "'+'", "'-'", "'*'"])
        return "%s(%s,%s)" % (op, self.expr(vs, d - 1), self.expr(vs, d - 1))
    def goal(self, lvl, vs, d=2):
        r = self.r
        k = r.random()
        if d > 0 and k < 0.36:
            c = r.random()
            g = lambda: self.goal(lvl, vs, d - 1)
            if c < 0.22: return "','(%s,%s)" % (g(), g())
            if c < 0.38: return "';'(%s,%s)" % (g(), g())
            if c < 0.54: return "';'('->'(%s,%s),%s)" % (g(), g(), g())
            if c < 0.60: return "'->'(%s,%s)" % (g(), g())
            if c < 0.68: return "';'('*->'(%s,%s),%s)" % (g(), g(), g())
            if c < 0.78: return "'\\\\+'(%s)" % g()
            if c < 0.86: return "catch(%s,%s,%s)" % (g(), r.choice(["foo", "a", "f(%s)" % r.choice(vs), "1"] + (["error(%s,_)" % r.choice(vs), "error(type_error(%s,_),_)" % r.choice(vs)] if lvl >= 0 else [])), g())
            if c < 0.90: return "call(%s)" % g()
            if c < 0.93: return "once(%s)" % g()
            if c < 0.96: return "findall(%s,%s,%s)" % (self.term(vs, 1), g(), r.choice(vs))
            t = "%s(%s,%s,%s)" % (r.choice(["bagof", "setof"]), self.term(vs, 1), self.ex(vs, g()), r.choice(vs))
            return t
        if k < 0.60 and lvl < 5:
            return self.call(r.randint(lvl + 1, 5), vs)
        k = r.random()
        x = r.choice(vs)
        if k < 0.10: return "'!'"
        if k < 0.24: return "'='(%s,%s)" % (x, self.term(vs))
        if k < 0.32: return "is(%s,%s)" % (x, self.expr(vs))
        if k < 0.40: return "%s(%s,%s)" % (r.choice(["'<'", "'>'", "'=<'", "'>='", "'=:='", "'=\\\\='"]), self.expr(vs, 1), self.expr(vs, 1))
        if k < 0.48: return "member(%s,[%s])" % (x, ",".join(self.term(vs, 1) for _ in range(r.randint(1, 4))))
        if k < 0.52: return "append(%s,%s,[%s])" % (x, r.choice(vs), ",".join(self.term(vs, 0) for _ in range(r.randint(0, 3))))
        if k < 0.56: return "%s(%s,%s)" % (r.choice(["'=='", "'\\\\=='", "'\\\\='", "'@<'", "'@>='"]), self.term(vs, 1), self.term(vs, 1))
        if k < 0.61: return "%s(%s)" % (r.choice(["var", "nonvar", "atom", "integer", "atomic", "compound", "callable", "number", "float"]), self.term(vs, 1))
        if k < 0.64: return "functor(%s,%s,%s)" % (self.term(vs, 1), self.term(vs, 0), self.term(vs, 0))
        if k < 0.67: return "arg(%d,%s,%s)" % (r.randint(0, 2), self.term(vs, 1), x)
        if k < 0.70: return "'=..'(%s,%s)" % (self.term(vs, 1), r.choice(vs + ["[foo,a]", "[f|a]", "[]"]))
        if k < 0.73: return "copy_term(%s,%s)" % (self.term(vs), x)
        if k < 0.78: return "throw(%s)" % self.term(vs, 1)
        if k < 0.84: return "emit(%s)" % self.term(vs, 1)
        if k < 0.87: return "between(%d,%d,%s)" % (r.randint(-1, 2), r.randint(0, 4), x)
        if k < 0.90: return "%s(pd(%s))" % (r.choice(["assertz", "asserta"]), self.term(vs, 1))
        if k < 0.92: return "retract(pd(%s))" % self.term(vs, 1)
        if k < 0.94: return "pd(%s)" % x
        if k < 0.96: return "%s(%s,%s)" % (r.choice(["sort", "msort"]), "[%s]" % ",".join(self.term(vs, 1) for _ in range(3)), x)
        if k < 0.97: return "compare(%s,%s,%s)" % (x, self.term(vs, 1), self.term(vs, 1))
        if k < 0.985: return "term_variables(%s,%s)" % (self.term(vs), x)
        return r.choice(["true", "fail", "undefd(%s)" % x, "clause(p5(%s,_),_)" % x, "length([a,%s],%s)" % (x, r.choice(vs))])
    def ex(self, vs, g):
        return "'^'(%s,%s)" % (self.r.choice(vs), g) if self.r.random() < 0.5 else g
    def call(self, i, vs):
        return "p%d(%s,%s)" % (i, self.term(vs, 1), self.term(vs, 1))
    def body(self, lvl, vs):
        gs = [self.goal(lvl, vs) for _ in range(self.r.randint(1, 3))]
        b = gs[-1]
        for g in reversed(gs[:-1]):
            b = "','(%s,%s)" % (g, b)
        return b
    def case(self, cid):
        r = self.r
        cl = ["pd(a)", "pd(1)"]
        for i in range(6):
            for _ in range(r.randint(1, 4)):
                vs = ["X", "Y", "Z", "W"][:r.randint(2, 4)]
                head = "p%d(%s,%s)" % (i, self.term(vs, 1), self.term(vs, 1))
                if r.random() < 0.3: cl.append(head)
                else: cl.append("':-'(%s,%s)" % (head, self.body(i, vs)))
        k = r.random()
        if k < 0.3: cl += ["prec([],Z,Z)", "':-'(prec([H|T],A,Z),','(%s,prec(T,f(H,A),Z)))" % self.goal(4, ["H", "A"], 1)]
        goals = []
        for _ in range(4):
            vs = ["A", "B", "C"]
            goals.append(self.goal(-1, vs, 2) if r.random() < 0.6 else self.call(r.randint(0, 2), vs))
        if k < 0.3: goals.append("prec([a,B,3],[],A)")
        return "case(%d,[%s],[%s]).\n" % (cid, ",".join(cl), ",".join(goals))
if __name__ == "__main__":
    seed, n = int(sys.argv[1]), int(sys.argv[2])
    g = Gen(seed)
    sys.stdout.write("".join(g.case(i) for i in range(n)))
