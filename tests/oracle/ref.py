"""A deliberately small reference Prolog interpreter, standard library only.

It shares no code or design with the C system: terms are Python objects, the
solver keeps an explicit goal list and choice stack, and clauses are renamed by
walking them.  Used as a differential oracle."""
import re, sys
from functools import cmp_to_key

class Var:
    __slots__ = ("ref", "n")
    count = 0
    def __init__(self):
        Var.count += 1
        self.ref = None
        self.n = Var.count

class Atom:
    __slots__ = ("name",)
    table = {}
    def __new__(cls, name):
        a = cls.table.get(name)
        if a is None:
            a = object.__new__(cls)
            a.name = name
            cls.table[name] = a
        return a

class Struct:
    __slots__ = ("name", "args")
    def __init__(self, name, args):
        self.name = name
        self.args = args

NIL = Atom("[]")
TRUE = Atom("true")
def mklist(xs, tail=NIL):
    for x in reversed(xs):
        tail = Struct(".", (x, tail))
    return tail
def deref(t):
    while type(t) is Var and t.ref is not None:
        t = t.ref
    return t

# ---- reader for the canonical subset written by gen.py ----
TOK = re.compile(r"\s*(?:(-?\d+\.\d+)|(-?\d+)|([A-Z_][A-Za-z0-9_]*)|([a-z][A-Za-z0-9_]*|'(?:[^'\\]|\\.)*')|(.))", re.S)
def tokens(s):
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            break
        i = m.end()
        f, n, v, a, p = m.groups()
        if f is not None: out.append(("num", float(f)))
        elif n is not None: out.append(("num", int(n)))
        elif v is not None: out.append(("var", v))
        elif a is not None: out.append(("atom", re.sub(r"\\(.)", r"\1", a[1:-1]) if a[0] == "'" else a))
        elif p is not None and not p.isspace(): out.append(("p", p))
    return out
class Reader:
    def __init__(self, text):
        self.t = tokens(text)
        self.i = 0
    def next(self):
        self.i += 1
        return self.t[self.i - 1]
    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else ("eof", "")
    def clause(self):
        self.vars = {}
        t = self.term()
        assert self.next() == ("p", "."), self.t[self.i - 3:self.i + 3]
        return t
    def term(self):
        k, v = self.next()
        if k == "num":
            return v
        if k == "var":
            if v == "_":
                return Var()
            return self.vars.setdefault(v, Var())
        if k == "atom":
            if self.peek() == ("p", "("):
                self.next()
                args = [self.term()]
                while self.peek() == ("p", ","):
                    self.next()
                    args.append(self.term())
                assert self.next() == ("p", ")")
                return Struct(v, tuple(args))
            return Atom(v)
        if v == "[":
            if self.peek() == ("p", "]"):
                self.next()
                return NIL
            xs = [self.term()]
            while self.peek() == ("p", ","):
                self.next()
                xs.append(self.term())
            tail = NIL
            if self.peek() == ("p", "|"):
                self.next()
                tail = self.term()
            assert self.next() == ("p", "]")
            return mklist(xs, tail)
        raise SyntaxError(repr((k, v)))

# ---- writer ----
def quote(a):
    if re.fullmatch(r"[a-z][A-Za-z0-9_]*|[+\-*/\\^<>=~:.?@#&$]+|\[\]|!|;|\{\}", a) and a != ".":
        return a
    return "'" + a.replace("\\", "\\\\").replace("'", "\\'") + "'"
def show(t, names):
    t = deref(t)
    if type(t) is Var:
        if t not in names:
            names[t] = "_%d" % len(names)
        return names[t]
    if type(t) is Atom:
        return quote(t.name)
    if type(t) in (int, float):
        return repr(t)
    if t.name == "." and len(t.args) == 2:
        out = [show(t.args[0], names)]
        t = deref(t.args[1])
        while type(t) is Struct and t.name == "." and len(t.args) == 2:
            out.append(show(t.args[0], names))
            t = deref(t.args[1])
        return "[" + ",".join(out) + ("" if t is NIL else "|" + show(t, names)) + "]"
    return quote(t.name) + "(" + ",".join(show(a, names) for a in t.args) + ")"

class PrologError(Exception):
    def __init__(self, ball):
        self.ball = ball
def err(formal):
    return PrologError(Struct("error", (formal, Var())))
def type_err(ty, c): return err(Struct("type_error", (Atom(ty), c)))
def inst_err(): return err(Atom("instantiation_error"))

def rank(t):
    ty = type(t)
    return 0 if ty is Var else 1 if ty is float else 2 if ty is int else 3 if ty is Atom else 5
def compare(a, b):
    a, b = deref(a), deref(b)
    if a is b:
        return 0
    x, y = rank(a), rank(b)
    if x != y:
        return -1 if x < y else 1
    if x == 0:
        raise Excluded("the order of distinct variables is implementation defined")
    if x in (1, 2):
        return (a > b) - (a < b)
    if x == 3:
        p, q = a.name.encode(), b.name.encode()
        return (p > q) - (p < q)
    if len(a.args) != len(b.args):
        return -1 if len(a.args) < len(b.args) else 1
    if a.name != b.name:
        return -1 if a.name.encode() < b.name.encode() else 1
    for p, q in zip(a.args, b.args):
        c = compare(p, q)
        if c:
            return c
    return 0
KEY = cmp_to_key(compare)
def same(a, b):
    a, b = deref(a), deref(b)
    if type(a) is Struct and type(b) is Struct:
        return a.name == b.name and len(a.args) == len(b.args) and all(same(x, y) for x, y in zip(a.args, b.args))
    return a is b or (type(a) is type(b) and type(a) in (int, float) and a == b)

def copy(t, m):
    t = deref(t)
    if type(t) is Var:
        if t not in m:
            m[t] = Var()
        return m[t]
    if type(t) is Struct:
        return Struct(t.name, tuple(copy(a, m) for a in t.args))
    return t
def variables(t, acc):
    t = deref(t)
    if type(t) is Var:
        if t not in acc:
            acc.append(t)
    elif type(t) is Struct:
        for a in t.args:
            variables(a, acc)
    return acc
def variant(a, b, m1, m2):
    a, b = deref(a), deref(b)
    if type(a) is Var and type(b) is Var:
        return m1.setdefault(a, b) is b and m2.setdefault(b, a) is a
    if type(a) is Struct and type(b) is Struct:
        return a.name == b.name and len(a.args) == len(b.args) and all(variant(x, y, m1, m2) for x, y in zip(a.args, b.args))
    return type(a) is type(b) and a == b if not isinstance(a, (Var, Struct)) and not isinstance(b, (Var, Struct)) else False

def to_list(t):
    out, t = [], deref(t)
    while type(t) is Struct and t.name == "." and len(t.args) == 2:
        out.append(t.args[0])
        t = deref(t.args[1])
    if type(t) is Var:
        raise inst_err()
    if t is not NIL:
        return None
    return out

def evaluate(t):
    t = deref(t)
    if type(t) is Var:
        raise inst_err()
    if type(t) in (int, float):
        return t
    if type(t) is Atom:
        raise type_err("evaluable", Struct("/", (t, 0)))
    n, args = t.name, t.args
    if n == "." and len(args) == 2 and deref(args[1]) is NIL: return evaluate(args[0])
    if len(args) == 1 and n in ("-", "abs", "sign", "\\"):
        x = evaluate(args[0])
        if n == "-": return -x
        if n == "abs": return abs(x)
        if n == "sign": return float((x > 0) - (x < 0)) if type(x) is float else (x > 0) - (x < 0)
        if type(x) is float: raise type_err("integer", x)
        return ~x
    if len(args) == 2 and n in ("+", "-", "*", "//", "mod", "rem", "div", "min", "max", "/\\", "\\/", "xor", ">>", "<<", "/", "gcd"):
        x, y = evaluate(args[0]), evaluate(args[1])
        if n == "+": return x + y
        if n == "-": return x - y
        if n == "*": return x * y
        if n == "min": return x if x <= y else y
        if n == "max": return x if x >= y else y
        if n == "/":
            if y == 0:
                raise err(Struct("evaluation_error", (Atom("undefined" if type(y) is float and x == 0 or type(x) is float and x == 0 else "zero_divisor"),)))
            return x / y
        for v in (x, y):
            if type(v) is float: raise type_err("integer", v)
        if n in ("//", "mod", "rem", "div"):
            if y == 0: raise err(Struct("evaluation_error", (Atom("zero_divisor"),)))
            if n == "div": return x // y
            if n == "mod": return x % y
            q = abs(x) // abs(y)
            q = q if (x < 0) == (y < 0) else -q
            return q if n == "//" else x - q * y
        if n == "gcd":
            x, y = abs(x), abs(y)
            while y: x, y = y, x % y
            return x
        if n == "/\\": return x & y
        if n == "\\/": return x | y
        if n == "xor": return x ^ y
        if n == ">>": return x >> y if y >= 0 else x << -y
        return x << y if y >= 0 else x >> -y
    raise type_err("evaluable", Struct("/", (Atom(n), len(args))))

class Choice:
    __slots__ = ("kind", "goals", "trail", "alt", "data")
    def __init__(self, kind, goals, trail, alt, data=None):
        self.kind, self.goals, self.trail, self.alt, self.data = kind, goals, trail, alt, data

CONTROL = {",": 2, ";": 2, "->": 2, "*->": 2, "\\+": 1}
def body_ok(g):
    g = deref(g)
    if type(g) is Var: return True
    if type(g) in (int, float): return False
    if type(g) is Struct and CONTROL.get(g.name) == len(g.args):
        return all(body_ok(a) for a in g.args)
    return True

class Excluded(Exception):
    """The case builds a cyclic term or runs too long: not a fair comparison."""
def occurs(v, t):
    st = [t]
    while st:
        x = deref(st.pop())
        if x is v: return True
        if type(x) is Struct: st.extend(x.args)
    return False

class Engine:
    """Goal list: nested tuples (goal, cutbarrier, rest); barrier is a choice stack height."""
    def __init__(self):
        self.db, self.trail, self.choices, self.log = {}, [], [], []
        self.gen = 0
        self.steps = 0
    def bind(self, v, t):
        if type(t) is Struct and occurs(v, t): raise Excluded("cyclic term")
        v.ref = t
        self.trail.append(v)
    def unify(self, a, b):
        st = [(a, b)]
        while st:
            a, b = st.pop()
            a, b = deref(a), deref(b)
            if a is b: continue
            if type(a) is Var: self.bind(a, b)
            elif type(b) is Var: self.bind(b, a)
            elif type(a) is Struct and type(b) is Struct:
                if a.name != b.name or len(a.args) != len(b.args): return False
                st.extend(zip(a.args, b.args))
            elif type(a) is not type(b) or type(a) is Struct or a != b: return False
        return True
    def undo(self, n):
        while len(self.trail) > n:
            self.trail.pop().ref = None
    def add(self, clause, front=False):
        c = deref(clause)
        if type(c) is Struct and c.name == ":-" and len(c.args) == 2: h, b = deref(c.args[0]), deref(c.args[1])
        else: h, b = c, TRUE
        if type(h) is Var: raise inst_err()
        if type(h) in (int, float): raise type_err("callable", h)
        if not body_ok(b): raise type_err("callable", b)
        m = {}
        h, b = copy(h, m), copy(b, m)
        key = (h.name, len(h.args) if type(h) is Struct else 0)
        self.gen += 1
        rec = [h, b, self.gen, None]
        lst = self.db.get(key, [])
        self.db[key] = [rec] + lst if front else lst + [rec]
    def solutions(self, goal, limit):
        """Yield once per solution of goal, isolated from the caller's choices."""
        saved = self.choices
        self.choices = [Choice("stop", None, len(self.trail), None)]
        try:
            goals = (goal, 1, None)
            n = 0
            while True:
                if not self.run(goals): return
                yield True
                n += 1
                if n >= limit: return
                goals = False
        finally:
            inner = self.choices
            self.undo(inner[0].trail) if inner else None
            self.choices = saved
    def fail(self):
        """Backtrack; return the goals to continue with, or None when exhausted."""
        while True:
            c = self.choices[-1]
            self.undo(c.trail)
            if c.kind == "stop": return None
            if c.kind == "catch":
                self.choices.pop()
                continue
            if c.kind == "goals":
                self.choices.pop()
                return c.goals
            r = c.alt(c)
            if r is not False: return r
    def run(self, goals):
        while True:
            if goals == (): return True
            try:
                goals = self.fail() if goals is False else self.step(goals)
                if goals is None: return False
            except PrologError as e:
                goals = self.handle(e)
    def handle(self, e):
        ball = copy(e.ball, {})
        while True:
            c = self.choices[-1]
            if c.kind == "stop": raise PrologError(ball)
            self.choices.pop()
            if c.kind == "catch" and c.data[3][0]:
                self.undo(c.trail)
                catcher, rec, cut, _ = c.data
                n = len(self.trail)
                if self.unify(catcher, ball): return (Struct("call", (rec,)), 0, c.goals)
                self.undo(n)
    def step(self, goals):
        g, cut, rest = goals
        self.steps += 1
        if self.steps > 60000: raise Excluded("too long")
        g = deref(g)
        rest = rest if rest is not None else ()
        if type(g) is Var: raise inst_err()
        if type(g) in (int, float): raise type_err("callable", g)
        if type(g) is Atom: name, args, n = g.name, (), 0
        else: name, args, n = g.name, g.args, len(g.args)
        if n == 0:
            if name == "true": return rest
            if name in ("fail", "false"): return False
            if name == "!":
                del self.choices[cut:]
                return rest
        if name == "," and n == 2: return (args[0], cut, (args[1], cut, rest))
        if name == ";" and n == 2:
            l = deref(args[0])
            if type(l) is Struct and l.name == "->" and len(l.args) == 2:
                h = len(self.choices)
                self.choices.append(Choice("goals", (args[1], cut, rest), len(self.trail), None))
                return (l.args[0], h + 1, (Struct("$cut", (h,)), 0, (l.args[1], cut, rest)))
            if type(l) is Struct and l.name == "*->" and len(l.args) == 2:
                h = len(self.choices)
                ch = Choice("goals", (args[1], cut, rest), len(self.trail), None)
                self.choices.append(ch)
                return (l.args[0], h + 1, (Struct("$soft", (ch,)), 0, (l.args[1], cut, rest)))
            self.choices.append(Choice("goals", (args[1], cut, rest), len(self.trail), None))
            return (args[0], cut, rest)
        if name == "->" and n == 2: return (Struct(";", (g, Atom("fail"))), cut, rest)
        if name == "*->" and n == 2: return (args[0], len(self.choices), (args[1], cut, rest))
        if name == "\\+" and n == 1:
            h = len(self.choices)
            self.choices.append(Choice("goals", rest if rest != () else (), len(self.trail), None))
            return (args[0], h + 1, (Struct("$cut", (h,)), 0, (Atom("fail"), 0, ())))
        if name == "$cut":
            del self.choices[args[0]:]
            return rest
        if name == "$soft":
            args[0].kind = "catch"
            args[0].data = (None, None, None, [False])
            return rest
        if name == "$popcatch":
            args[0][0] = False
            return rest
        if name == "call" and n >= 1:
            t = deref(args[0])
            if n > 1:
                if type(t) is Var: raise inst_err()
                if type(t) in (int, float): raise type_err("callable", t)
                t = Struct(t.name, (t.args if type(t) is Struct else ()) + args[1:])
            if type(t) is Var: raise inst_err()
            if not body_ok(t): raise type_err("callable", t)
            return (t, len(self.choices), rest)
        if name == "catch" and n == 3:
            flag = [True]
            self.choices.append(Choice("catch", rest, len(self.trail), None, (args[1], args[2], cut, flag)))
            return (Struct("call", (args[0],)), 0, (Struct("$exit", (flag,)), 0, rest))
        if name == "$exit": return self.exit_catch(args[0], rest)
        if name == "findall" and n == 3: return self.builtin_findall(args, rest)
        if name in ("bagof", "setof") and n == 3: return self.builtin_bagof(name, args, rest)
        f = BUILTINS.get((name, n))
        if f is not None: return rest if f(self, *args) else False
        f = NONDET.get((name, n))
        if f is not None: return self.alternatives(f(self, *args), rest)
        key = (name, n)
        if key not in self.db: raise err(Struct("existence_error", (Atom("procedure"), Struct("/", (Atom(name), n)))))
        return self.call_user(g, [c for c in self.db[key] if c[3] is None], rest)
    def exit_catch(self, flag, rest):
        # leaving the catch deactivates it until backtracking re-enters the goal
        flag[0] = False
        self.choices.append(Choice("alt", None, len(self.trail), lambda c: (flag.__setitem__(0, True), self.choices.pop(), False)[2]))
        return rest
    def call_user(self, g, clauses, rest):
        base = len(self.choices)
        it = iter(clauses)
        def retry(c):
            for cl in it:
                m = {}
                h, b = copy(cl[0], m), copy(cl[1], m)
                mark = len(self.trail)
                if type(g) is Atom or self.unify(h, g): return (b, base, rest)
                self.undo(mark)
            if c is not None: del self.choices[base:]
            return False
        self.choices.append(Choice("alt", None, len(self.trail), retry))
        return False
    def alternatives(self, gen, rest):
        base = len(self.choices)
        mark = len(self.trail)
        def retry(c):
            for _ in gen:
                return rest
            del self.choices[base:]
            return False
        self.choices.append(Choice("alt", None, mark, retry))
        return False
    def collect(self, template, goal):
        out = []
        for _ in self.solutions(Struct("call", (goal,)), 10 ** 9):
            out.append(copy(template, {}))
        return out
    def builtin_findall(self, args, rest):
        partial_list(args[2])
        return rest if self.unify(args[2], mklist(self.collect(args[0], args[1]))) else False
    def builtin_bagof(self, name, args, rest):
        t, g, l = args
        partial_list(l)
        g = deref(g)
        bound = []
        while type(g) is Struct and g.name == "^" and len(g.args) == 2:
            bound.append(g.args[0])
            g = deref(g.args[1])
        if type(g) is Var: raise inst_err()
        if type(g) in (int, float): raise type_err("callable", g)
        bv = variables(Struct("b", (t,) + tuple(bound)), [])
        ws = [v for v in variables(g, []) if v not in bv]
        res = self.collect(Struct("-", (Struct("v", tuple(ws)) if ws else Atom("v"), t)), g)
        if not res: return False
        fin = (lambda xs: mklist(dedup(xs))) if name == "setof" else mklist
        if not ws: return rest if self.unify(l, fin([r.args[1] for r in res])) else False
        res.sort(key=lambda r: KEY(r.args[0]))
        w = Struct("v", tuple(ws))
        def groups(eng):
            todo = res
            while todo:
                first = todo[0]
                same, other = [first], []
                for r in todo[1:]:
                    (same if variant(r.args[0], first.args[0], {}, {}) else other).append(r)
                todo = other
                for r in same[1:]:
                    self.unify(r.args[0], first.args[0])
                if self.unify(w, first.args[0]) and self.unify(l, fin([r.args[1] for r in same])): yield True
                self.undo(mark)
        mark = len(self.trail)
        return self.alternatives(groups(self), rest)

def dedup(xs):
    xs = sorted(xs, key=KEY)
    out = []
    for x in xs:
        if not out or compare(out[-1], x): out.append(x)
    return out
def callable_(t): return type(t) in (Atom, Struct)
def num_cmp(op):
    def f(e, a, b):
        x, y = evaluate(a), evaluate(b)
        return op(x, y)
    return f
def b_functor(e, t, n, a):
    t, n, a = deref(t), deref(n), deref(a)
    if type(t) is Var:
        if type(n) is Var or type(a) is Var: raise inst_err()
        if type(a) is not int: raise type_err("integer", a)
        if type(n) is Struct: raise type_err("atomic", n)
        if a < 0: raise err(Struct("domain_error", (Atom("not_less_than_zero"), a)))
        if a == 0: return e.unify(t, n)
        if type(n) is not Atom: raise type_err("atom", n)
        return e.unify(t, Struct(n.name, tuple(Var() for _ in range(a))))
    if type(t) is Struct: return e.unify(n, Atom(t.name)) and e.unify(a, len(t.args))
    return e.unify(n, t) and e.unify(a, 0)
def b_arg(e, n, t, a):
    n, t = deref(n), deref(t)
    if type(n) is Var or type(t) is Var: raise inst_err()
    if type(n) is not int: raise type_err("integer", n)
    if type(t) is not Struct: raise type_err("compound", t)
    if n < 0: raise err(Struct("domain_error", (Atom("not_less_than_zero"), n)))
    return 1 <= n <= len(t.args) and e.unify(a, t.args[n - 1])
def b_univ(e, t, l):
    t = deref(t)
    if type(t) is Struct: return e.unify(l, mklist([Atom(t.name)] + list(t.args)))
    if type(t) is not Var: return e.unify(l, mklist([t]))
    if type(deref(l)) is Var: raise inst_err()
    xs = to_list(l)
    if xs is None: raise type_err("list", l)
    if not xs: raise err(Struct("domain_error", (Atom("non_empty_list"), NIL)))
    h = deref(xs[0])
    if type(h) is Var: raise inst_err()
    if len(xs) == 1:
        if type(h) is Struct: raise type_err("atomic", h)
        return e.unify(t, h)
    if type(h) is Struct: raise type_err("atomic", h)
    if type(h) is not Atom: raise type_err("atom", h)
    return e.unify(t, Struct(h.name, tuple(xs[1:])))
def b_sort(dd):
    def f(e, a, b):
        xs = to_list(a)
        if xs is None: raise type_err("list", a)
        if dd: partial_list(b)
        return e.unify(b, mklist(dedup(xs) if dd else sorted(xs, key=KEY)))
    return f
def b_throw(e, b):
    b = deref(b)
    if type(b) is Var: raise inst_err()
    raise PrologError(copy(b, {}))
def b_length(e, l, n):
    xs = to_list(l)
    if xs is None: raise type_err("list", l)
    if type(deref(n)) not in (Var, int): raise type_err("integer", n)
    return e.unify(n, len(xs))
def n_between(e, a, b, x):
    a, b, x = deref(a), deref(b), deref(x)
    if type(a) is Var or type(b) is Var: raise inst_err()
    if type(x) not in (Var, int): raise type_err("integer", x)
    for i in range(a, b + 1):
        mark = len(e.trail)
        if e.unify(x, i): yield True
        e.undo(mark)
def n_clause(e, h, b):
    h = deref(h)
    key = (h.name, len(h.args) if type(h) is Struct else 0)
    for c in [c for c in e.db.get(key, []) if c[3] is None]:
        m = {}
        mark = len(e.trail)
        if e.unify(copy(c[0], m), h) and e.unify(copy(c[1], m), b): yield True
        e.undo(mark)
def n_retract(e, t):
    t = deref(t)
    if type(t) is Struct and t.name == ":-" and len(t.args) == 2: h, b = deref(t.args[0]), t.args[1]
    else: h, b = t, TRUE
    key = (h.name, len(h.args) if type(h) is Struct else 0)
    for c in [c for c in e.db.get(key, []) if c[3] is None]:
        if c[3] is not None: continue
        m = {}
        mark = len(e.trail)
        if e.unify(copy(c[0], m), h) and e.unify(copy(c[1], m), b):
            c[3] = True
            e.db[key] = [x for x in e.db[key] if x is not c]
            yield True
        e.undo(mark)
def b_compare(e, o, a, b):
    o = deref(o)
    if type(o) is not Var:
        if type(o) is not Atom: raise type_err("atom", o)
        if o.name not in "<=>": raise err(Struct("domain_error", (Atom("order"), o)))
    return e.unify(o, Atom("<=>"[compare(a, b) + 1]))
def partial_list(t):
    u = deref(t)
    while type(u) is Struct and u.name == "." and len(u.args) == 2: u = deref(u.args[1])
    if type(u) is not Var and u is not NIL: raise type_err("list", t)
def b_neq(e, a, b):
    mark = len(e.trail)
    r = e.unify(a, b)
    e.undo(mark)
    return not r
def b_emit(e, t):
    e.log.append(show(t, {}))
    return True
BUILTINS = {
    ("=", 2): lambda e, a, b: e.unify(a, b), ("\\=", 2): b_neq, ("==", 2): lambda e, a, b: same(a, b), ("\\==", 2): lambda e, a, b: not same(a, b),
    ("@<", 2): lambda e, a, b: compare(a, b) < 0, ("@>", 2): lambda e, a, b: compare(a, b) > 0, ("@=<", 2): lambda e, a, b: compare(a, b) <= 0, ("@>=", 2): lambda e, a, b: compare(a, b) >= 0,
    ("compare", 3): b_compare, ("is", 2): lambda e, a, b: e.unify(a, evaluate(b)),
    ("=:=", 2): num_cmp(lambda x, y: x == y), ("=\\=", 2): num_cmp(lambda x, y: x != y), ("<", 2): num_cmp(lambda x, y: x < y), (">", 2): num_cmp(lambda x, y: x > y),
    ("=<", 2): num_cmp(lambda x, y: x <= y), (">=", 2): num_cmp(lambda x, y: x >= y),
    ("var", 1): lambda e, a: type(deref(a)) is Var, ("nonvar", 1): lambda e, a: type(deref(a)) is not Var, ("atom", 1): lambda e, a: type(deref(a)) is Atom,
    ("integer", 1): lambda e, a: type(deref(a)) is int, ("float", 1): lambda e, a: type(deref(a)) is float, ("number", 1): lambda e, a: type(deref(a)) in (int, float),
    ("atomic", 1): lambda e, a: type(deref(a)) in (int, float, Atom), ("compound", 1): lambda e, a: type(deref(a)) is Struct, ("callable", 1): lambda e, a: callable_(deref(a)),
    ("functor", 3): b_functor, ("arg", 3): b_arg, ("=..", 2): b_univ, ("copy_term", 2): lambda e, a, b: e.unify(copy(a, {}), b),
    ("sort", 2): b_sort(True), ("msort", 2): b_sort(False), ("throw", 1): b_throw, ("assertz", 1): lambda e, c: e.add(c) is None, ("asserta", 1): lambda e, c: e.add(c, True) is None,
    ("length", 2): b_length, ("emit", 1): b_emit, ("term_variables", 2): lambda e, a, b: e.unify(b, mklist(variables(a, []))),
}
NONDET = {("between", 3): n_between, ("clause", 2): n_clause, ("retract", 1): n_retract}
PRELUDE = """member(X,[X|_]). ':-'(member(X,[_|T]),member(X,T)). append([],L,L). ':-'(append([H|T],L,[H|R]),append(T,L,R)).
':-'(once(G),','(call(G),'!')). ':-'(forall(C,A),'\\\\+'(','(call(C),'\\\\+'(call(A))))). """

def run_case(clauses, goals, limit=12):
    """Return one text line per goal: solutions, log and outcome."""
    e = Engine()
    r = Reader(PRELUDE)
    while r.i < len(r.t):
        e.add(r.clause())
    for c in clauses:
        e.add(c)
    out = []
    for g in goals:
        e.log = []
        vs = variables(g, [])
        sols, status = [], "end"
        try:
            for _ in e.solutions(Struct("call", (g,)), limit):
                sols.append(show(mklist(vs), {}))
                if len(sols) == limit: status = "more"
        except PrologError as x:
            b = deref(x.ball)
            if type(b) is Struct and b.name == "error" and len(b.args) == 2: status = "error " + show(b.args[0], {})
            else: status = "ball " + show(b, {})
        e.choices = []
        e.undo(0)
        out.append("%s | %s | %s" % (";".join(sols), ",".join(e.log), status))
    return out

def main():
    sys.setrecursionlimit(100000)
    kept = open(sys.argv[2], "w") if len(sys.argv) > 2 else None
    for text in open(sys.argv[1]):
        c = Reader(text).clause()
        cid, cl, gl = c.args
        try:
            lines = run_case(to_list(cl), to_list(gl))
        except Excluded:
            continue
        if kept: kept.write(text)
        for i, line in enumerate(lines):
            print("%s.%d %s" % (cid, i, line))
if __name__ == "__main__":
    main()
