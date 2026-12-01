// Deterministic and nondeterministic builtin predicates of the page interpreter.
import { Atom, Flt, NIL, PrologError, Str, TRUE, Var, compare, copy, deref, domainError, err, instError, isAtomic, isCallable, isCons, list, str, typeError, variables, write, type Term } from "./term.ts";
import { partial, sortUnique, type Machine } from "./machine.ts";

type Det = (m: Machine, a: readonly Term[]) => boolean;
type Nondet = (m: Machine, a: readonly Term[]) => Generator<true, void>;
export const BUILTINS = new Map<string, Det>();
export const NONDET = new Map<string, Nondet>();

function evalError(w: string): PrologError { return err(str("evaluation_error", Atom.of(w))); }
function float(x: number): Flt {
  if (Number.isNaN(x)) throw evalError("undefined");
  if (!Number.isFinite(x)) throw evalError("float_overflow");
  return new Flt(x);
}
const num = (x: bigint | Flt): number => (typeof x === "bigint" ? Number(x) : x.v);
function int(x: bigint | Flt): bigint { if (typeof x !== "bigint") throw typeError("integer", x); return x; }
function cmpNum(x: bigint | Flt, y: bigint | Flt): number {
  if (typeof x === "bigint" && typeof y === "bigint") return x < y ? -1 : x > y ? 1 : 0;
  if (x instanceof Flt && y instanceof Flt) return x.v < y.v ? -1 : x.v > y.v ? 1 : 0;
  // JavaScript compares bigint with number exactly
  const p = typeof x === "bigint" ? x : x.v, q = typeof y === "bigint" ? y : y.v;
  return p < q ? -1 : p > q ? 1 : 0;
}
const floorDiv = (x: bigint, y: bigint): bigint => { const q = x / y; return x % y !== 0n && x < 0n !== y < 0n ? q - 1n : q; };
function nonzero(y: bigint): bigint { if (y === 0n) throw evalError("zero_divisor"); return y; }
export function evaluate(t: Term): bigint | Flt {
  t = deref(t);
  if (t instanceof Var) throw instError();
  if (typeof t === "bigint" || t instanceof Flt) return t;
  if (t instanceof Atom) {
    if (t.name === "pi") return new Flt(Math.PI);
    if (t.name === "e") return new Flt(Math.E);
    throw typeError("evaluable", str("/", t, 0n));
  }
  const n = t.name, k = t.args.length;
  if (n === "." && k === 2 && deref(t.args[1]!) === NIL) return evaluate(t.args[0]!);
  if (k === 1) {
    const f1 = ["-", "+", "abs", "sign", "\\", "sqrt", "float", "truncate", "floor", "ceiling", "round", "integer"];
    if (!f1.includes(n)) throw typeError("evaluable", str("/", Atom.of(n), 1n));
    const x = evaluate(t.args[0]!);
    switch (n) {
      case "-": return typeof x === "bigint" ? -x : new Flt(-x.v);
      case "+": return x;
      case "abs": return typeof x === "bigint" ? (x < 0n ? -x : x) : new Flt(Math.abs(x.v));
      case "sign": return typeof x === "bigint" ? (x > 0n ? 1n : x < 0n ? -1n : 0n) : new Flt(Math.sign(x.v));
      case "\\": return ~int(x);
      case "sqrt": if (num(x) < 0) throw evalError("undefined"); return float(Math.sqrt(num(x)));
      case "float": return float(num(x));
      default: {
        if (typeof x === "bigint") return x;
        const r = n === "truncate" ? Math.trunc(x.v) : n === "floor" ? Math.floor(x.v) : n === "ceiling" ? Math.ceil(x.v) : Math.sign(x.v) * Math.round(Math.abs(x.v));
        return BigInt(r);
      }
    }
  }
  if (k === 2 && ["+", "-", "*", "/", "//", "mod", "rem", "div", "min", "max", "/\\", "\\/", "xor", ">>", "<<", "gcd", "**", "^"].includes(n)) {
    const x = evaluate(t.args[0]!), y = evaluate(t.args[1]!);
    if (typeof x === "bigint" && typeof y === "bigint") {
      switch (n) { case "+": return x + y; case "-": return x - y; case "*": return x * y; default: break; }
    }
    switch (n) {
      case "+": return float(num(x) + num(y));
      case "-": return float(num(x) - num(y));
      case "*": return float(num(x) * num(y));
      case "/": if (num(y) === 0) throw evalError(typeof y !== "bigint" && num(x) === 0 ? "undefined" : "zero_divisor"); return float(num(x) / num(y));
      case "min": return cmpNum(x, y) <= 0 ? x : y;
      case "max": return cmpNum(x, y) >= 0 ? x : y;
      case "**": return float(num(x) ** num(y));
      case "^":
        if (typeof x === "bigint" && typeof y === "bigint") {
          if (y >= 0n) { if (y > 100000n) throw err(str("resource_error", Atom.of("memory"))); return x ** y; }
          if (x === 1n) return 1n;
          if (x === -1n) return y % 2n === 0n ? 1n : -1n;
          throw typeError("float", x);
        }
        return float(num(x) ** num(y));
      default: break;
    }
    const p = int(x), q = int(y);
    switch (n) {
      case "//": return p / nonzero(q);
      case "rem": return p % nonzero(q);
      case "div": return floorDiv(p, nonzero(q));
      case "mod": return p - nonzero(q) * floorDiv(p, q);
      case "/\\": return p & q;
      case "\\/": return p | q;
      case "xor": return p ^ q;
      case "gcd": { let u = p < 0n ? -p : p, v = q < 0n ? -q : q; while (v) [u, v] = [v, u % v]; return u; }
      case ">>": return q >= 0n ? p >> q : p << -q;
      default: return q >= 0n ? p << q : p >> -q;
    }
  }
  throw typeError("evaluable", str("/", Atom.of(n), BigInt(k)));
}
export function listOf(t: Term): Term[] {
  const out: Term[] = [];
  let u = deref(t);
  while (isCons(u)) { out.push(u.args[0]!); u = deref(u.args[1]!); }
  if (u instanceof Var) throw instError();
  if (u !== NIL) throw typeError("list", t);
  return out;
}
const det = (k: string, f: Det): void => { BUILTINS.set(k, f); };
const at = (a: readonly Term[], i: number): Term => deref(a[i]!);
const ONE: [string, (t: Term) => boolean][] = [
  ["var", (t) => t instanceof Var], ["nonvar", (t) => !(t instanceof Var)], ["atom", (t) => t instanceof Atom], ["integer", (t) => typeof t === "bigint"], ["float", (t) => t instanceof Flt],
  ["number", (t) => typeof t === "bigint" || t instanceof Flt], ["atomic", isAtomic], ["compound", (t) => t instanceof Str], ["callable", isCallable], ["ground", (t) => variables(t).length === 0],
  ["is_list", (t) => { let u = t; while (isCons(u)) u = deref(u.args[1]!); return u === NIL; }]];
for (const [n, f] of ONE) det(`${n}/1`, (_, a) => f(at(a, 0)));
const CMP: [string, (c: number) => boolean][] = [["==", (c) => c === 0], ["\\==", (c) => c !== 0], ["@<", (c) => c < 0], ["@>", (c) => c > 0], ["@=<", (c) => c <= 0], ["@>=", (c) => c >= 0]];
for (const [n, f] of CMP) det(`${n}/2`, (_, a) => f(compare(a[0]!, a[1]!)));
const ARI: [string, (c: number) => boolean][] = [["=:=", (c) => c === 0], ["=\\=", (c) => c !== 0], ["<", (c) => c < 0], [">", (c) => c > 0], ["=<", (c) => c <= 0], [">=", (c) => c >= 0]];
for (const [n, f] of ARI) det(`${n}/2`, (_, a) => { const x = evaluate(a[0]!); return f(cmpNum(x, evaluate(a[1]!))); });
det("=/2", (m, a) => m.unify(a[0]!, a[1]!));
det("\\=/2", (m, a) => { const n = m.trail.length, r = m.unify(a[0]!, a[1]!); m.undo(n); return !r; });
det("is/2", (m, a) => m.unify(a[0]!, evaluate(a[1]!)));
det("compare/3", (m, a) => {
  const o = at(a, 0);
  if (!(o instanceof Var)) { if (!(o instanceof Atom)) throw typeError("atom", o); if (!"<=>".includes(o.name)) throw domainError("order", o); }
  return m.unify(o, Atom.of("<=>"[compare(a[1]!, a[2]!) + 1]!));
});
det("functor/3", (m, a) => {
  const t = at(a, 0), n = at(a, 1), k = at(a, 2);
  if (t instanceof Str) return m.unify(n, Atom.of(t.name)) && m.unify(k, BigInt(t.args.length));
  if (!(t instanceof Var)) return m.unify(n, t) && m.unify(k, 0n);
  if (n instanceof Var || k instanceof Var) throw instError();
  if (typeof k !== "bigint") throw typeError("integer", k);
  if (n instanceof Str) throw typeError("atomic", n);
  if (k < 0n) throw domainError("not_less_than_zero", k);
  if (k === 0n) return m.unify(t, n);
  if (!(n instanceof Atom)) throw typeError("atom", n);
  return m.unify(t, new Str(n.name, Array.from({ length: Number(k) }, () => new Var())));
});
det("arg/3", (m, a) => {
  const n = at(a, 0), t = at(a, 1);
  if (n instanceof Var || t instanceof Var) throw instError();
  if (typeof n !== "bigint") throw typeError("integer", n);
  if (!(t instanceof Str)) throw typeError("compound", t);
  if (n < 0n) throw domainError("not_less_than_zero", n);
  const x = t.args[Number(n) - 1];
  return x !== undefined && m.unify(a[2]!, x);
});
det("=../2", (m, a) => {
  const t = at(a, 0);
  if (t instanceof Str) return m.unify(a[1]!, list([Atom.of(t.name), ...t.args]));
  if (!(t instanceof Var)) return m.unify(a[1]!, list([t]));
  if (at(a, 1) instanceof Var) throw instError();
  const xs = listOf(a[1]!);
  if (!xs.length) throw domainError("non_empty_list", NIL);
  const h = deref(xs[0]!);
  if (h instanceof Var) throw instError();
  if (h instanceof Str) throw typeError("atomic", h);
  if (xs.length === 1) return m.unify(t, h);
  if (!(h instanceof Atom)) throw typeError("atom", h);
  return m.unify(t, new Str(h.name, xs.slice(1)));
});
det("copy_term/2", (m, a) => m.unify(a[1]!, copy(a[0]!, new Map())));
det("term_variables/2", (m, a) => m.unify(a[1]!, list(variables(a[0]!))));
det("sort/2", (m, a) => { const xs = listOf(a[0]!); partial(a[1]!); return m.unify(a[1]!, list(sortUnique(xs))); });
det("msort/2", (m, a) => m.unify(a[1]!, list(listOf(a[0]!).map((x, i) => ({ x, i })).sort((p, q) => compare(p.x, q.x) || p.i - q.i).map((p) => p.x))));
det("throw/1", (_, a) => { const b = at(a, 0); if (b instanceof Var) throw instError(); throw new PrologError(copy(b, new Map())); });
det("assertz/1", (m, a) => { m.program.add(a[0]!); return true; });
det("asserta/1", (m, a) => { m.program.add(a[0]!, true); return true; });
det("length/2", (m, a) => {
  const n = at(a, 1);
  let u = at(a, 0), k = 0n;
  while (isCons(u)) { k++; u = deref(u.args[1]!); }
  if (!(n instanceof Var) && typeof n !== "bigint") throw typeError("integer", n);
  if (u === NIL) return m.unify(n, k);
  if (!(u instanceof Var)) throw typeError("list", a[0]!);
  if (typeof n !== "bigint") throw instError();
  return n >= k && m.unify(u, list(Array.from({ length: Number(n - k) }, () => new Var())));
});
det("emit/1", (m, a) => { m.program.log.push(write(a[0]!, { quoted: true, ignoreOps: true, names: new Map(), anon: true })); return true; });
det("write/1", (m, a) => { m.program.output += write(a[0]!, { quoted: false, ignoreOps: false }); return true; });
det("print/1", (m, a) => { m.program.output += write(a[0]!, { quoted: true, ignoreOps: false }); return true; });
det("writeq/1", (m, a) => { m.program.output += write(a[0]!, { quoted: true, ignoreOps: false }); return true; });
det("nl/0", (m) => { m.program.output += "\n"; return true; });
det("atom_codes/2", (m, a) => {
  const t = at(a, 0);
  if (!(t instanceof Var)) { if (!(t instanceof Atom)) throw typeError("atom", t); return m.unify(a[1]!, list([...t.name].map((c) => BigInt(c.codePointAt(0)!)))); }
  return m.unify(t, Atom.of(listOf(a[1]!).map((c) => { const d = deref(c); if (d instanceof Var) throw instError(); if (typeof d !== "bigint") throw typeError("integer", d); return String.fromCodePoint(Number(d)); }).join("")));
});
det("atom_length/2", (m, a) => { const t = at(a, 0); if (t instanceof Var) throw instError(); if (!(t instanceof Atom)) throw typeError("atom", t); return m.unify(a[1]!, BigInt([...t.name].length)); });

NONDET.set("between/3", function* (m, a) {
  const l = at(a, 0), h = at(a, 1), x = at(a, 2);
  if (l instanceof Var || h instanceof Var) throw instError();
  if (typeof l !== "bigint") throw typeError("integer", l);
  if (typeof h !== "bigint") throw typeError("integer", h);
  if (!(x instanceof Var) && typeof x !== "bigint") throw typeError("integer", x);
  for (let i = l; i <= h; i++) { const n = m.trail.length; if (m.unify(x, i)) yield true; m.undo(n); }
});
function clausesOf(m: Machine, h: Term): readonly { head: Term; body: Term; erased: boolean }[] {
  if (h instanceof Var) throw instError();
  if (!isCallable(h)) throw typeError("callable", h);
  return (m.program.preds.get(h instanceof Str ? `${h.name}/${h.args.length}` : `${h.name}/0`) ?? []).filter((c) => !c.erased);
}
NONDET.set("clause/2", function* (m, a) {
  for (const c of clausesOf(m, at(a, 0))) {
    const n = m.trail.length, mp = new Map<Var, Var>();
    if (m.unify(copy(c.head, mp), a[0]!) && m.unify(copy(c.body, mp), a[1]!)) yield true;
    m.undo(n);
  }
});
NONDET.set("retract/1", function* (m, a) {
  let h = at(a, 0), b: Term = TRUE;
  if (h instanceof Str && h.name === ":-" && h.args.length === 2) { b = h.args[1]!; h = deref(h.args[0]!); }
  for (const c of clausesOf(m, h)) {
    if (c.erased) continue;
    const n = m.trail.length, mp = new Map<Var, Var>();
    if (m.unify(copy(c.head, mp), h) && m.unify(copy(c.body, mp), b)) {
      c.erased = true;
      const k = h instanceof Str ? `${h.name}/${h.args.length}` : `${(h as Atom).name}/0`;
      m.program.preds.set(k, (m.program.preds.get(k) ?? []).filter((x) => !x.erased));
      yield true;
    }
    m.undo(n);
  }
});

export const PRELUDE = `member(X, [X|_]).
member(X, [_|T]) :- member(X, T).
append([], L, L).
append([H|T], L, [H|R]) :- append(T, L, R).
select(X, [X|T], T).
select(X, [H|T], [H|R]) :- select(X, T, R).
reverse(L, R) :- rev_(L, [], R).
rev_([], R, R).
rev_([X|Xs], A, R) :- rev_(Xs, [X|A], R).
once(G) :- call(G), !.
forall(C, A) :- \\+ (call(C), \\+ call(A)).
not(G) :- \\+ call(G).
`;
