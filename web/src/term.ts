// Terms, unification helpers, standard order and the writer.
export class Var {
  ref: Term | null = null;
  readonly id: number;
  name: string;
  static count = 0;
  constructor(name = "") { this.id = ++Var.count; this.name = name; }
}
export class Atom {
  static readonly table = new Map<string, Atom>();
  readonly name: string;
  private constructor(name: string) { this.name = name; }
  static of(name: string): Atom {
    let a = Atom.table.get(name);
    if (!a) { a = new Atom(name); Atom.table.set(name, a); }
    return a;
  }
}
export class Flt { readonly v: number; constructor(v: number) { this.v = v; } }
export class Str {
  readonly name: string;
  readonly args: readonly Term[];
  constructor(name: string, args: readonly Term[]) { this.name = name; this.args = args; }
}
export type Term = Var | Atom | bigint | Flt | Str;

export const NIL = Atom.of("[]");
export const TRUE = Atom.of("true");
export function deref(t: Term): Term {
  while (t instanceof Var && t.ref !== null) t = t.ref;
  return t;
}
export function list(xs: readonly Term[], tail: Term = NIL): Term {
  for (let i = xs.length - 1; i >= 0; i--) tail = new Str(".", [xs[i]!, tail]);
  return tail;
}
export function str(name: string, ...args: Term[]): Str { return new Str(name, args); }
export type Cons = Str & { readonly name: "." };
export function isCons(t: Term): t is Cons { return t instanceof Str && t.name === "." && t.args.length === 2; }
export function isCallable(t: Term): t is Atom | Str { return t instanceof Atom || t instanceof Str; }
export function isAtomic(t: Term): boolean { return t instanceof Atom || typeof t === "bigint" || t instanceof Flt; }

export class PrologError extends Error {
  readonly ball: Term;
  constructor(ball: Term) { super("prolog error"); this.ball = ball; }
}
export function err(formal: Term): PrologError { return new PrologError(str("error", formal, new Var())); }
export function typeError(type: string, culprit: Term): PrologError { return err(str("type_error", Atom.of(type), culprit)); }
export function domainError(d: string, culprit: Term): PrologError { return err(str("domain_error", Atom.of(d), culprit)); }
export function instError(): PrologError { return err(Atom.of("instantiation_error")); }

function rank(t: Term): number {
  return t instanceof Var ? 0 : t instanceof Flt ? 1 : typeof t === "bigint" ? 2 : t instanceof Atom ? 3 : 4;
}
const enc = new TextEncoder();
function cmpText(a: string, b: string): number {
  if (a === b) return 0;
  const x = enc.encode(a), y = enc.encode(b), n = Math.min(x.length, y.length);
  for (let i = 0; i < n; i++) if (x[i] !== y[i]) return x[i]! < y[i]! ? -1 : 1;
  return x.length < y.length ? -1 : x.length > y.length ? 1 : 0;
}
export function compare(a: Term, b: Term): number {
  const st: Term[] = [b, a];
  while (st.length) {
    const p = deref(st.pop()!), q = deref(st.pop()!);
    if (p === q) continue;
    const x = rank(p), y = rank(q);
    if (x !== y) return x < y ? -1 : 1;
    if (p instanceof Var) return p.id < (q as Var).id ? -1 : 1;
    if (p instanceof Flt) { const w = (q as Flt).v; if (p.v !== w) return p.v < w ? -1 : 1; continue; }
    if (typeof p === "bigint") { if (p !== q) return p < (q as bigint) ? -1 : 1; continue; }
    if (p instanceof Atom) { const c = cmpText(p.name, (q as Atom).name); if (c) return c; continue; }
    const r = q as Str;
    if (p.args.length !== r.args.length) return p.args.length < r.args.length ? -1 : 1;
    const c = cmpText(p.name, r.name);
    if (c) return c;
    for (let i = p.args.length - 1; i >= 0; i--) st.push(r.args[i]!, p.args[i]!);
  }
  return 0;
}
export function copy(t: Term, m: Map<Var, Var>): Term {
  t = deref(t);
  if (t instanceof Var) {
    let v = m.get(t);
    if (!v) { v = new Var(t.name); m.set(t, v); }
    return v;
  }
  if (!(t instanceof Str)) return t;
  if (!isCons(t)) return new Str(t.name, t.args.map((a) => copy(a, m)));
  const items: Term[] = [];
  let u: Term = t;
  while (isCons(u)) { items.push(copy(u.args[0]!, m)); u = deref(u.args[1]!); }
  return list(items, copy(u, m));
}
export function variables(t: Term, acc: Var[] = []): Var[] {
  const st: Term[] = [t];
  while (st.length) {
    const u = deref(st.pop()!);
    if (u instanceof Var) { if (!acc.includes(u)) acc.push(u); }
    else if (u instanceof Str) for (let i = u.args.length - 1; i >= 0; i--) st.push(u.args[i]!);
  }
  return acc;
}
export function variant(a: Term, b: Term, m1 = new Map<Var, Var>(), m2 = new Map<Var, Var>()): boolean {
  a = deref(a); b = deref(b);
  if (a instanceof Var && b instanceof Var) {
    const x = m1.get(a), y = m2.get(b);
    if (x === undefined && y === undefined) { m1.set(a, b); m2.set(b, a); return true; }
    return x === b && y === a;
  }
  if (a instanceof Str && b instanceof Str) {
    const q = b;
    return a.name === q.name && a.args.length === q.args.length && a.args.every((x, i) => variant(x, q.args[i]!, m1, m2));
  }
  return a instanceof Flt && b instanceof Flt ? a.v === b.v : a === b;
}

// ---- operators ----
export type OpType = "xfx" | "xfy" | "yfx" | "fy" | "fx" | "xf" | "yf";
export interface Op { pri: number; type: OpType }
export class Ops {
  readonly prefix = new Map<string, Op>();
  readonly infix = new Map<string, Op>();
  readonly postfix = new Map<string, Op>();
  constructor() {
    const table: [number, OpType, string][] = [
      [1200, "xfx", ":- -->"], [1200, "fx", ":- ?-"], [1100, "xfy", "; |"], [1050, "xfy", "-> *->"], [1000, "xfy", ","], [900, "fy", "\\+"],
      [700, "xfx", "= \\= == \\== @< @> @=< @>= =.. is =:= =\\= < > =< >="], [600, "xfy", ":"], [500, "yfx", "+ - /\\ \\/ xor"],
      [400, "yfx", "* / // rem mod div << >>"], [200, "xfx", "**"], [200, "xfy", "^"], [200, "fy", "- + \\"], [1150, "fx", "dynamic discontiguous"]];
    for (const [p, t, names] of table) for (const n of names.split(" ")) this.add(p, t, n);
  }
  add(pri: number, type: OpType, name: string): void {
    const m = type === "fy" || type === "fx" ? this.prefix : type === "xf" || type === "yf" ? this.postfix : this.infix;
    if (pri === 0) m.delete(name); else m.set(name, { pri, type });
  }
  isOp(n: string): boolean { return this.prefix.has(n) || this.infix.has(n) || this.postfix.has(n); }
}
export const OPS = new Ops();

// ---- writer ----
const SYM = /^[+\-*/\\^<>=~:.?@#&$]+$/;
export function quoteAtom(n: string): string {
  if (/^[a-z][A-Za-z0-9_]*$/.test(n) || (SYM.test(n) && n !== "." && !n.startsWith("/*")) || n === "[]" || n === "{}" || n === "!" || n === ";") return n;
  return "'" + n.replace(/[\\']/g, "\\$&").replace(/\n/g, "\\n").replace(/\t/g, "\\t") + "'";
}
export function fmtFloat(x: number): string {
  if (!Number.isFinite(x)) return Number.isNaN(x) ? "nan" : x < 0 ? "-inf" : "inf";
  if (Object.is(x, -0)) return "-0.0";
  const [m, e] = x.toExponential().split("e") as [string, string];
  const ex = Number(e);
  if (ex >= -4 && ex < 15) { const s = x.toFixed(Math.max(0, m.replace(/[-.]/g, "").length - 1 - ex)); return s.includes(".") ? s : s + ".0"; }
  return `${m.includes(".") ? m : m + ".0"}e${ex < 0 ? "-" : "+"}${String(Math.abs(ex)).padStart(2, "0")}`;
}
export interface WriteOptions { quoted: boolean; ignoreOps: boolean; names?: Map<Var, string>; anon?: boolean; max?: number }
export function write(t: Term, o: WriteOptions): string {
  let out = "", count = 0;
  const put = (s: string): void => {
    const l = out.slice(-1), f = s.charAt(0);
    if (l && ((/\w/.test(l) && /\w/.test(f)) || (SYM.test(l) && SYM.test(f)))) out += " ";
    out += s;
  };
  const name = (v: Var): string => {
    const given = o.names?.get(v);
    if (given !== undefined) return given;
    if (o.names && o.anon) { const n = `_${o.names.size}`; o.names.set(v, n); return n; }
    return v.name ? `${v.name}${v.id % 1000}` : `_G${v.id}`;
  };
  const atom = (n: string): string => (o.quoted ? quoteAtom(n) : n);
  const go = (u: Term, prec: number, operand: boolean): void => {
    u = deref(u);
    if (o.max !== undefined && ++count > o.max) { put("..."); return; }
    if (u instanceof Var) { put(name(u)); return; }
    if (typeof u === "bigint") { put(u.toString()); return; }
    if (u instanceof Flt) { put(fmtFloat(u.v)); return; }
    if (u instanceof Atom) {
      if (operand && OPS.isOp(u.name)) { out += /\w$/.test(out) ? " (" : "("; out += atom(u.name) + ")"; } else put(atom(u.name));
      return;
    }
    if (isCons(u)) {
      put("[");
      go(u.args[0]!, 999, false);
      let r = deref(u.args[1]!);
      while (isCons(r)) { out += ","; go(r.args[0]!, 999, false); r = deref(r.args[1]!); if (o.max !== undefined && count > o.max) break; }
      if (r !== NIL) { out += "|"; go(r, 999, false); }
      out += "]";
      return;
    }
    const n = u.name, a = u.args;
    if (!o.ignoreOps) {
      if (n === "{}" && a.length === 1) { put("{"); go(a[0]!, 1200, false); out += "}"; return; }
      const inf = OPS.infix.get(n);
      if (a.length === 2 && inf) {
        const lp = inf.type === "yfx" ? inf.pri : inf.pri - 1, rp = inf.type === "xfy" ? inf.pri : inf.pri - 1, paren = inf.pri > prec;
        if (paren) out += /\w$/.test(out) ? " (" : "(";
        go(a[0]!, lp, true);
        if (n === ",") out += ", ";
        else if (/^\w/.test(n) || ["->", ":-", "-->", "*->", "=", "=..", "==", "\\=", "\\==", "<", ">", "=<", ">=", "=:=", "=\\=", ";"].includes(n)) out += ` ${n} `;
        else put(atom(n));
        go(a[1]!, rp, true);
        if (paren) out += ")";
        return;
      }
      const pre = OPS.prefix.get(n);
      if (a.length === 1 && pre) {
        const ap = pre.type === "fy" ? pre.pri : pre.pri - 1, paren = pre.pri > prec;
        if (paren) out += /\w$/.test(out) ? " (" : "(";
        put(atom(n));
        const x = deref(a[0]!);
        if (typeof x === "bigint" || x instanceof Flt || /\w$/.test(n) || x instanceof Str) out += " ";
        go(x, ap, true);
        if (paren) out += ")";
        return;
      }
    }
    put(atom(n));
    out += "(";
    a.forEach((x, i) => { if (i) out += ","; go(x, 999, false); });
    out += ")";
  };
  go(t, 1200, false);
  return out;
}
