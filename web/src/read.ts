// Tokeniser and operator precedence reader.
import { Atom, Flt, NIL, OPS, Str, Var, list, type Term } from "./term.ts";

export class SyntaxFault extends Error {
  readonly pos: number;
  constructor(msg: string, pos: number) { super(msg); this.pos = pos; }
}
type Kind = "atom" | "qatom" | "var" | "num" | "str" | "punct" | "open" | "end" | "eof";
interface Tok { k: Kind; s: string; n?: Term; layout: boolean; pos: number; end: number }
const SYMCH = "+-*/\\^<>=~:.?@#&$";
const ESC: Record<string, string> = { n: "\n", t: "\t", r: "\r", a: "\x07", b: "\b", f: "\f", v: "\v", e: "\x1b", "\\": "\\", "'": "'", '"': '"', "`": "`" };

export class Reader {
  private readonly src: string;
  private i = 0;
  private tok: Tok;
  vars = new Map<string, Var>();
  constructor(src: string) { this.src = src; this.tok = this.lex(); }

  /** Next clause or query, or null at the end of the text. */
  next(): Term | null {
    this.vars = new Map();
    if (this.tok.k === "eof") return null;
    const t = this.parse(1200)[0];
    if (this.tok.k !== "end") throw this.fault((this.tok.k as Kind) === "eof" ? "missing full stop" : "operator expected");
    this.tok = this.lex();
    return t;
  }
  get position(): number { return this.tok.pos; }
  private fault(m: string): SyntaxFault { return new SyntaxFault(m, this.tok.pos); }
  private lex(): Tok {
    const s = this.src, start = this.i;
    for (;;) {
      const c = s[this.i];
      if (c === undefined) break;
      if (/\s/.test(c)) this.i++;
      else if (c === "%") { while (this.i < s.length && s[this.i] !== "\n") this.i++; }
      else if (c === "/" && s[this.i + 1] === "*") { const e = s.indexOf("*/", this.i + 2); if (e < 0) throw new SyntaxFault("unclosed comment", this.i); this.i = e + 2; }
      else break;
    }
    const layout = this.i > start, pos = this.i;
    const mk = (k: Kind, v: string, n?: Term): Tok => ({ k, s: v, layout, pos, end: this.i, ...(n === undefined ? {} : { n }) });
    const c = s[this.i];
    if (c === undefined) return mk("eof", "");
    const rest = s.slice(this.i, this.i + 400);
    let m: RegExpExecArray | null;
    if (/\d/.test(c)) {
      if ((m = /^0'(?:\\(.)|''|([^\\']))/.exec(rest))) { this.i += m[0].length; const ch = m[1] !== undefined ? ESC[m[1]] ?? m[1] : m[2] ?? "'"; return mk("num", "", BigInt(ch.codePointAt(0)!)); }
      if ((m = /^(0x[0-9a-fA-F]+|0o[0-7]+|0b[01]+)/.exec(rest))) { this.i += m[0].length; return mk("num", "", BigInt(m[0])); }
      m = /^\d+(\.\d+([eE][+-]?\d+)?)?/.exec(s.slice(this.i))!;
      this.i += m[0].length;
      return mk("num", "", m[1] !== undefined ? new Flt(Number(m[0])) : BigInt(m[0]));
    }
    if ((m = /^[A-Z_]\w*/.exec(rest))) { this.i += m[0].length; return mk("var", m[0]); }
    if ((m = /^[a-z]\w*/.exec(rest))) { this.i += m[0].length; return mk("atom", m[0]); }
    if (c === "'" || c === '"' || c === "`") {
      let v = "";
      for (this.i++; ;) {
        const d = s[this.i++];
        if (d === undefined || d === "\n") throw new SyntaxFault("unclosed quote", pos);
        if (d === c) { if (s[this.i] === c) { v += c; this.i++; continue; } break; }
        if (d !== "\\") { v += d; continue; }
        const e = s[this.i++]!;
        if (e === "\n") continue;
        if (e === "x") { const h = /^([0-9a-fA-F]+)\\/.exec(s.slice(this.i)); if (!h) throw new SyntaxFault("bad escape", this.i); v += String.fromCodePoint(parseInt(h[1]!, 16)); this.i += h[0].length; continue; }
        const r = ESC[e];
        if (r === undefined) throw new SyntaxFault("bad escape", this.i);
        v += r;
      }
      return mk(c === "'" ? "qatom" : "str", v);
    }
    this.i++;
    if (c === "(") return mk(layout || pos === 0 ? "punct" : "open", "(");
    if (")]}{[,|".includes(c)) return mk("punct", c);
    if (c === "!" || c === ";") return mk("atom", c);
    if (SYMCH.includes(c)) {
      if (c === "." && (s[this.i] === undefined || /[\s%]/.test(s[this.i]!))) return mk("end", ".");
      while (this.i < s.length && SYMCH.includes(s[this.i]!)) this.i++;
      return mk("atom", s.slice(pos, this.i));
    }
    throw new SyntaxFault(`illegal character ${c}`, pos);
  }
  private shift(): Tok { const t = this.tok; this.tok = this.lex(); return t; }
  private is(p: string): boolean { return (this.tok.k === "punct" || (this.tok.k === "open" && p === "(")) && this.tok.s === p; }
  private expect(p: string): void { if (!this.is(p)) throw this.fault(`expected ${p}`); this.shift(); }
  private terminator(): boolean { return this.tok.k === "end" || this.tok.k === "eof" || (this.tok.k === "punct" && ")]},|".includes(this.tok.s)); }
  private args(): Term[] {
    const a = [this.parse(999)[0]];
    while (this.is(",")) { this.shift(); a.push(this.parse(999)[0]); }
    this.expect(")");
    return a;
  }
  private atomTerm(n: string, quoted: boolean, max: number): [Term, number] {
    if (this.tok.k === "open") { this.shift(); return [new Str(n, this.args()), 0]; }
    if (n === "-" && !quoted && this.tok.k === "num" && !this.tok.layout) { const v = this.shift().n!; return [typeof v === "bigint" ? -v : new Flt(-(v as Flt).v), 0]; }
    const op = OPS.prefix.get(n);
    if (!op || this.terminator()) return [Atom.of(n), 0];
    if ((this.tok.k === "atom" || this.tok.k === "qatom") && (OPS.infix.has(this.tok.s) || OPS.postfix.has(this.tok.s)) && !OPS.prefix.has(this.tok.s) && this.src[this.tok.end] !== "(") return [Atom.of(n), 0];
    let pri = op.pri, am = op.type === "fy" ? pri : pri - 1;
    if (pri > max) { if (max >= 999) return [Atom.of(n), 0]; pri = max; am = Math.min(am, pri); }
    return [new Str(n, [this.parse(am)[0]]), pri];
  }
  private primary(max: number): [Term, number] {
    const t = this.shift();
    switch (t.k) {
      case "num": return [t.n!, 0];
      case "var": {
        if (t.s === "_") return [new Var("_"), 0];
        let v = this.vars.get(t.s);
        if (!v) { v = new Var(t.s); this.vars.set(t.s, v); }
        return [v, 0];
      }
      case "str": return [list([...t.s].map((c) => BigInt(c.codePointAt(0)!))), 0];
      case "atom": case "qatom": return this.atomTerm(t.s, t.k === "qatom", max);
      case "eof": case "end": throw new SyntaxFault("unexpected end of clause", t.pos);
      default: break;
    }
    if (t.s === "(") { const r = this.parse(1200)[0]; this.expect(")"); return [r, 0]; }
    if (t.s === "[") {
      if (this.is("]")) { this.shift(); return this.atomTerm("[]", false, max); }
      const xs = [this.parse(999)[0]];
      while (this.is(",")) { this.shift(); xs.push(this.parse(999)[0]); }
      let tail: Term = NIL;
      if (this.is("|")) { this.shift(); tail = this.parse(999)[0]; }
      this.expect("]");
      return [list(xs, tail), 0];
    }
    if (t.s === "{") {
      if (this.is("}")) { this.shift(); return this.atomTerm("{}", false, max); }
      const r = this.parse(1200)[0];
      this.expect("}");
      return [new Str("{}", [r]), 0];
    }
    throw new SyntaxFault("illegal start of term", t.pos);
  }
  private parse(max: number): [Term, number] {
    let [left, lp] = this.primary(max);
    for (;;) {
      const t = this.tok;
      if (!(t.k === "atom" || t.k === "qatom" || (t.k === "punct" && (t.s === "," || t.s === "|")))) break;
      const inf = OPS.infix.get(t.s);
      if (inf) {
        const la = inf.type === "yfx" ? inf.pri : inf.pri - 1, ra = inf.type === "xfy" ? inf.pri : inf.pri - 1;
        if (inf.pri <= max && lp <= la) { this.shift(); left = new Str(t.s, [left, this.parse(ra)[0]]); lp = inf.pri; continue; }
      }
      const post = OPS.postfix.get(t.s);
      if (post && post.pri <= max) { this.shift(); left = new Str(t.s, [left]); lp = post.pri; continue; }
      break;
    }
    return [left, lp];
  }
}
export function lineOf(src: string, pos: number): number { return src.slice(0, pos).split("\n").length; }
