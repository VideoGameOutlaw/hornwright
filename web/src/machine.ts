// The interpreter: a goal-stack machine that can be stepped one resolution at
// a time, reporting what it does as nodes of the search tree.
import { Atom, Flt, NIL, PrologError, Str, TRUE, Var, compare, copy, deref, domainError, err, instError, isCallable, isCons, list, str, typeError, variables, variant, write, type Term } from "./term.ts";
import { BUILTINS, NONDET } from "./builtins.ts";

export type State = "open" | "live" | "exit" | "failed" | "pruned" | "solution" | "error";
export interface TreeNode {
  id: number; parent: TreeNode | null; children: TreeNode[]; goal: string; rest: string; state: State;
  clause: string; bindings: [string, string][]; untried: number; note: string; depth: number;
}
export interface Clause { head: Term; body: Term; text: string; index: number; erased: boolean }
/** Pending goals: each carries the choice stack height a cut returns to. */
export interface Goals { goal: Term; cut: number; next: Goals | null }
interface Choice { kind: "clauses" | "goals" | "gen" | "catch" | "stop" | "dead" | "exit"; trail: number; goals: Goals | null; node: TreeNode | null; retry?: () => Goals | null | false; catcher?: Term; recovery?: Term; flag?: { on: boolean } }
export interface Observer { limit: number; changed(node: TreeNode): void }

const CONTROL: Record<string, number> = { ",": 2, ";": 2, "->": 2, "*->": 2, "\\+": 1 };
export function bodyOk(g: Term): boolean {
  g = deref(g);
  if (g instanceof Var) return true;
  if (!isCallable(g)) return false;
  return !(g instanceof Str && CONTROL[g.name] === g.args.length) || g.args.every(bodyOk);
}
export class Program {
  readonly preds = new Map<string, Clause[]>();
  output = "";
  log: string[] = [];
  add(t: Term, front = false): void {
    t = deref(t);
    let h: Term = t, b: Term = TRUE;
    if (t instanceof Str && t.name === ":-" && t.args.length === 2) { h = deref(t.args[0]!); b = deref(t.args[1]!); }
    if (h instanceof Var) throw instError();
    if (!isCallable(h)) throw typeError("callable", h);
    if (!bodyOk(b)) throw typeError("callable", b);
    const k = h instanceof Str ? `${h.name}/${h.args.length}` : `${h.name}/0`;
    if (BUILTINS.has(k) || NONDET.has(k) || CONTROL[h.name] === (h instanceof Str ? h.args.length : 0)) throw err(str("permission_error", Atom.of("modify"), Atom.of("static_procedure"), str("/", Atom.of(h.name), BigInt(h instanceof Str ? h.args.length : 0))));
    const m = new Map<Var, Var>(), head = copy(h, m), body = copy(b, m), old = this.preds.get(k) ?? [];
    const c: Clause = { head, body, text: write(body === TRUE ? head : str(":-", head, body), { quoted: true, ignoreOps: false, names: varNames(head, body) }), index: old.length + 1, erased: false };
    this.preds.set(k, front ? [c, ...old] : [...old, c]);
  }
}
function varNames(...ts: Term[]): Map<Var, string> {
  const m = new Map<Var, string>(), used = new Set<string>();
  for (const t of ts) for (const v of variables(t)) {
    if (m.has(v)) continue;
    let n = v.name || "_";
    if (n === "_" || used.has(n)) n = n === "_" ? `_${m.size}` : `${n}${m.size}`;
    used.add(n); m.set(v, n);
  }
  return m;
}

export class Machine {
  readonly program: Program;
  readonly obs: Observer | null;
  trail: Var[] = [];
  choices: Choice[] = [];
  root: TreeNode | null = null;
  node: TreeNode | null = null;
  steps = 0;
  maxSteps: number;
  private goals: Goals | null | false = false;
  private ids = 0;
  private names = new Map<Var, string>();
  private queryVars: Var[] = [];
  constructor(program: Program, obs: Observer | null = null, maxSteps = 2_000_000) { this.program = program; this.obs = obs; this.maxSteps = maxSteps; }

  start(query: Term): void {
    this.queryVars = variables(query);
    this.names = varNames(query);
    this.choices = [{ kind: "stop", trail: this.trail.length, goals: null, node: null }];
    this.goals = { goal: query, cut: 1, next: null };
    if (this.obs) { this.root = this.mkNode(null, this.goals, "query", []); this.node = this.root; }
  }
  /** One resolution step.  Returns what happened. */
  step(): "go" | "solution" | "end" {
    if (++this.steps > this.maxSteps) throw err(str("resource_error", Atom.of("steps")));
    try {
      if (this.goals === false) {
        const r = this.backtrack();
        if (r === null) return "end";
        this.goals = r.goals;
      }
      if (this.goals === null) { this.mark(this.node, "solution"); this.goals = false; return "solution"; }
      this.goals = this.resolve(this.goals);
      if (this.goals === false) this.mark(this.node, "failed");
    } catch (e) {
      if (!(e instanceof PrologError)) throw e;
      this.mark(this.node, "error", write(e.ball, { quoted: true, ignoreOps: false, max: 40 }));
      this.goals = this.handle(e);
    }
    return "go";
  }
  /** Run to the next solution. */
  next(): boolean {
    for (;;) { const r = this.step(); if (r !== "go") return r === "solution"; }
  }
  bind(v: Var, t: Term): void { v.ref = t; this.trail.push(v); }
  undo(n: number): void { while (this.trail.length > n) this.trail.pop()!.ref = null; }
  unify(a: Term, b: Term): boolean {
    const st: Term[] = [a, b];
    let n = 0;
    while (st.length) {
      if (++n > 5_000_000) throw err(str("resource_error", Atom.of("unification")));
      const y = deref(st.pop()!), x = deref(st.pop()!);
      if (x === y) continue;
      if (x instanceof Var) this.bind(x, y);
      else if (y instanceof Var) this.bind(y, x);
      else if (x instanceof Str && y instanceof Str) {
        if (x.name !== y.name || x.args.length !== y.args.length) return false;
        for (let i = x.args.length - 1; i >= 0; i--) st.push(x.args[i]!, y.args[i]!);
      } else if (!(x instanceof Flt && y instanceof Flt && Object.is(x.v, y.v))) return false;
    }
    return true;
  }
  /** All solutions of a goal, run in a nested machine over the same trail. */
  collect(template: Term, goal: Term): Term[] {
    const m = new Machine(this.program, null, this.maxSteps);
    m.trail = this.trail;
    m.steps = this.steps;
    const mark = this.trail.length, out: Term[] = [];
    m.start(str("call", goal));
    try { while (m.next()) out.push(copy(template, new Map())); } finally { this.steps = m.steps; this.undo(mark); }
    return out;
  }
  private handle(e: PrologError): Goals | null | false {
    const ball = copy(e.ball, new Map());
    for (;;) {
      const c = this.choices[this.choices.length - 1]!;
      if (c.kind === "stop") { this.goals = false; throw new PrologError(ball); }
      this.choices.pop();
      if (c.kind !== "catch" || !c.flag!.on) continue;
      this.undo(c.trail);
      const n = this.trail.length;
      if (this.unify(c.catcher!, ball)) { this.node = c.node; return { goal: str("call", c.recovery!), cut: 0, next: c.goals }; }
      this.undo(n);
    }
  }
  private backtrack(): { goals: Goals | null } | null {
    for (;;) {
      const c = this.choices[this.choices.length - 1]!;
      this.undo(c.trail);
      if (c.kind === "stop") return null;
      if (c.node) this.node = c.node;
      if (c.kind === "catch" || c.kind === "dead") { this.choices.pop(); continue; }
      if (c.kind === "exit") { this.choices.pop(); c.flag!.on = true; continue; }
      if (c.kind === "goals") { this.choices.pop(); if (c.node) { c.node.untried = Math.max(0, c.node.untried - 1); this.obs?.changed(c.node); } this.child(c.goals, "alternative", []); return { goals: c.goals }; }
      const r = c.retry!();
      if (r !== false) return { goals: r };
    }
  }
  private cutTo(h: number): void {
    for (let i = h; i < this.choices.length; i++) { const n = this.choices[i]!.node; if (n && n.untried > 0) { n.note = `cut removed ${n.untried} untried branch${n.untried > 1 ? "es" : ""}`; n.untried = 0; this.mark(n, n.state === "live" ? "exit" : n.state); this.prune(n); } }
    this.choices.length = h;
  }
  private prune(n: TreeNode): void {
    if (!this.obs || this.ids >= this.obs.limit) return;
    const p: TreeNode = { id: ++this.ids, parent: n, children: [], goal: "cut", rest: "", state: "pruned", clause: "never tried", bindings: [], untried: 0, note: n.note, depth: n.depth + 1 };
    n.children.push(p);
    this.obs.changed(p);
  }
  private resolve(g: Goals): Goals | null | false {
    const goal = deref(g.goal), { cut, next } = g;
    if (goal instanceof Var) throw instError();
    if (!isCallable(goal)) throw typeError("callable", goal);
    const name = goal.name, a: readonly Term[] = goal instanceof Str ? goal.args : [], n = a.length, key = `${name}/${n}`;
    switch (key) {
      case "true/0": return this.go(next);
      case "fail/0": case "false/0": return false;
      case "!/0": this.cutTo(cut); return this.go(next, "cut");
      case ",/2": return { goal: a[0]!, cut, next: { goal: a[1]!, cut, next } };
      case ";/2": {
        const l = deref(a[0]!), h = this.choices.length, alt: Goals = { goal: a[1]!, cut, next };
        if (this.node) this.node.untried++;
        const ch: Choice = { kind: "goals", trail: this.trail.length, goals: alt, node: this.node };
        this.choices.push(ch);
        if (l instanceof Str && l.name === "->" && l.args.length === 2) return { goal: l.args[0]!, cut: h + 1, next: { goal: new CutGoal(h), cut: 0, next: { goal: l.args[1]!, cut, next } } };
        if (l instanceof Str && l.name === "*->" && l.args.length === 2) return { goal: l.args[0]!, cut: h + 1, next: { goal: new SoftGoal(ch), cut: 0, next: { goal: l.args[1]!, cut, next } } };
        return this.child({ goal: a[0]!, cut, next }, "first branch", []);
      }
      case "->/2": return { goal: str(";", goal, Atom.of("fail")), cut, next };
      case "*->/2": return { goal: a[0]!, cut: this.choices.length, next: { goal: a[1]!, cut, next } };
      case "\\+/1": {
        const h = this.choices.length;
        if (this.node) this.node.untried++;
        this.choices.push({ kind: "goals", trail: this.trail.length, goals: next, node: this.node });
        return { goal: a[0]!, cut: h + 1, next: { goal: new CutGoal(h), cut: 0, next: { goal: new FailGoal(), cut: 0, next: null } } };
      }
      case "findall/3": { partial(a[2]!); const r = this.collect(a[0]!, a[1]!); return this.unify(a[2]!, list(r)) ? this.go(next, `${r.length} found`) : false; }
      case "bagof/3": case "setof/3": return this.bagof(name === "setof", a, next);
      case "catch/3": {
        const flag = { on: true };
        this.choices.push({ kind: "catch", trail: this.trail.length, goals: next, node: this.node, catcher: a[1]!, recovery: a[2]!, flag });
        return { goal: str("call", a[0]!), cut: 0, next: { goal: new ExitGoal(flag), cut: 0, next } };
      }
      default: break;
    }
    if (goal instanceof CutGoal) { this.cutTo(goal.height); return next; }
    if (goal instanceof FailGoal) return false;
    if (goal instanceof SoftGoal) { goal.choice.kind = "dead"; return next; }
    if (goal instanceof ExitGoal) { goal.flag.on = false; this.choices.push({ kind: "exit", trail: this.trail.length, goals: null, node: this.node, flag: goal.flag }); return next; }
    if (name === "call" && n >= 1) {
      let t = deref(a[0]!);
      if (t instanceof Var) throw instError();
      if (!isCallable(t)) throw typeError("callable", t);
      if (n > 1) t = new Str(t.name, [...(t instanceof Str ? t.args : []), ...a.slice(1)]);
      if (!bodyOk(t)) throw typeError("callable", t);
      return { goal: t, cut: this.choices.length, next };
    }
    const b = BUILTINS.get(key);
    if (b) return b(this, a) ? this.go(next) : false;
    const nd = NONDET.get(key);
    if (nd) return this.alternatives(nd(this, a), next);
    const cs = this.program.preds.get(key);
    if (!cs) throw err(str("existence_error", Atom.of("procedure"), str("/", Atom.of(name), BigInt(n))));
    return this.call(goal, cs, next);
  }
  /** Deterministic progress: the node for a builtin gets one child. */
  private go(next: Goals | null, note = ""): Goals | null { return this.child(next, note, []); }
  private child<T extends Goals | null>(goals: T, clause: string, bindings: [string, string][]): T {
    if (this.obs && this.node) { this.mark(this.node, this.node.state === "open" ? "live" : this.node.state); const p: TreeNode = this.mkNode(this.node, goals, clause, bindings); this.node = p; }
    return goals;
  }
  private call(goal: Term, clauses: readonly Clause[], next: Goals | null): Goals | null | false {
    const base = this.choices.length, node = this.node, live = clauses.filter((c) => !c.erased);
    let i = 0;
    const tryNext = (): Goals | null | false => {
      while (i < live.length) {
        const c = live[i++]!, m = new Map<Var, Var>(), mark = this.trail.length;
        const head = copy(c.head, m), body = copy(c.body, m);
        if (!this.unify(head, goal)) { this.undo(mark); continue; }
        if (node) { node.untried = this.matching(goal, live, i, mark); this.node = node; }
        if (i >= live.length || (node && node.untried === 0)) this.choices.length = base;
        const bound: [string, string][] = node ? this.bindingsSince(mark) : [];
        const g: Goals | null = body === TRUE ? next : { goal: body, cut: base, next };
        return this.child(g, `clause ${c.index}: ${c.text}`, bound);
      }
      this.choices.length = base;
      return false;
    };
    this.choices.push({ kind: "clauses", trail: this.trail.length, goals: null, node, retry: tryNext });
    return tryNext();
  }
  /** How many later clauses could still match, for drawing untried branches. */
  private matching(goal: Term, live: readonly Clause[], from: number, mark: number): number {
    if (from >= live.length) return 0;
    const saved = this.trail.slice(mark).map((v) => [v, v.ref] as const);
    this.undo(mark);
    let n = 0;
    for (let i = from; i < live.length; i++) { if (this.unify(copy(live[i]!.head, new Map()), goal)) n++; this.undo(mark); }
    for (const [v, r] of saved) { v.ref = r; this.trail.push(v); }
    return n;
  }
  private bindingsSince(mark: number): [string, string][] {
    const out: [string, string][] = [];
    for (const v of this.trail.slice(mark)) if (v.name && v.name !== "_" && out.length < 8) out.push([this.show(v, true), this.text(v.ref!)]);
    return out;
  }
  private show(v: Var, raw = false): string { return this.names.get(v) ?? (raw ? `${v.name}${v.id % 1000}` : write(v, { quoted: true, ignoreOps: false })); }
  text(t: Term, max = 24): string { return write(t, { quoted: true, ignoreOps: false, names: new Map(this.names), max }); }
  answer(): [string, string][] { return this.queryVars.filter((v) => v.name && !v.name.startsWith("_")).map((v) => [v.name, this.text(v, 200)]); }
  alternatives(gen: Iterator<true>, next: Goals | null): Goals | null | false {
    const base = this.choices.length, node = this.node;
    const retry = (): Goals | null | false => {
      const r = gen.next();
      if (r.done) { this.choices.length = base; return false; }
      this.node = node;
      return this.child(next, "", []);
    };
    this.choices.push({ kind: "gen", trail: this.trail.length, goals: null, node: this.node, retry });
    return retry();
  }
  private bagof(set: boolean, a: readonly Term[], next: Goals | null): Goals | null | false {
    partial(a[2]!);
    let g = deref(a[1]!);
    const bound: Term[] = [];
    while (g instanceof Str && g.name === "^" && g.args.length === 2) { bound.push(g.args[0]!); g = deref(g.args[1]!); }
    if (g instanceof Var) throw instError();
    if (!isCallable(g)) throw typeError("callable", g);
    const bv = variables(new Str("b", [a[0]!, ...bound])), ws = variables(g).filter((v) => !bv.includes(v));
    const w: Term = ws.length ? new Str("v", ws) : Atom.of("v");
    const res = this.collect(str("-", w, a[0]!), g) as Str[];
    if (!res.length) return false;
    const fin = (xs: Term[]): Term => (set ? list(sortUnique(xs)) : list(xs));
    if (!ws.length) return this.unify(a[2]!, fin(res.map((r) => r.args[1]!))) ? this.go(next) : false;
    const sorted = res.map((r, i) => ({ r, i })).sort((x, y) => compare(x.r.args[0]!, y.r.args[0]!) || x.i - y.i).map((x) => x.r);
    const self = this, mark = this.trail.length;
    function* groups(): Generator<true, void> {
      let todo = sorted;
      while (todo.length) {
        const first = todo[0]!, same: Str[] = [], other: Str[] = [];
        for (const r of todo) (r === first || variant(r.args[0]!, first.args[0]!) ? same : other).push(r);
        todo = other;
        for (const r of same) self.unify(r.args[0]!, first.args[0]!);
        if (self.unify(w, first.args[0]!) && self.unify(a[2]!, fin(same.map((r) => r.args[1]!)))) yield true;
        self.undo(mark);
      }
    }
    return this.alternatives(groups(), next);
  }
  private mkNode(parent: TreeNode | null, goals: Goals | null, clause: string, bindings: [string, string][]): TreeNode {
    const obs = this.obs!;
    const rest: string[] = [];
    for (let g = goals?.next ?? null; g && rest.length < 4; g = g.next) if (!(g.goal instanceof Internal)) rest.push(this.text(g.goal, 12));
    let head: Goals | null = goals;
    while (head && head.goal instanceof Internal) head = head.next;
    let first: Term | null = head ? deref(head.goal) : null;
    for (; first instanceof Str && first.name === "," && first.args.length === 2; first = deref(first.args[0]!)) rest.unshift(this.text(first.args[1]!, 24));
    const n: TreeNode = { id: ++this.ids, parent, children: [], goal: first ? this.text(first) : "answer", rest: rest.join(", "), state: "open", clause, bindings, untried: 0, note: "", depth: parent ? parent.depth + 1 : 0 };
    if (this.ids > obs.limit) throw err(str("resource_error", Atom.of("tree_size")));
    parent?.children.push(n);
    obs.changed(n);
    return n;
  }
  private mark(n: TreeNode | null, s: State, note = ""): void {
    if (!n || !this.obs) return;
    n.state = s;
    if (note) n.note = note;
    this.obs.changed(n);
  }
}
class Internal extends Str { constructor(name: string) { super(name, []); } }
class FailGoal extends Internal { constructor() { super("$fail"); } }
class CutGoal extends Internal { readonly height: number; constructor(h: number) { super("$cut"); this.height = h; } }
class SoftGoal extends Internal { readonly choice: Choice; constructor(c: Choice) { super("$soft"); this.choice = c; } }
class ExitGoal extends Internal { readonly flag: { on: boolean }; constructor(f: { on: boolean }) { super("$exit"); this.flag = f; } }

export function partial(t: Term): void {
  let u = deref(t);
  while (isCons(u)) u = deref(u.args[1]!);
  if (!(u instanceof Var) && u !== NIL) throw typeError("list", t);
}
export function sortUnique(xs: readonly Term[]): Term[] {
  const s = xs.map((x, i) => ({ x, i })).sort((p, q) => compare(p.x, q.x) || p.i - q.i).map((p) => p.x);
  return s.filter((x, i) => i === 0 || compare(s[i - 1]!, x) !== 0);
}
export { domainError };
