// A small finite domain solver that records every domain change, for the
// domain view.  Domains are bit masks over the values 1..n.
export interface Cause { kind: "assign" | "prune" | "guess" | "refute" | "fail"; text: string; from: number[] }
export interface Event extends Cause { cell: number; value: number }
export interface Model { cells: number; values: number; neighbours: (cell: number) => { cell: number; offset: number }[]; groups: number[][]; given: [number, number][] }
interface Frame { domains: number[]; cell: number; value: number }

export function popcount(x: number): number { let n = 0; while (x) { x &= x - 1; n++; } return n; }
export class Solver {
  readonly model: Model;
  domains: number[];
  stack: Frame[] = [];
  queue: number[] = [];
  done = false;
  failed = false;
  private readonly nbr: { cell: number; offset: number }[][];
  private givens: [number, number][];
  constructor(model: Model) {
    this.model = model;
    this.domains = Array<number>(model.cells).fill(((1 << model.values) - 1) << 1);
    this.nbr = Array.from({ length: model.cells }, (_, i) => model.neighbours(i));
    this.givens = [...model.given];
  }
  solved(): boolean { return this.domains.every((d) => popcount(d) === 1); }
  value(cell: number): number { const d = this.domains[cell]!; return popcount(d) === 1 ? Math.log2(d) : 0; }
  /** Advance by one visible action.  Returns the domain changes it made. */
  step(): Event[] {
    if (this.done) return [];
    const g = this.givens.shift();
    if (g) {
      this.domains[g[0]]! &= 1 << g[1];
      this.queue.push(g[0]);
      return [{ kind: "assign", cell: g[0], value: g[1], text: "given", from: [] }];
    }
    if (this.failed) return this.backtrack();
    const c = this.queue.shift();
    if (c !== undefined) return this.propagate(c);
    const hidden = this.hiddenSingle();
    if (hidden) return hidden;
    if (this.solved()) { this.done = true; return []; }
    return this.guess();
  }
  private propagate(c: number): Event[] {
    const v = this.value(c), ev: Event[] = [];
    if (!v) return ev;
    for (const { cell, offset } of this.nbr[c]!) {
      const w = v + offset;
      if (w < 1 || w > this.model.values || !(this.domains[cell]! & (1 << w))) continue;
      this.domains[cell]! &= ~(1 << w);
      ev.push({ kind: "prune", cell, value: w, text: `value ${w} conflicts with ${v}`, from: [c] });
      if (this.domains[cell] === 0) { this.failed = true; ev.push({ kind: "fail", cell, value: 0, text: "no value left", from: [c] }); this.queue = []; return ev; }
      if (popcount(this.domains[cell]!) === 1) this.queue.push(cell);
    }
    return ev;
  }
  /** A value with a single home in an all-different group whose size equals the value count. */
  private hiddenSingle(): Event[] | null {
    for (const g of this.model.groups) {
      if (g.length !== this.model.values) continue;
      for (let v = 1; v <= this.model.values; v++) {
        const homes = g.filter((c) => this.domains[c]! & (1 << v));
        if (homes.length === 0) { this.failed = true; return [{ kind: "fail", cell: g[0]!, value: v, text: `no place for ${v}`, from: g }]; }
        if (homes.length === 1 && popcount(this.domains[homes[0]!]!) > 1) {
          this.domains[homes[0]!] = 1 << v;
          this.queue.push(homes[0]!);
          return [{ kind: "assign", cell: homes[0]!, value: v, text: `only place for ${v} in its group`, from: g }];
        }
      }
    }
    return null;
  }
  private guess(): Event[] {
    let best = -1, size = 99;
    this.domains.forEach((d, i) => { const n = popcount(d); if (n > 1 && n < size) { best = i; size = n; } });
    const v = Math.log2(this.domains[best]! & -this.domains[best]!);
    this.stack.push({ domains: [...this.domains], cell: best, value: v });
    this.domains[best] = 1 << v;
    this.queue.push(best);
    return [{ kind: "guess", cell: best, value: v, text: `try ${v} (smallest domain, ${size} values)`, from: [] }];
  }
  private backtrack(): Event[] {
    const f = this.stack.pop();
    this.failed = false;
    this.queue = [];
    if (!f) { this.done = true; return []; }
    this.domains = f.domains;
    this.domains[f.cell]! &= ~(1 << f.value);
    const d = this.domains[f.cell]!;
    if (d === 0) this.failed = true;
    else if (popcount(d) === 1) this.queue.push(f.cell);
    return [{ kind: "refute", cell: f.cell, value: f.value, text: `${f.value} refuted, domains restored`, from: [] }];
  }
}
export function queens(n: number): Model {
  const all = Array.from({ length: n }, (_, i) => i);
  return { cells: n, values: n, groups: [all], given: [], neighbours: (c) => all.filter((o) => o !== c).flatMap((o) => [0, o - c, c - o].map((offset) => ({ cell: o, offset }))) };
}
export function sudoku(puzzle: string): Model {
  const row = (i: number): number => Math.floor(i / 9), col = (i: number): number => i % 9, box = (i: number): number => Math.floor(row(i) / 3) * 3 + Math.floor(col(i) / 3);
  const cells = Array.from({ length: 81 }, (_, i) => i), groups: number[][] = [];
  for (const f of [row, col, box]) for (let k = 0; k < 9; k++) groups.push(cells.filter((i) => f(i) === k));
  const given = [...puzzle].flatMap((ch, i): [number, number][] => (/[1-9]/.test(ch) ? [[i, Number(ch)]] : []));
  return { cells: 81, values: 9, groups, given, neighbours: (c) => cells.filter((o) => o !== c && (row(o) === row(c) || col(o) === col(c) || box(o) === box(c))).map((cell) => ({ cell, offset: 0 })) };
}
