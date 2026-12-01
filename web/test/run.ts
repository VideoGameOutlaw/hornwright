// Page tests: reader and writer, the domain solver, the layout, and the
// differential run against the Python oracle (and the C system when built).
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { runCases } from "./diff.ts";
import { Machine, Program, type TreeNode } from "../src/machine.ts";
import { PRELUDE } from "../src/builtins.ts";
import { EXAMPLES, SUDOKUS } from "../src/examples.ts";
import { Solver, popcount, queens, sudoku } from "../src/fd.ts";
import { layout } from "../src/layout.ts";
import { Reader } from "../src/read.ts";
import { fmtFloat, write } from "../src/term.ts";
import { isProof } from "../src/chart.ts";

const root = new URL("../..", import.meta.url).pathname;
function load(src: string): Program {
  const p = new Program(), r = new Reader(src);
  for (let t = r.next(); t; t = r.next()) p.add(t);
  return p;
}
function solve(src: string, q: string): { answers: string[]; root: TreeNode } {
  const p = load(src);
  const user = new Set(p.preds.keys()), lib = load(PRELUDE);
  for (const [k, v] of lib.preds) if (!user.has(k)) p.preds.set(k, v);
  const m = new Machine(p, { limit: 5000, changed: () => {} });
  m.start(new Reader(q + " .").next()!);
  const answers: string[] = [];
  while (m.next()) answers.push(m.answer().map(([k, v]) => `${k}=${v}`).join(" "));
  return { answers, root: m.root! };
}
const all = (n: TreeNode): TreeNode[] => [n, ...n.children.flatMap(all)];

test("reader and writer", () => {
  const rw = (s: string): string => write(new Reader(s + " .").next()!, { quoted: true, ignoreOps: false });
  for (const [a, b] of [["1+2*3", "1+2*3"], ["(1+2)*3", "(1+2)*3"], ["a:-b,c", "a :- b, c"], ["- 1", "- 1"], ["-1", "-1"], ["'A b'", "'A b'"], ["[a,b|c]", "[a,b|c]"], ["f(a:b)", "f(a:b)"], ["0'a", "97"], ["\\+a", "\\+a"], ["2-(-1)", "2- -1"], ["'it''s'", "'it\\'s'"]] as const) assert.equal(rw(a), b);
  for (const s of ["f(", "a b", "[a|b|c]", "'abc", "X Y"]) assert.throws(() => new Reader(s + " .").next());
  for (const [x, s] of [[0.1, "0.1"], [1, "1.0"], [1e15, "1.0e+15"], [1e-5, "1.0e-05"], [123456.75, "123456.75"], [-0, "-0.0"], [5e-324, "5.0e-324"]] as const) assert.equal(fmtFloat(x), s);
});
test("examples answer as the text says", () => {
  const want: Record<string, string[]> = {
    "A family line": ["Who=henry", "Who=joan", "Who=richard", "Who=sancha"], "Cut": ["X=3 M=5", "X=7 M=7"],
    "Append, backwards": ["Front=[] Back=[a,b,c]", "Front=[a] Back=[b,c]", "Front=[a,b] Back=[c]", "Front=[a,b,c] Back=[]"],
    "Negation": ["X=thomas", "X=piers"], "If-then-else": ["X=1 S=small", "X=8 S=large"], "Four queens": ["Qs=[3,1,4,2]", "Qs=[2,4,1,3]"], "Exceptions": ["N= -1"] };
  for (const e of EXAMPLES) assert.deepEqual(solve(e.program, e.query).answers.map((a) => a.replace("=-", "= -")), want[e.name], e.name);
});
test("the search tree records cuts, failures and answers", () => {
  const cut = all(solve(EXAMPLES[1]!.program, EXAMPLES[1]!.query).root);
  assert.equal(cut.filter((n) => n.state === "pruned").length, 1);
  assert.equal(cut.filter((n) => n.state === "solution").length, 2);
  assert.ok(cut.some((n) => n.state === "failed" && n.goal === "3 >= 5"));
  const fam = all(solve(EXAMPLES[0]!.program, EXAMPLES[0]!.query).root);
  assert.equal(fam.filter((n) => n.state === "pruned").length, 0);
  assert.ok(fam.every((n) => n.untried === 0), "an exhausted tree has no untried branches");
});
test("queens: the domain solver agrees with brute force", () => {
  for (let n = 1; n <= 8; n++) {
    const m = queens(n), s = new Solver(m);
    while (!s.done) s.step();
    const count = (c: number, q: number[]): number => { if (c === n) return 1; let k = 0; for (let r = 0; r < n; r++) if (q.every((p, i) => p !== r && Math.abs(p - r) !== c - i)) k += count(c + 1, [...q, r]); return k; };
    assert.equal(s.solved(), count(0, []) > 0, `${n} queens`);
    if (s.solved()) { const q = s.domains.map((_, i) => s.value(i)); q.forEach((a, i) => q.forEach((b, j) => { if (i < j) assert.ok(a !== b && Math.abs(a - b) !== j - i); })); }
  }
});
test("sudoku: solutions satisfy every group and keep the givens", () => {
  for (const [name, puzzle] of SUDOKUS) {
    const m = sudoku(puzzle), s = new Solver(m);
    let steps = 0;
    while (!s.done && steps++ < 100000) { const before = [...s.domains]; const ev = s.step(); if (!ev.some((e) => e.kind === "refute")) s.domains.forEach((d, i) => assert.equal(d & ~before[i]!, 0, "domains only shrink")); }
    assert.ok(s.solved(), name);
    for (const g of m.groups) assert.equal(popcount(g.reduce((a, c) => a | s.domains[c]!, 0)), 9);
    for (const [c, v] of m.given) assert.equal(s.value(c), v);
  }
});
test("layout: no overlaps, parents centred", () => {
  interface T { w: number; k: T[] }
  let seed = 5;
  const rnd = (): number => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
  const mk = (d: number): T => ({ w: 30 + rnd() * 100, k: d ? Array.from({ length: Math.floor(rnd() * 4) }, () => mk(d - 1)) : [] });
  for (let i = 0; i < 200; i++) {
    const { shapes } = layout(mk(6), (t) => t.k, (t) => t.w, 10, 50);
    const rows = new Map<number, typeof shapes>();
    for (const s of shapes) {
      rows.set(s.y, [...(rows.get(s.y) ?? []), s]);
      const a = s.children[0], b = s.children[s.children.length - 1];
      if (a && b) assert.ok(Math.abs(s.x + s.width / 2 - (a.x + a.width / 2 + b.x + b.width / 2) / 2) < 1e-6);
      assert.ok(s.x >= -1e-6);
    }
    for (const r of rows.values()) { r.sort((p, q) => p.x - q.x); for (let j = 1; j < r.length; j++) assert.ok(r[j]!.x >= r[j - 1]!.x + r[j - 1]!.width + 10 - 1e-6); }
  }
});
test("bundled proofs have the exporter's shape", () => {
  const p = JSON.parse(readFileSync(join(root, "web/public/proofs.json"), "utf8")) as Record<string, unknown>;
  assert.equal(Object.keys(p).length, 3);
  for (const x of Object.values(p)) assert.ok(isProof(x));
});
test("differential: 1000 random programs against the Python oracle and the C system", () => {
  const dir = mkdtempSync(join(tmpdir(), "hornwright-")), py = process.env["PYTHON"] ?? "python3", o = join(root, "tests/oracle");
  try {
    writeFileSync(join(dir, "c"), execFileSync(py, [join(o, "gen.py"), "77", "1000"], { maxBuffer: 1 << 28 }));
    const ref = execFileSync(py, [join(o, "ref.py"), join(dir, "c"), join(dir, "k")], { maxBuffer: 1 << 28 }).toString().trimEnd().split("\n");
    assert.ok(ref.length > 3000);
    const ours = runCases(join(dir, "k"));
    assert.deepEqual(ours, ref);
    const bin = join(root, "build/hornwright");
    if (existsSync(bin)) assert.deepEqual(execFileSync(bin, ["-q", "-g", `nb_setval(case_file,'${join(dir, "k")}')`, join(o, "harness.pl")], { maxBuffer: 1 << 28 }).toString().trimEnd().split("\n"), ours);
  } finally { rmSync(dir, { recursive: true }); }
});
