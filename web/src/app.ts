// Page wiring: the search tree view, the domain view and the proof view.
import { Chart, isProof, proofPlate, searchPlate } from "./chart.ts";
import { EXAMPLES, SUDOKUS } from "./examples.ts";
import { Solver, queens, sudoku, type Event } from "./fd.ts";
import { Machine, Program, type TreeNode } from "./machine.ts";
import { PRELUDE } from "./builtins.ts";
import { Reader, SyntaxFault, lineOf } from "./read.ts";
import { PrologError, Str, write } from "./term.ts";

function $<T extends Element>(id: string): T { const e = document.getElementById(id); if (!e) throw new Error(`missing #${id}`); return e as unknown as T; }
/** Long terms may break after commas, never inside a word. */
const soft = (t: string): string => t.replace(/([,|(])(?=\S)/g, "$1\u200B");
function el(tag: string, cls = "", text = ""): HTMLElement { const e = document.createElement(tag); if (cls) e.className = cls; if (text) e.textContent = soft(text); return e; }

// ---- tabs ----
const tabs = ["search", "domains", "proof"].map((n) => ({ tab: $<HTMLButtonElement>(`tab-${n}`), view: $<HTMLElement>(`view-${n}`) }));
function openTab(i: number, focus: boolean): void {
  tabs.forEach(({ tab, view }, j) => { tab.setAttribute("aria-selected", String(i === j)); tab.tabIndex = i === j ? 0 : -1; view.hidden = i !== j; });
  if (focus) tabs[i]!.tab.focus();
}
tabs.forEach(({ tab }, i) => {
  tab.addEventListener("click", () => openTab(i, false));
  tab.addEventListener("keydown", (e) => {
    const to = e.key === "ArrowRight" ? i + 1 : e.key === "ArrowLeft" ? i - 1 : e.key === "Home" ? 0 : e.key === "End" ? tabs.length - 1 : NaN;
    if (!Number.isNaN(to)) { e.preventDefault(); openTab((to + tabs.length) % tabs.length, true); }
  });
});

// ---- search tree ----
const LIMIT = 600;
const program = $<HTMLTextAreaElement>("program"), query = $<HTMLInputElement>("query"), status = $<HTMLElement>("status"), answers = $<HTMLOListElement>("answers"), output = $<HTMLPreElement>("output");
const playBtn = $<HTMLButtonElement>("play"), stepBtn = $<HTMLButtonElement>("step"), answerBtn = $<HTMLButtonElement>("answer"), speed = $<HTMLInputElement>("speed");
let machine: Machine | null = null, prog: Program | null = null, finished = true, timer = 0;
let byId = new Map<string, TreeNode>();
let dirty = false;
const chart = new Chart($("chart"), "Search tree", (id) => detail(byId.get(id)));

function say(t: string, bad = false): void { status.textContent = soft(t); status.classList.toggle("bad", bad); }
function detail(n: TreeNode | undefined): void {
  const d = $<HTMLElement>("detail");
  d.replaceChildren();
  if (!n) return;
  d.append(el("h3", "", n.goal));
  if (n.clause && n.clause !== "query") d.append(el("p", "", `Reached by ${n.clause}`));
  if (n.rest) d.append(el("p", "", `Still to prove afterwards: ${n.rest}`));
  if (n.untried) d.append(el("p", "", n.untried > 1 ? `${n.untried} untried branches remain here.` : "One untried branch remains here."));
  if (n.note) d.append(el("p", "", n.note));
  if (n.state === "failed") d.append(el("p", "", "This goal failed; the search went back to the nearest choice point."));
  if (n.bindings.length) {
    const t = el("table");
    const h = el("tr");
    h.append(el("th", "", "Unified"), el("th", "", "with"));
    t.append(h);
    for (const [v, x] of n.bindings) { const r = el("tr"); r.append(el("td", "", v), el("td", "", x)); t.append(r); }
    d.append(t);
  }
}
function stop(): void { if (timer) { clearTimeout(timer); timer = 0; } playBtn.setAttribute("aria-pressed", "false"); playBtn.textContent = "Play"; }
function enable(on: boolean): void { for (const b of [playBtn, stepBtn, answerBtn]) b.disabled = !on; }
function redraw(): void {
  dirty = false;
  if (!machine?.root) return;
  byId = new Map();
  const visit = (n: TreeNode): void => { byId.set(String(n.id), n); n.children.forEach(visit); };
  visit(machine.root);
  const cur = machine.node ? String(machine.node.id) : null;
  chart.draw(searchPlate(machine.root), cur);
  if (cur) chart.select(cur, false);
  output.hidden = !prog?.output;
  output.textContent = prog?.output ?? "";
}
function plant(): boolean {
  stop();
  finished = true;
  enable(false);
  answers.replaceChildren();
  const src = program.value;
  let where = src, what = "Program";
  try {
    prog = new Program();
    const user = new Reader(src), defined = new Set<string>();
    for (let t = user.next(); t; t = user.next()) {
      if (t instanceof Str && t.name === ":-" && t.args.length === 1) continue;
      if (t instanceof Str && t.name === "-->") throw new SyntaxFault("grammar rules run in the C system only", user.position);
      prog.add(t);
    }
    for (const k of prog.preds.keys()) defined.add(k);
    const lib = new Program(), pre = new Reader(PRELUDE);
    for (let t = pre.next(); t; t = pre.next()) lib.add(t);
    for (const [k, cs] of lib.preds) if (!defined.has(k)) prog.preds.set(k, cs);
    what = "Query";
    where = query.value.trim().replace(/\.\s*$/, "") + " .";
    const q = new Reader(where).next();
    if (!q) throw new SyntaxFault("the query is empty", 0);
    machine = new Machine(prog, { limit: LIMIT, changed: () => { dirty = true; } }, 200_000);
    machine.start(q);
  } catch (e) {
    machine = null;
    if (e instanceof SyntaxFault) say(`${what}, line ${lineOf(where, e.pos)}: ${e.message}.`, true);
    else if (e instanceof PrologError) say(`${what}: ${write(e.ball, { quoted: true, ignoreOps: false, max: 60 })}`, true);
    else throw e;
    return false;
  }
  finished = false;
  enable(true);
  say("Planted. Step through it, or let it play.");
  redraw();
  return true;
}
/** Advance once; returns false when nothing is left to do. */
function advance(): boolean {
  if (!machine || finished) return false;
  try {
    const r = machine.step();
    if (r === "solution") {
      const a = machine.answer();
      answers.append(el("li", "", a.length ? a.map(([k, v]) => `${k} = ${v}`).join(", ") : "true"));
      say("An answer. Going on asks for the next one.");
    } else if (r === "end") { finished = true; enable(false); say(answers.children.length ? "No more answers." : "No: every branch failed."); }
  } catch (e) {
    finished = true;
    enable(false);
    if (e instanceof PrologError) {
      const t = write(e.ball, { quoted: true, ignoreOps: false, max: 60 });
      say(t.includes("tree_size") ? `The tree reached ${LIMIT} plates, so growing stopped here.` : t.includes("resource_error") ? "Too many steps; growing stopped here." : `Uncaught: ${t}`, true);
    } else if (e instanceof RangeError) say("This term is too deep for the page interpreter; the C system can handle it.", true);
    else throw e;
  }
  return !finished;
}
/** One visible step: continue until the drawing changes. */
function visibleStep(): boolean {
  let more = true;
  const n = answers.children.length;
  for (let i = 0; i < 500 && more; i++) { more = advance(); if (dirty || answers.children.length !== n) break; }
  redraw();
  return more;
}
$("plant").addEventListener("click", () => plant());
stepBtn.addEventListener("click", () => { stop(); visibleStep(); });
answerBtn.addEventListener("click", () => { stop(); const n = answers.children.length; while (advance() && answers.children.length === n); redraw(); });
function tick(): void { if (visibleStep()) timer = window.setTimeout(tick, 900 / Number(speed.value) ** 1.15); else stop(); }
playBtn.addEventListener("click", () => { if (timer) { stop(); return; } playBtn.setAttribute("aria-pressed", "true"); playBtn.textContent = "Pause"; tick(); });
query.addEventListener("keydown", (e) => { if (e.key === "Enter") plant(); });
const pick = $<HTMLSelectElement>("example");
EXAMPLES.forEach((x, i) => pick.append(new Option(x.name, String(i))));
function loadExample(i: number): void {
  const x = EXAMPLES[i]!;
  program.value = x.program;
  query.value = x.query;
  $("note").textContent = x.note.replace(/\\\\/g, "\\");
  if (plant()) { for (let k = 0; k < 7; k++) visibleStep(); if (!finished) say("The first few steps are drawn. Step or play to go on."); }
}
pick.addEventListener("change", () => loadExample(Number(pick.value)));
loadExample(0);

// ---- domains ----
const kind = $<HTMLSelectElement>("fd-kind"), board = $<HTMLElement>("board"), log = $<HTMLOListElement>("fd-log"), fdStatus = $<HTMLElement>("fd-status"), fdPlay = $<HTMLButtonElement>("fd-play");
for (const n of [4, 5, 6, 8, 10]) kind.append(new Option(`${n} queens`, `q${n}`));
SUDOKUS.forEach(([name], i) => kind.append(new Option(`Sudoku: ${name}`, `s${i}`)));
kind.value = "q8";
let solver: Solver, tally = { guess: 0, prune: 0, fail: 0 }, fdTimer = 0, guessed = new Set<number>();
const QUEEN = "M8 50h48v6H8zM10 46 4 18l14 14L22 8l10 20L42 8l4 24 14-14-6 28z";
function isQueens(): boolean { return kind.value.startsWith("q"); }
function where(c: number): string { return isQueens() ? `column ${c + 1}` : `row ${Math.floor(c / 9) + 1}, column ${(c % 9) + 1}`; }
function drawBoard(ev: Event[]): void {
  const n = solver.model.values, dead = ev.find((e) => e.kind === "fail");
  board.style.gridTemplateColumns = `repeat(${n}, minmax(0, 1fr))`;
  board.replaceChildren();
  if (isQueens()) {
    for (let r = 1; r <= n; r++) for (let c = 0; c < n; c++) {
      const cell = el("div", `cell${(r + c) % 2 ? " dark" : ""}`), v = solver.value(c), on = (solver.domains[c]! & (1 << r)) !== 0, just = ev.some((e) => e.kind === "prune" && e.cell === c && e.value === r);
      if (v === r) { cell.innerHTML = `<svg class="queen${guessed.has(c) ? " guessed" : ""}" viewBox="0 0 64 64" aria-hidden="true"><path d="${QUEEN}"/></svg>`; if (guessed.has(c)) cell.classList.add("guess"); }
      else if (!on) cell.append(el("span", `mark${just ? " just" : ""}`, "×"));
      if (dead && dead.cell === c) cell.classList.add("dead");
      cell.setAttribute("aria-label", `column ${c + 1}, row ${r}: ${v === r ? "queen" : on ? "possible" : "ruled out"}`);
      board.append(cell);
    }
  } else {
    const given = new Set(solver.model.given.map((g) => g[0]));
    for (let i = 0; i < 81; i++) {
      const v = solver.value(i), cell = el("div", `cell${i % 9 === 2 || i % 9 === 5 ? " br" : ""}${Math.floor(i / 9) === 2 || Math.floor(i / 9) === 5 ? " bb" : ""}`);
      const just = ev.filter((e) => e.kind === "prune" && e.cell === i).map((e) => e.value);
      if (v) { cell.append(el("span", "v", String(v))); cell.classList.add(given.has(i) ? "given" : "found"); if (guessed.has(i)) cell.classList.add("guess"); }
      else { const p = el("div", "pips"); for (let k = 1; k <= 9; k++) p.append(el("i", just.includes(k) ? "just" : solver.domains[i]! & (1 << k) ? "" : "gone", String(k))); cell.append(p); }
      if (ev.some((e) => e.kind !== "prune" && e.cell === i)) cell.classList.add("hit");
      if (dead && dead.cell === i) cell.classList.add("dead");
      board.append(cell);
    }
  }
  board.setAttribute("role", "img");
  board.setAttribute("aria-label", solver.solved() && solver.done ? "Solved board" : "Board with remaining values");
}
function fdReset(): void {
  fdStop();
  solver = new Solver(isQueens() ? queens(Number(kind.value.slice(1))) : sudoku(SUDOKUS[Number(kind.value.slice(1))]![1]));
  tally = { guess: 0, prune: 0, fail: 0 };
  guessed = new Set();
  log.replaceChildren();
  fdStatus.textContent = isQueens() ? "One variable per column; its value is the queen's row." : "Every row, column and box holds all nine digits.";
  $("fd-note").textContent = isQueens()
    ? "Each column holds one queen. A cross marks a square ruled out by a queen already placed; when no column is forced, the solver guesses in the column with the fewest squares left."
    : "Each square lists the digits still possible. Propagation strikes out digits that can no longer appear; when it stalls, the solver guesses in the square with the fewest left.";
  if (!isQueens()) for (let k = 0; k < solver.model.given.length; k++) solver.step();
  showTally();
  drawBoard([]);
}
function showTally(): void { $("fd-guesses").textContent = String(tally.guess); $("fd-pruned").textContent = String(tally.prune); $("fd-fails").textContent = String(tally.fail); }
function fdStep(draw: boolean): boolean {
  if (solver.done) return false;
  let ev: Event[] = [];
  for (let i = 0; i < 200 && !ev.length && !solver.done; i++) ev = solver.step();
  const pruned = ev.filter((e) => e.kind === "prune");
  tally.prune += pruned.length;
  const main = ev.filter((e) => e.kind !== "prune");
  for (const e of main) { if (e.kind === "guess") tally.guess++; if (e.kind === "fail") tally.fail++; }
  guessed = new Set(solver.stack.map((f) => f.cell));
  const lines: [string, string][] = main.map((e) => [e.kind, `${where(e.cell)}: ${e.text}`]);
  const first = pruned[0];
  if (first) lines.unshift(["prune", `${where(first.from[0]!)} removes ${pruned.length} value${pruned.length > 1 ? "s" : ""} elsewhere`]);
  for (const [k, t] of lines) { log.prepend(el("li", k, t)); while (log.children.length > 300) log.lastElementChild!.remove(); }
  if (solver.done) fdStatus.textContent = solver.solved() ? "Solved." : "No solution exists.";
  else if (lines[0]) fdStatus.textContent = lines[lines.length - 1]![1];
  if (draw || solver.done) { showTally(); drawBoard(ev); }
  return !solver.done;
}
function fdStop(): void { if (fdTimer) clearTimeout(fdTimer); fdTimer = 0; fdPlay.setAttribute("aria-pressed", "false"); fdPlay.textContent = "Play"; }
function fdTick(): void { if (fdStep(true)) fdTimer = window.setTimeout(fdTick, isQueens() ? 320 : 130); else fdStop(); }
$("fd-step").addEventListener("click", () => { fdStop(); fdStep(true); });
fdPlay.addEventListener("click", () => { if (fdTimer) { fdStop(); return; } fdPlay.setAttribute("aria-pressed", "true"); fdPlay.textContent = "Pause"; fdTick(); });
$("fd-finish").addEventListener("click", () => { fdStop(); while (fdStep(false)); });
$("fd-reset").addEventListener("click", fdReset);
kind.addEventListener("change", fdReset);
fdReset();

// ---- proofs ----
const proofPick = $<HTMLSelectElement>("proof-pick"), proofText = $<HTMLTextAreaElement>("proof-json"), proofStatus = $<HTMLElement>("proof-status");
let proofs: Record<string, unknown> = {}, described = new Map<string, string>();
const proofChart = new Chart($("proof-chart"), "Proof tree", (id) => { const d = $<HTMLElement>("proof-detail"); d.replaceChildren(el("h3", "", described.get(id) ?? "")); });
function drawProof(x: unknown): void {
  if (!isProof(x)) { proofStatus.textContent = "That is not a proof exported by proof_json."; proofStatus.classList.add("bad"); return; }
  proofStatus.textContent = "";
  proofStatus.classList.remove("bad");
  const root = proofPlate(x);
  described = new Map();
  let count = 0;
  const visit = (p: typeof root): void => { count++; described.set(p.id, p.describe); p.children.forEach(visit); };
  visit(root);
  if (count > 2000) { proofStatus.textContent = `${count} plates is too many to draw.`; return; }
  proofChart.draw(root, null);
  proofChart.select(root.id, false);
  proofStatus.textContent = `${count} plates.`;
}
fetch("proofs.json").then((r) => r.json()).then((x: Record<string, unknown>) => {
  proofs = x;
  for (const k of Object.keys(x)) proofPick.append(new Option(k, k));
  drawProof(x[proofPick.value]);
}).catch(() => { proofStatus.textContent = "The bundled proofs could not be loaded."; });
proofPick.addEventListener("change", () => drawProof(proofs[proofPick.value]));
$("proof-show").addEventListener("click", () => { try { drawProof(JSON.parse(proofText.value)); } catch { proofStatus.textContent = "The text is not valid JSON."; proofStatus.classList.add("bad"); } });
