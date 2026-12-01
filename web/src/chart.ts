// The pedigree chart: search trees and proof trees as SVG.
import { layout } from "./layout.ts";
import type { TreeNode } from "./machine.ts";

const NS = "http://www.w3.org/2000/svg";
export function svg(tag: string, attrs: Record<string, string | number>, text?: string): SVGElement {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, String(v));
  if (text !== undefined) e.textContent = text;
  return e;
}
export interface Plate { id: string; label: string; sub: string; state: string; describe: string; open: number; children: readonly Plate[] }
const clip = (s: string, n: number): string => (s.length > n ? s.slice(0, n - 1) + "…" : s);

export class Chart {
  readonly box: HTMLElement;
  private readonly el: SVGElement;
  private selected = "";
  private plates = new Map<string, { plate: Plate; parent: Plate | null }>();
  private root: Plate | null = null;
  private readonly onSelect: (id: string) => void;
  constructor(box: HTMLElement, label: string, onSelect: (id: string) => void) {
    this.box = box;
    this.onSelect = onSelect;
    this.el = svg("svg", { role: "tree", "aria-label": label });
    box.append(this.el);
    this.el.addEventListener("click", (e) => { const g = (e.target as Element).closest("[data-id]"); if (g) this.select(g.getAttribute("data-id")!, true); });
    this.el.addEventListener("keydown", (e) => this.key(e as KeyboardEvent));
  }
  private key(e: KeyboardEvent): void {
    const cur = this.plates.get(this.selected) ?? (this.root ? { plate: this.root, parent: null } : undefined);
    if (!cur) return;
    const sib = cur.parent?.children ?? [], i = sib.indexOf(cur.plate);
    const to = e.key === "ArrowUp" ? cur.parent : e.key === "ArrowDown" ? cur.plate.children[0] : e.key === "ArrowLeft" ? sib[i - 1] : e.key === "ArrowRight" ? sib[i + 1] : e.key === "Home" ? this.root : undefined;
    if (to) { e.preventDefault(); this.select(to.id, true); }
  }
  select(id: string, focus: boolean): void {
    this.selected = id;
    for (const g of this.el.querySelectorAll<SVGElement>("[data-id]")) {
      const on = g.getAttribute("data-id") === id;
      g.setAttribute("tabindex", on ? "0" : "-1");
      g.setAttribute("aria-selected", String(on));
      if (on && focus) (g as unknown as HTMLElement).focus({ preventScroll: false });
    }
    this.onSelect(id);
  }
  draw(root: Plate, current: string | null): void {
    this.root = root;
    this.plates.clear();
    const W = (p: Plate): number => (p.state === "pruned" ? 76 : Math.max(64, Math.min(p.label.length, 26) * 7.3 + 22));
    const { shapes, width, height } = layout(root, (p) => p.children, W, 18, 74);
    const w = width + 24, h = height + 16;
    this.el.replaceChildren();
    this.el.setAttribute("viewBox", `0 0 ${w} ${h}`);
    this.el.setAttribute("width", String(w));
    this.el.setAttribute("height", String(h));
    const lines = svg("g", { class: "lines" }), plates = svg("g", {});
    const visit = (p: Plate, parent: Plate | null): void => { this.plates.set(p.id, { plate: p, parent }); for (const c of p.children) visit(c, p); };
    visit(root, null);
    if (!this.plates.has(this.selected)) this.selected = root.id;
    for (const s of shapes) {
      const x = s.x + 12, y = s.y + 10, p = s.item, cx = x + s.width / 2;
      const kids = s.children;
      if (kids.length) {
        const bar = y + 54;
        lines.append(svg("path", { d: `M${cx} ${y + 36}V${bar}`, class: "line" }));
        const xs = kids.map((k) => k.x + 12 + k.width / 2);
        if (xs.length > 1) lines.append(svg("path", { d: `M${Math.min(...xs)} ${bar}H${Math.max(...xs)}`, class: "line" }));
        kids.forEach((k, i) => lines.append(svg("path", { d: `M${xs[i]} ${bar}V${k.y + 10}`, class: k.item.state === "pruned" ? "line cut" : "line" })));
      }
      const g = svg("g", { class: `plate s-${p.state}${p.id === current ? " current" : ""}`, role: "treeitem", "data-id": p.id, tabindex: p.id === this.selected ? 0 : -1, "aria-selected": String(p.id === this.selected), "aria-label": p.describe });
      g.append(svg("rect", { x, y, width: s.width, height: 36, rx: 2 }));
      if (p.state === "pruned") {
        g.append(svg("path", { d: `M${x + 6} ${y + 30}L${x + 30} ${y + 6}M${x + 16} ${y + 30}L${x + 40} ${y + 6}M${x + 6} ${y + 18}L${x + 18} ${y + 6}`, class: "hatch" }));
        g.append(svg("text", { x: x + 56, y: y + 23, "text-anchor": "middle" }, "cut"));
      } else {
        g.append(svg("text", { x: cx, y: p.sub ? y + 16 : y + 22, "text-anchor": "middle", class: "goal" }, clip(p.label, 26)));
        if (p.sub) g.append(svg("text", { x: cx, y: y + 29, "text-anchor": "middle", class: "sub" }, clip(p.sub, Math.max(8, Math.floor(s.width / 6)))));
      }
      if (p.open > 0) {
        g.append(svg("circle", { cx: x + s.width, cy: y, r: 9, class: "seal" }));
        g.append(svg("text", { x: x + s.width, y: y + 4, "text-anchor": "middle", class: "sealno" }, String(p.open)));
      }
      g.append(svg("title", {}, p.describe));
      plates.append(g);
    }
    this.el.append(lines, plates);
    const cur = shapes.find((s) => s.item.id === (current ?? root.id));
    if (cur) {
      const b = this.box, cx = cur.x + cur.width / 2;
      if (cx < b.scrollLeft + 40 || cx > b.scrollLeft + b.clientWidth - 40) b.scrollLeft = cx - b.clientWidth / 2;
      if (cur.y < b.scrollTop + 10 || cur.y > b.scrollTop + b.clientHeight - 90) b.scrollTop = cur.y - b.clientHeight / 2;
    }
  }
}
const WORD: Record<string, string> = { open: "current", live: "expanded", exit: "expanded", failed: "failed", pruned: "cut away", solution: "answer", error: "error" };
export function searchPlate(n: TreeNode): Plate {
  const leafFail = n.state === "failed";
  return {
    id: String(n.id), label: n.state === "pruned" ? "cut" : n.goal, sub: n.state === "error" ? n.note : n.rest ? `then ${n.rest}` : "", state: n.state, open: n.untried,
    describe: `${n.goal}${leafFail ? ", failed" : n.state === "solution" ? ", answer" : `, ${WORD[n.state]}`}${n.untried ? `, ${n.untried} untried` : ""}${n.note ? `, ${n.note}` : ""}`,
    children: n.children.map(searchPlate),
  };
}
export interface Proof { goal: string; by: string; children: Proof[] }
export function isProof(x: unknown): x is Proof {
  if (typeof x !== "object" || x === null) return false;
  const p = x as Record<string, unknown>;
  return typeof p["goal"] === "string" && typeof p["by"] === "string" && Array.isArray(p["children"]) && p["children"].every(isProof);
}
export function proofPlate(p: Proof, id = "p"): Plate {
  return { id, label: p.goal, sub: p.by, state: p.by.startsWith("clause") ? "exit" : "builtin", open: 0, describe: `${p.goal}, by ${p.by}`, children: p.children.map((c, i) => proofPlate(c, `${id}.${i}`)) };
}
