// Tidy layout for a tree drawn top down: leaves take consecutive places, a
// parent stands over the middle of its children.
export interface Shape<T> { item: T; width: number; children: Shape<T>[]; x: number; y: number }
export function layout<T>(root: T, kids: (t: T) => readonly T[], width: (t: T) => number, gap: number, rowHeight: number): { shapes: Shape<T>[]; width: number; height: number } {
  const shapes: Shape<T>[] = [], edge: number[] = [];
  let right = 0, bottom = 0;
  const build = (item: T, depth: number): Shape<T> => {
    const s: Shape<T> = { item, width: width(item), children: [], x: 0, y: depth * rowHeight };
    shapes.push(s);
    bottom = Math.max(bottom, s.y);
    for (const k of kids(item)) s.children.push(build(k, depth + 1));
    return s;
  };
  const shift = (s: Shape<T>, dx: number): void => { s.x += dx; for (const c of s.children) shift(c, dx); };
  const place = (s: Shape<T>, depth: number): void => {
    for (const c of s.children) place(c, depth + 1);
    const first = s.children[0], last = s.children[s.children.length - 1];
    s.x = first && last ? (first.x + first.width / 2 + last.x + last.width / 2) / 2 - s.width / 2 : 0;
    const need = (edge[depth] ?? 0) - s.x;
    if (need > 0) { shift(s, need); refresh(s, depth); }
    edge[depth] = s.x + s.width + gap;
    right = Math.max(right, s.x + s.width);
  };
  const refresh = (s: Shape<T>, depth: number): void => {
    for (const c of s.children) { edge[depth + 1] = Math.max(edge[depth + 1] ?? 0, c.x + c.width + gap); right = Math.max(right, c.x + c.width); refresh(c, depth + 1); }
  };
  place(build(root, 0), 0);
  return { shapes, width: right, height: bottom + rowHeight };
}
