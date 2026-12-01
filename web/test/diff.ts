// Differential run: the same case files as the C system and the Python oracle.
import { readFileSync } from "node:fs";
import { Program, Machine } from "../src/machine.ts";
import { PRELUDE, listOf } from "../src/builtins.ts";
import { Reader } from "../src/read.ts";
import { PrologError, Str, list, str, variables, write, type Term } from "../src/term.ts";

const show = (t: Term): string => write(t, { quoted: true, ignoreOps: true, names: new Map(), anon: true });
export function runCases(file: string): string[] {
  const out: string[] = [];
  for (const line of readFileSync(file, "utf8").split("\n")) {
    if (!line.trim()) continue;
    const c = new Reader(line).next() as Str;
    const p = new Program(), pre = new Reader(PRELUDE);
    for (let t = pre.next(); t; t = pre.next()) p.add(t);
    for (const cl of listOf(c.args[1]!)) p.add(cl);
    listOf(c.args[2]!).forEach((g, i) => {
      p.log = [];
      const vs = variables(g), sols: string[] = [], m = new Machine(p);
      let status = "end";
      m.start(str("call", g));
      try {
        while (sols.length < 12 && m.next()) { sols.push(show(list(vs))); if (sols.length === 12) status = "more"; }
      } catch (e) {
        if (!(e instanceof PrologError)) throw e;
        const b = e.ball;
        status = b instanceof Str && b.name === "error" && b.args.length === 2 ? `error ${show(b.args[0]!)}` : `ball ${show(b)}`;
      }
      m.undo(0);
      out.push(`${String(c.args[0])}.${i} ${sols.join(";")} | ${p.log.join(",")} | ${status}`);
    });
  }
  return out;
}
if (process.argv[2]) process.stdout.write(runCases(process.argv[2]).join("\n") + "\n");
