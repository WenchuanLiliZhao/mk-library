/* Measures the width of formulas as MathJax sets them, for check 14 of check.py.

   Standard input:  {"macros": [{"name", "definition"}], "formulas": [{"tex", "display"}]}
   Standard output: a list of widths in em, in the order of the formulas; null for a
   formula that MathJax cannot set.

   MathJax is the dependency of the skill figures, installed in its scripts directory. */

import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const require = createRequire(new URL("../../figures/scripts/package.json", import.meta.url));
const { init } = require("@mathjax/src");

const { macros, formulas } = JSON.parse(readFileSync(0, "utf8"));

const table = {};
for (const { name, definition } of macros) {
  const arity = Math.max(0, ...[...definition.matchAll(/(?<!\\)#(\d)/g)].map((m) => Number(m[1])));
  table[name] = arity === 0 ? definition : [definition, arity];
}

const mj = await init({
  loader: { load: ["input/tex", "output/svg"] },
  tex: { macros: table },
  /* A formula is measured in one piece, so no line is broken for it. */
  output: { font: "mathjax-tex", fontCache: "local", linebreaks: { inline: false }, displayOverflow: "overflow" },
  startup: { typeset: false },
});

const widths = [];
for (const { tex, display } of formulas) {
  try {
    const html = mj.startup.adaptor.outerHTML(await mj.tex2svgPromise(tex, { display }));
    const box = html.match(/viewBox="([^"]+)"/);
    widths.push(html.includes("data-mjx-error") || !box ? null : Number(box[1].split(/\s+/)[2]) / 1000);
  } catch {
    widths.push(null);
  }
}
process.stdout.write(JSON.stringify(widths));
