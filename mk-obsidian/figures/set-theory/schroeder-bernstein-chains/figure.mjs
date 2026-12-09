/**
 * The four kinds of chain, without lengths or order, one row each. Points of X stand on the
 * lower level of a row and points of Y on the upper level, alternating from left to right, so
 * that f goes up and g goes down, as in the other figures. A stroke of f is solid. A stroke
 * of g is dashed 4 3. Every stroke has a head. The strokes that the bijection h uses are the
 * reading ink at weight 1.2; the others are the faint ink at weight 0.85. Points are dots in
 * the reading ink. A hollow dot is a point with no arrow into it.
 *
 * The first row starts at a hollow point of X labelled D, and h uses f. The second starts at
 * a hollow point of Y labelled Y \ Ran(f), and h uses g: those dashed strokes are the ones
 * in the reading ink, and h runs back along them. The third row is infinite in both directions
 * and never repeats, with an ellipsis at each end, and h uses g. The fourth row is a cycle of
 * two points of X and two of Y; the return from the last point of Y to the first point of X
 * is a curved stroke of g, and h uses g. The ellipsis is a formula label in the muted ink.
 * No row numbers and no words are drawn. The strokes stop at the rim of a dot, so the dot
 * does not cover the head.
 */

import { Plate } from "../../../.agents/skills/figures/scripts/plate.mjs";

const plate = new Plate({
  name: "schroeder-bernstein-chains",
  title: "The four kinds of chain",
});

const step = 76;
const rise = 52;
const filled = 3.2;
const hollowRim = 3.8;

chain({
  upper: 16,
  lower: 16 + rise,
  x0: 168,
  count: 6,
  startOn: "X",
  hollowStart: true,
  hUses: "f",
  cdots: "right",
  label: { tex: "D", at: "start" },
});

chain({
  upper: 156,
  lower: 156 + rise,
  x0: 188,
  count: 6,
  startOn: "Y",
  hollowStart: true,
  hUses: "g",
  cdots: "right",
  label: { tex: "Y \\setminus \\Ran(f)", at: "above" },
});

chain({
  upper: 292,
  lower: 292 + rise,
  x0: 196,
  count: 6,
  startOn: "X",
  hollowStart: false,
  hUses: "g",
  cdots: "both",
});

cycle(430);

await plate.write(new URL("./schroeder-bernstein-chains.svg", import.meta.url));

function chain({ upper, lower, x0, count, startOn, hollowStart, hUses, cdots, label }) {
  for (let i = 0; i < count; i += 1) {
    const onX = startOn === "X" ? i % 2 === 0 : i % 2 === 1;
    const x = x0 + i * step;
    const y = onX ? lower : upper;
    const hollow = hollowStart && i === 0;
    plate.dot(x, y, { hollow, ink: "reading" });
    if (i + 1 === count) continue;
    const x2 = x0 + (i + 1) * step;
    const y2 = onX ? upper : lower;
    const trimStart = hollow ? hollowRim : filled;
    const used = (onX && hUses === "f") || (!onX && hUses === "g");
    arrow(x, y, x2, y2, { up: onX, used, trimStart, trimEnd: filled });
  }
  const mid = (upper + lower) / 2;
  if (cdots === "right" || cdots === "both") {
    plate.label("\\cdots", x0 + count * step - 8, mid, { side: "middle", ink: "muted" });
  }
  if (cdots === "both") {
    plate.label("\\cdots", x0 - step + 8, mid, { side: "middle", ink: "muted" });
  }
  if (!label) return;
  const x = x0;
  const y = startOn === "X" ? lower : upper;
  if (label.at === "start") {
    plate.label(label.tex, x - hollowRim, y, { align: "right", side: "middle" });
  } else {
    plate.label(label.tex, x, y - hollowRim, { side: "above" });
  }
}

function cycle(upper) {
  const lower = upper + rise;
  const xs = [176, 312, 448, 584];
  const points = [
    [xs[0], lower],
    [xs[1], upper],
    [xs[2], lower],
    [xs[3], upper],
  ];
  for (const [x, y] of points) plate.dot(x, y, { ink: "reading" });
  arrow(xs[0], lower, xs[1], upper, { up: true, used: false, trimStart: filled, trimEnd: filled });
  arrow(xs[1], upper, xs[2], lower, { up: false, used: true, trimStart: filled, trimEnd: filled });
  arrow(xs[2], lower, xs[3], upper, { up: true, used: false, trimStart: filled, trimEnd: filled });
  plate.curve(
    [xs[3], upper],
    [xs[3] - 24, upper - 78],
    [xs[0] + 24, upper - 78],
    [xs[0], lower],
    { ink: "reading", weight: 1.2, dash: "4 3", trimStart: filled, trimEnd: filled },
  );
}

function arrow(x1, y1, x2, y2, { up, used, trimStart, trimEnd }) {
  plate.map(x1, y1, x2, y2, {
    ink: used ? "reading" : "faint",
    weight: used ? 1.2 : 0.85,
    dash: up ? null : "4 3",
    trimStart,
    trimEnd,
  });
}
