/**
 * Two figures of one instance. The instance is m = n = 2, so f(x) = x/2 and g(y) = y/2.
 * a is the right endpoint of X and b is the right endpoint of Y. Both classes are drawn on
 * the parameter interval [0, 1], so a and b stand at parameter 1, and the instance places
 * f(a) and g(b) at the fraction 1/2. Those two marks are staggered by delta pixels, g(b) to
 * the left of the midline on X and f(a) to the right of it on Y, so that two marks the
 * instance places at the same fraction do not share a vertical line. The stagger is visual.
 * Segment ends and arrow heads use the staggered parameters. Later breaks of the iterates
 * stay on the parameter grid 1/4, 1/8, 1/16, and so on.
 *
 * schroeder-bernstein-segments. Y stands above and X below. The faint reference lines are
 * the two classes. Faint construction lines, dashed 2 3.5, join the endpoints at parameter
 * 0 and the endpoints at parameter 1. f[X] on Y and g[Y] on X are segments in the muted
 * ink, from 0 to the staggered f(a) and from 0 to the staggered g(b). D on X is the segment
 * from that g(b) to a, in the reading ink, with a hollow dot at g(b), the endpoint that
 * does not belong to D. The map f runs from X at a to Y at f(a): it is the map the figure
 * is about, so it is solid, of weight 1.2, in the reading ink, with a head. The map g runs
 * from Y at b to X at g(b): it is the second map, so it is dashed 4 3, of weight 0.85, in
 * the muted ink, with a head that stops at the rim of the hollow dot. The letters X, Y, f,
 * g, f[X], g[Y], and D name the classes and the maps. f stands on its solid stroke and g
 * on its dashed stroke, each on a ground of the paper, past the crossing, f nearer Y and
 * g nearer X. The coordinates are 0, g(b), and a on X, and 0, f(a), and b on Y.
 *
 * schroeder-bernstein-iterates. The same two reference lines and the same coordinates.
 * A on X and f[A] on Y are successive segments in the reading ink, with no hollow dots.
 * On X the piece of index n is (4^{-n}/2, 4^{-n}], except that the piece n = 0 begins at
 * the staggered g(b) rather than at 1/2. On Y the piece of index n is (4^{-(n+1)}, 4^{-n}/2],
 * except that the piece n = 0 ends at the staggered f(a) rather than at 1/2. The pieces
 * n = 0, 1, 2 are drawn. Each piece for n = 3 is shorter than a dot, so it is left out,
 * and no arrow is drawn to a piece that is left out. A names the first piece on X and
 * f[A] the first piece on Y. The map f is the solid stroke of the segments figure, of
 * weight 1.2: from each end of a drawn piece of A to the corresponding end of the piece
 * of f[A] with the same index. Thus a goes to the staggered f(a), the staggered g(b)
 * goes to the left end of the first piece of f[A], and g(f(a)) goes to the right end of
 * the next piece. Later images stay on the parameter grid. The map g is the dashed
 * stroke of the segments figure: from b on Y to g(b) on X, and, for the first two
 * pieces of f[A], from each end to the end of the next piece of A. The later image of
 * the staggered f(a) is drawn at the right end of that next piece. f stands on the
 * stroke from a to f(a) and g on the stroke from b to g(b), each on a ground of the
 * paper, past their crossing, f nearer Y and g nearer X.
 */

import { Plate } from "../../../.agents/skills/figures/scripts/plate.mjs";

const yY = 0;
const yX = 220;
const half = 1 / 2;
const delta = 14;

const segments = new Plate({
  name: "schroeder-bernstein-segments",
  title: "X and Y with the two injections",
});
const iterates = new Plate({
  name: "schroeder-bernstein-iterates",
  title: "The pieces of A and of f[A]",
});

/* Plate maps [0, 1] onto [70, 630]. */
const span = segments.span[1] - segments.span[0];
const tGb = half - delta / span;
const tFa = half + delta / span;

segments.reference(yY);
segments.reference(yX);
segments.construction(segments.at(0), yY, segments.at(0), yX);
segments.construction(segments.at(1), yY, segments.at(1), yX);

segments.segment(yY, 0, tFa, "muted");
segments.segment(yX, 0, tGb, "muted");
segments.segment(yX, tGb, 1, "reading");
segments.dot(segments.at(tGb), yX, { hollow: true });

segments.map(segments.at(1), yX, segments.at(tFa), yY, { ink: "reading", weight: 1.2 });
/* The head stops at the rim of the hollow dot, which would otherwise cover the tip. */
segments.map(segments.at(1), yY, segments.at(tGb), yX, {
  ink: "muted",
  weight: 0.85,
  dash: "4 3",
  trimEnd: 3.8,
});

segments.label("f[X]", segments.at(1 / 4), yY, { side: "below" });
segments.label("g[Y]", segments.at(1 / 4), yX, { side: "above" });
segments.label("D", segments.at(3 / 4), yX, { side: "above" });

/* The strokes cross off their midpoints, so the letters stand further along. */
const fLetter = pointOn([segments.at(1), yX], [segments.at(tFa), yY], 0.64);
const gLetter = pointOn([segments.at(1), yY], [segments.at(tGb), yX], 0.66);
segments.label("f", fLetter[0], fLetter[1], { side: "middle", ground: true });
segments.label("g", gLetter[0], gLetter[1], { side: "middle", ground: true });

endpoints(segments);

iterates.reference(yY);
iterates.reference(yX);

/* A dot has radius 3.2, so a piece shorter than its diameter is left out. */
const dot = 6.4;
for (let n = 0; n <= 3; n += 1) {
  const power = 4 ** -n;
  const leftX = n === 0 ? tGb : power / 2;
  const rightX = power;
  const leftY = 4 ** -(n + 1);
  const rightY = n === 0 ? tFa : power / 2;
  if (n < 3 || iterates.at(rightX) - iterates.at(leftX) > dot) {
    iterates.segment(yX, leftX, rightX);
  }
  if (n < 3 || iterates.at(rightY) - iterates.at(leftY) > dot) {
    iterates.segment(yY, leftY, rightY);
  }
}

/* f is solid, as on the segments plate. The head meets the class segment at its end.
   Later images of the staggered endpoints stay on the parameter grid. */
const solid = { ink: "reading", weight: 1.2, trimStart: 2, trimEnd: 2 };
for (let n = 0; n <= 2; n += 1) {
  const xRight = 4 ** -n;
  const xLeft = n === 0 ? tGb : xRight / 2;
  const yRight = n === 0 ? tFa : xRight / 2;
  const yLeft = 4 ** -(n + 1);
  iterates.map(iterates.at(xLeft), yX, iterates.at(yLeft), yY, solid);
  iterates.map(iterates.at(xRight), yX, iterates.at(yRight), yY, solid);
}
const fOnIterates = pointOn([iterates.at(1), yX], [iterates.at(tFa), yY], 0.64);
iterates.label("f", fOnIterates[0], fOnIterates[1], { side: "middle", ground: true });

/* g is dashed, as on the segments plate. The head meets the class segment at its end. */
const dash = { ink: "muted", weight: 0.85, dash: "4 3", trimStart: 2, trimEnd: 2 };
iterates.map(iterates.at(1), yY, iterates.at(tGb), yX, dash);
for (const n of [0, 1]) {
  const yRight = n === 0 ? tFa : 4 ** -n / 2;
  const yLeft = 4 ** -(n + 1);
  const xRight = 4 ** -(n + 1);
  const xLeft = xRight / 2;
  iterates.map(iterates.at(yRight), yY, iterates.at(xRight), yX, dash);
  iterates.map(iterates.at(yLeft), yY, iterates.at(xLeft), yX, dash);
}
const gOnIterates = pointOn([iterates.at(1), yY], [iterates.at(tGb), yX], 0.66);
iterates.label("g", gOnIterates[0], gOnIterates[1], { side: "middle", ground: true });

iterates.label("A", iterates.at((tGb + 1) / 2), yX, { side: "above" });
iterates.label("f[A]", iterates.at((1 / 4 + tFa) / 2), yY, { side: "below" });
endpoints(iterates);

await segments.write(new URL("./schroeder-bernstein-segments.svg", import.meta.url));
await iterates.write(new URL("./schroeder-bernstein-iterates.svg", import.meta.url));

function endpoints(plate) {
  plate.label("Y", plate.at(0), yY, { align: "right", side: "middle" });
  plate.label("X", plate.at(0), yX, { align: "right", side: "middle" });
  plate.label("0", plate.at(0), yY, { role: "coordinate", side: "above", gap: 16 });
  plate.label("f(a)", plate.at(tFa), yY, { role: "coordinate", side: "above", gap: 16 });
  plate.label("b", plate.at(1), yY, { role: "coordinate", side: "above", gap: 16 });
  plate.label("0", plate.at(0), yX, { role: "coordinate", side: "below", gap: 16 });
  plate.label("g(b)", plate.at(tGb), yX, { role: "coordinate", side: "below", gap: 16 });
  plate.label("a", plate.at(1), yX, { role: "coordinate", side: "below", gap: 16 });
}

function pointOn(from, to, share) {
  return [from[0] + (to[0] - from[0]) * share, from[1] + (to[1] - from[1]) * share];
}
