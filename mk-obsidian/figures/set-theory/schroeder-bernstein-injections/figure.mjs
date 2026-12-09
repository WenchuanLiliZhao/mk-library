/**
 * X, Y, and the two injections, for the instance X = Y = [0, 1], f(x) = x/2, and g(y) = y/2.
 *
 * Each class is a horizontal line over [0, 1]. Y stands above and X below. The faint reference
 * lines are the two classes. Faint construction lines, dashed 2 3.5, join the endpoints t = 0
 * and the endpoints t = 1. f[X] = [0, 1/2] on Y and g[Y] = [0, 1/2] on X are segments in the
 * muted ink. D = (1/2, 1] on X is a segment in the reading ink, with a hollow dot at 1/2,
 * the endpoint that does not belong to D. The map f runs from X at t = 1 to Y at t = 1/2: it
 * is the map the figure is about, so it is solid, of weight 1.2, in the reading ink, with a
 * head. The map g runs from Y at t = 1 to X at t = 1/2: it is the second map, so it is dashed
 * 4 3, of weight 0.85, in the muted ink, with a head that stops at the rim of the hollow dot.
 * At t = 0 the values f(0) = 0 and g(0) = 0
 * lie on the left construction line, and those two arrows are not drawn again. The letters
 * X, Y, f, g, f[X], g[Y], and D name the classes and the maps. f stands on its solid stroke
 * and g on its dashed stroke, each on a ground of the paper, so the stroke does not run
 * through the letter. The two strokes cross at their midpoints, and neither letter is placed
 * there. The coordinates 0, 1/2, and 1 stand on both lines in the muted ink.
 */

import { Plate } from "../../../.agents/skills/figures/scripts/plate.mjs";

const plate = new Plate({
  name: "schroeder-bernstein-injections",
  title: "X and Y with the two injections",
});

const yY = 0;
const yX = 220;

plate.reference(yY);
plate.reference(yX);
plate.construction(plate.at(0), yY, plate.at(0), yX);
plate.construction(plate.at(1), yY, plate.at(1), yX);

plate.segment(yY, 0, 1 / 2, "muted");
plate.segment(yX, 0, 1 / 2, "muted");
plate.segment(yX, 1 / 2, 1, "reading");
plate.dot(plate.at(1 / 2), yX, { hollow: true });

plate.map(plate.at(1), yX, plate.at(1 / 2), yY, { ink: "reading", weight: 1.2 });
/* The head stops at the rim of the hollow dot, which would otherwise cover the tip. */
plate.map(plate.at(1), yY, plate.at(1 / 2), yX, { ink: "muted", weight: 0.85, dash: "4 3", trimEnd: 3.8 });

plate.label("Y", plate.at(0), yY, { align: "right", side: "middle" });
plate.label("X", plate.at(0), yX, { align: "right", side: "middle" });
plate.label("f[X]", plate.at(1 / 4), yY, { side: "below" });
plate.label("g[Y]", plate.at(1 / 4), yX, { side: "above" });
plate.label("D", plate.at(3 / 4), yX, { side: "above" });

for (const [y, side] of [
  [yY, "above"],
  [yX, "below"],
]) {
  plate.label("0", plate.at(0), y, { role: "coordinate", side, gap: 16 });
  plate.label("\\frac{1}{2}", plate.at(1 / 2), y, { role: "coordinate", side, gap: 16 });
  plate.label("1", plate.at(1), y, { role: "coordinate", side, gap: 16 });
}

/* The strokes cross at share 1/2, so the letters stand further along, f nearer Y and g nearer X. */
const fLetter = pointOn([plate.at(1), yX], [plate.at(1 / 2), yY], 0.64);
const gLetter = pointOn([plate.at(1), yY], [plate.at(1 / 2), yX], 0.66);
plate.label("f", fLetter[0], fLetter[1], { side: "middle", ground: true });
plate.label("g", gLetter[0], gLetter[1], { side: "middle", ground: true });

await plate.write(new URL("./schroeder-bernstein-injections.svg", import.meta.url));

function pointOn(from, to, share) {
  return [from[0] + (to[0] - from[0]) * share, from[1] + (to[1] - from[1]) * share];
}
