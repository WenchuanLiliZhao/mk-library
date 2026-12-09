/**
 * A closed class C that starts at c_0 = 3/8, for X = Y = [0, 1], f(x) = x/2, and g(y) = y/2.
 *
 * Y stands above and X below, each a faint reference line over [0, 1]. On X the pieces of C
 * are the closed segments [3/8 · 4^{-n}, 4^{-n}] for n = 0, 1, 2, 3. On Y the pieces are their
 * images under f, [3/16 · 4^{-n}, 1/2 · 4^{-n}]. Every piece takes the reading ink, whatever
 * its length. The maps of round n = 0 take the reading ink and those of round n = 1 the muted
 * ink. For those two rounds, a solid stroke of weight 0.85 runs from each endpoint of the piece
 * on X to the endpoint of its image on Y, and a stroke dashed 4 3, of the same weight, runs
 * from each endpoint of that image down to the endpoint of the next piece on X. Both have
 * heads. A round's strokes take that round's ink; the dash, not a further gray, distinguishes
 * g from f. Later rounds are pieces only. The letters X, Y, f, g, and C name the lines, the
 * maps, and the bold pieces on X. f stands on the solid stroke from 1 to 1/2, and g on the
 * dashed stroke from 1/2 to 1/4; each has a ground of the paper, so the stroke does not run
 * through the letter. X and Y stand further left than the usual gap, clear of the pieces that
 * gather at 0. The coordinates are 0, 3/8, and 1 on X, and 0, 1/2, and 1 on Y.
 */

import { Plate } from "../../../.agents/skills/figures/scripts/plate.mjs";

const plate = new Plate({
  name: "schroeder-bernstein-closed-class",
  title: "A closed class starting at 3/8",
});

const yY = 0;
const yX = 236;

plate.reference(yY);
plate.reference(yX);

for (let n = 0; n < 4; n += 1) {
  const factor = 4 ** -n;
  const x0 = (3 / 8) * factor;
  const x1 = factor;
  const y0 = (3 / 16) * factor;
  const y1 = (1 / 2) * factor;
  plate.segment(yX, x0, x1);
  plate.segment(yY, y0, y1);
  if (n > 1) continue;
  const ink = n === 0 ? "reading" : "muted";
  const next = 4 ** -(n + 1);
  plate.map(plate.at(x0), yX, plate.at(y0), yY, { ink, weight: 0.85 });
  plate.map(plate.at(x1), yX, plate.at(y1), yY, { ink, weight: 0.85 });
  plate.map(plate.at(y0), yY, plate.at((3 / 8) * next), yX, { ink, weight: 0.85, dash: "4 3" });
  plate.map(plate.at(y1), yY, plate.at(next), yX, { ink, weight: 0.85, dash: "4 3" });
}

/* The first pieces and their heads crowd the endpoint, so the names stand further left than the usual gap. */
plate.label("Y", plate.at(0), yY, { align: "right", side: "middle", gap: 16 });
plate.label("X", plate.at(0), yX, { align: "right", side: "middle", gap: 16 });
plate.label("C", plate.at((3 / 8 + 1) / 2), yX, { side: "above" });

plate.label("0", plate.at(0), yX, { role: "coordinate", side: "below", gap: 16 });
plate.label("\\frac{3}{8}", plate.at(3 / 8), yX, { role: "coordinate", side: "below", gap: 16 });
plate.label("1", plate.at(1), yX, { role: "coordinate", side: "below", gap: 16 });
plate.label("0", plate.at(0), yY, { role: "coordinate", side: "above", gap: 16 });
plate.label("\\frac{1}{2}", plate.at(1 / 2), yY, { role: "coordinate", side: "above", gap: 16 });
plate.label("1", plate.at(1), yY, { role: "coordinate", side: "above", gap: 16 });

const fLetter = pointOn([plate.at(1), yX], [plate.at(1 / 2), yY], 0.58);
const gLetter = pointOn([plate.at(1 / 2), yY], [plate.at(1 / 4), yX], 0.42);
plate.label("f", fLetter[0], fLetter[1], { side: "middle", ground: true });
plate.label("g", gLetter[0], gLetter[1], { side: "middle", ground: true });

await plate.write(new URL("./schroeder-bernstein-closed-class.svg", import.meta.url));

function pointOn(from, to, share) {
  return [from[0] + (to[0] - from[0]) * share, from[1] + (to[1] - from[1]) * share];
}
