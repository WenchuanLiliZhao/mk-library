/**
 * The least closed class A, and a closed class C that still contains the endpoints A omits.
 * The instance is X = [0, 1], f(x) = x/2, and g(y) = y/2, and only the line X is drawn.
 *
 * A is the pieces (4^{-n}/2, 4^{-n}] in the reading ink, each with a hollow dot at its open
 * left end. C, the closed class with c_0 = 1/2, is drawn parallel to X and 20 px above it:
 * the pieces [4^{-n}/2, 4^{-n}] in the muted ink, with a filled dot at each left endpoint,
 * the points 1/2, 1/8, 1/32, … that C has and A lacks. The gaps X \ A between those pieces,
 * and the point 0, are the faint ink on the line X, at the same weight as A, so the line is
 * one segment divided by ink. Pieces are drawn for n = 0, 1, 2. The piece for n = 3 is about
 * 4 px, shorter than a hollow dot, and its left end meets the dot at 0, so it is left out and
 * the rest vanishes toward 0. X names the line. A names the reading pieces, C the muted pieces
 * above them, and X \ A the faint gap (1/4, 1/2]. The coordinates 0, 1/4, 1/2, and 1 stand
 * below the line.
 */

import { Plate } from "../../../.agents/skills/figures/scripts/plate.mjs";

const plate = new Plate({
  name: "schroeder-bernstein-least-closed-class",
  title: "The least closed class A",
});

const yX = 0;
const yC = -20;

for (let n = 0; n < 3; n += 1) {
  const right = 4 ** -n;
  const left = right / 2;
  plate.segment(yX, left, right, "reading");
  plate.dot(plate.at(left), yX, { hollow: true });
  plate.segment(yC, left, right, "muted");
  plate.dot(plate.at(left), yC, { ink: "muted" });
  plate.segment(yX, right / 4, left, "faint");
}

plate.dot(plate.at(0), yX, { ink: "faint" });

plate.label("X", plate.at(0) - 3.2, yX, { align: "right", side: "middle" });
plate.label("C", plate.at(3 / 4), yC, { side: "above" });
plate.label("A", plate.at(3 / 4), yX, { side: "below", gap: 34 });
plate.label("X \\setminus A", plate.at(3 / 8), yX, { side: "below", gap: 34 });

plate.label("0", plate.at(0), yX, { role: "coordinate", side: "below", gap: 9 });
plate.label("\\frac{1}{4}", plate.at(1 / 4), yX, { role: "coordinate", side: "below", gap: 9 });
plate.label("\\frac{1}{2}", plate.at(1 / 2), yX, { role: "coordinate", side: "below", gap: 9 });
plate.label("1", plate.at(1), yX, { role: "coordinate", side: "below", gap: 9 });

await plate.write(new URL("./schroeder-bernstein-least-closed-class.svg", import.meta.url));
