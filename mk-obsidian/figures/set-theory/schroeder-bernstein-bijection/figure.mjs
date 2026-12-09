/**
 * The bijection h = f restricted to A, together with g^{-1} restricted to X \ A.
 * The instance is X = Y = [0, 1], f(x) = x/2, and g(y) = y/2.
 *
 * Y stands above and X below. On X the pieces of A, (4^{-n}/2, 4^{-n}], are the reading ink,
 * and the gaps X \ A, (4^{-(n+1)}, 4^{-n}/2], are the muted ink. The two are segments of one
 * weight and they meet, so no endpoint dots are drawn; the point 0, which lies in X \ A, is a
 * muted dot. On Y the same intervals exchange inks: f[A] is the reading ink and
 * g^{-1}[X \ A] is the muted ink, and they tile Y, with a muted dot at 0. Pieces are drawn
 * for n = 0, 1, 2, 3 except where a piece would run into the dot at 0; those are left out,
 * and the tail vanishes. From the midpoints of the pieces of A for n = 0 and n = 1, a solid
 * stroke of weight 1.2 in the reading ink runs to the midpoint of the image under f
 * (3/4 to 3/8, and 3/16 to 3/32), with a head. From the midpoints of the gaps for n = 0 and
 * n = 1, a stroke dashed 4 3, of weight 1.2, in the muted ink runs to the midpoint of the
 * preimage under g (3/8 to 3/4, and 3/32 to 3/16), with a head. A vertical stroke of the same
 * dashed muted kind runs from 0 on X to 0 on Y; its ends stop at the rims of the two dots.
 * The letters name X, Y, A, X \ A, f[A], g^{-1}[X \ A], f, and g^{-1}. The coordinates
 * 0, 1/2, and 1 stand on both lines.
 */

import { Plate } from "../../../.agents/skills/figures/scripts/plate.mjs";

const plate = new Plate({
  name: "schroeder-bernstein-bijection",
  title: "The bijection h",
});

const yY = 0;
const yX = 228;
const dot = 3.2;

for (let n = 0; n < 4; n += 1) {
  const right = 4 ** -n;
  const middle = right / 2;
  const left = right / 4;
  if (plate.at(middle) >= plate.at(0) + dot + 2.5) {
    plate.segment(yX, middle, right, "reading");
    plate.segment(yY, middle, right, "muted");
  }
  if (plate.at(left) >= plate.at(0) + dot + 2.5) {
    plate.segment(yX, left, middle, "muted");
    plate.segment(yY, left, middle, "reading");
  }
}

plate.dot(plate.at(0), yX, { ink: "muted" });
plate.dot(plate.at(0), yY, { ink: "muted" });

plate.map(plate.at(3 / 4), yX, plate.at(3 / 8), yY, { ink: "reading", weight: 1.2 });
plate.map(plate.at(3 / 16), yX, plate.at(3 / 32), yY, { ink: "reading", weight: 1.2 });
plate.map(plate.at(3 / 8), yX, plate.at(3 / 4), yY, { ink: "muted", weight: 1.2, dash: "4 3" });
plate.map(plate.at(3 / 32), yX, plate.at(3 / 16), yY, { ink: "muted", weight: 1.2, dash: "4 3" });
plate.map(plate.at(0), yX, plate.at(0), yY, {
  ink: "muted",
  weight: 1.2,
  dash: "4 3",
  trimStart: dot,
  trimEnd: dot,
});

plate.label("Y", plate.at(0) - dot, yY, { align: "right", side: "middle" });
plate.label("X", plate.at(0) - dot, yX, { align: "right", side: "middle" });
plate.label("f[A]", plate.at(3 / 8), yY, { side: "above", gap: 32 });
plate.label("g^{-1}[X \\setminus A]", plate.at(3 / 4), yY, { side: "above", gap: 32 });
plate.label("X \\setminus A", plate.at(3 / 8), yX, { side: "below", gap: 32 });
plate.label("A", plate.at(3 / 4), yX, { side: "below", gap: 32 });

for (const [y, side] of [
  [yY, "above"],
  [yX, "below"],
]) {
  plate.label("0", plate.at(0), y, { role: "coordinate", side, gap: 10 });
  plate.label("\\frac{1}{2}", plate.at(1 / 2), y, { role: "coordinate", side, gap: 10 });
  plate.label("1", plate.at(1), y, { role: "coordinate", side, gap: 10 });
}

const fLetter = offset([plate.at(3 / 4), yX], [plate.at(3 / 8), yY], 0.62, 32, 1);
const gLetter = offset([plate.at(3 / 8), yX], [plate.at(3 / 4), yY], 0.62, 32, 1);
plate.label("f", fLetter[0], fLetter[1], { side: "middle" });
plate.label("g^{-1}", gLetter[0], gLetter[1], { side: "middle" });

await plate.write(new URL("./schroeder-bernstein-bijection.svg", import.meta.url));

function offset(from, to, share, distance, sign) {
  const x = from[0] + (to[0] - from[0]) * share;
  const y = from[1] + (to[1] - from[1]) * share;
  const dx = to[0] - from[0];
  const dy = to[1] - from[1];
  const length = Math.hypot(dx, dy);
  return [x + (-dy / length) * distance * sign, y + (dx / length) * distance * sign];
}
