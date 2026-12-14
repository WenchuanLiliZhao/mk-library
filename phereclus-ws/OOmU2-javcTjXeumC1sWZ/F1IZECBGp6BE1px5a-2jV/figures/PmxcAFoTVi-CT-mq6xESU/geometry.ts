/* Gluing: the geometry.

   Each drawing is a set of SVG paths in view box units, computed once. The flat pieces and the polar plane
   are drawn from their coordinates directly. The torus is the surface

     p(u, v) = ((R + r sin v) cos(u + u0), (R + r sin v) sin(u + u0), r cos v),   u, v in [0, 2 pi),

   so that v = 0 is the top circle and u = 0 is a meridian turned by the offset from the front. Its outward
   normal is n(u, v) = (sin v cos(u + u0), sin v sin(u + u0), cos v). The view is a parallel projection
   along the unit vector e toward the eye, from the front at the elevation of the design config. A point of
   the surface is seen when n . e > 0 and the ray from it toward the eye meets the surface nowhere else; the
   ray is traced against the signed distance of the torus, | (|(x, y)| - R, z) | - r. The outline is the
   set where n . e = 0. Writing n . e = A sin v + B cos v with A = -sin(u + u0) cos(elevation) and
   B = sin(elevation), the outline is v = atan2(-B, A) and that value plus pi, for every u. */

import { layout, polar, torus, unit, view, weight } from "./design-config";

export type Point = [number, number];
type Vec = [number, number, number];

const TAU = 2 * Math.PI;
const radians = (degrees: number) => (degrees * Math.PI) / 180;
const f = (n: number) => n.toFixed(2);

function line(points: Point[]): string {
    return points.map(([x, y], i) => `${i ? "L" : "M"}${f(x)} ${f(y)}`).join("");
}

/* The runs of consecutive kept points, each as one subpath. */

function runs(points: Point[], keep: boolean[]): string {
    let out = "";
    let run: Point[] = [];
    points.forEach((point, i) => {
        if (keep[i]) {
            run.push(point);
            return;
        }
        if (run.length > 1) out += line(run);
        run = [];
    });
    if (run.length > 1) out += line(run);
    return out;
}

/* A head centred on a point and pointing along a direction on the plate. */

function head(at: Point, direction: Point, long: number, half: number): string {
    const norm = Math.hypot(direction[0], direction[1]) || 1;
    const ux = direction[0] / norm;
    const uy = direction[1] / norm;
    const tip: Point = [at[0] + (ux * long) / 2, at[1] + (uy * long) / 2];
    const bx = tip[0] - ux * long;
    const by = tip[1] - uy * long;
    return `M${f(tip[0])} ${f(tip[1])}L${f(bx - uy * half)} ${f(by + ux * half)}L${f(bx + uy * half)} ${f(by - ux * half)}Z`;
}

/* One head, or two heads one gap apart, centred on a point. */

function mark(at: Point, direction: Point, count: 1 | 2): string {
    const long = weight.mark.long * unit;
    const half = weight.mark.half * unit;
    if (count === 1) return head(at, direction, long, half);
    const norm = Math.hypot(direction[0], direction[1]) || 1;
    const shift = (weight.mark.gap * unit) / 2;
    const dx = (direction[0] / norm) * shift;
    const dy = (direction[1] / norm) * shift;
    return head([at[0] - dx, at[1] - dy], direction, long, half) + head([at[0] + dx, at[1] + dy], direction, long, half);
}

export type Drawing = {
    net: string;
    rim: string;
    seam: string;
    hidden: string;
    marks: string;
    collapse: string;
    origin?: Point;
};

/* The arrow from a flat piece to what it becomes. */

export function transform(): { shaft: string; head: string } {
    const { from, to, y } = layout.transform;
    const long = weight.transformHead.long * unit;
    const half = weight.transformHead.half * unit;
    const shaftEnd = to - 0.7 * long;
    return {
        shaft: `M${f(from)} ${f(y)}L${f(shaftEnd)} ${f(y)}`,
        head: `M${f(to)} ${f(y)}L${f(to - long)} ${f(y - half)}L${f(to - long)} ${f(y + half)}Z`,
    };
}

/* The fade of the polar net, from full strength at the fade radius to nothing at the reach. */

export function fade(radius: number): number {
    const { fadeFrom, reach } = polar;
    if (radius <= fadeFrom) return 1;
    if (radius >= reach) return 0;
    return 0.5 * (1 + Math.cos((Math.PI * (radius - fadeFrom)) / (reach - fadeFrom)));
}

/* The stops of that fade, as offsets from the origin to the reach. */

export function fadeStops(count = 12): { offset: number; opacity: number }[] {
    const { fadeFrom, reach } = polar;
    const stops = [{ offset: 0, opacity: 1 }];
    for (let i = 0; i <= count; i += 1) {
        const radius = fadeFrom + ((reach - fadeFrom) * i) / count;
        stops.push({ offset: radius / reach, opacity: fade(radius) });
    }
    return stops;
}

/* The strip [0, 2 pi] x [0, reach]: the angle runs to the right and the radius upward. Its vertical edges
   are glued, and its lower edge, the radius zero, is shrunk to a point. */

export function strip(): Drawing & { bottom: number; top: number } {
    const { left, top, size } = layout.flat;
    const { divisions, reach } = polar;
    const bottom = top + size;
    const at = (angle: number, radius: number): Point => [left + (size * angle) / TAU, bottom - (size * radius) / reach];
    let net = "";
    for (let k = 1; k < divisions; k += 1) net += line([at((TAU * k) / divisions, 0), at((TAU * k) / divisions, reach)]);
    for (let radius = 1; radius <= reach; radius += 1) net += line([at(0, radius), at(TAU, radius)]);
    const seam = line([at(0, 0), at(0, reach)]) + line([at(TAU, 0), at(TAU, reach)]);
    const up: Point = [0, -1];
    const marks = mark(at(0, polar.mark), up, 1) + mark(at(TAU, polar.mark), up, 1);
    return { net, rim: "", seam, hidden: "", marks, collapse: line([at(0, 0), at(TAU, 0)]), bottom, top };
}

/* The plane in polar coordinates: each vertical line of the strip becomes a ray, each horizontal line a
   circle, the glued edges the ray of angle zero, and the lower edge the origin. */

export function plane(): Drawing {
    const [cx, cy] = layout.plane.centre;
    const s = layout.plane.scale;
    const { divisions, reach } = polar;
    const at = (angle: number, radius: number): Point => [cx + s * radius * Math.cos(angle), cy - s * radius * Math.sin(angle)];
    let net = "";
    for (let k = 1; k < divisions; k += 1) net += line([at((TAU * k) / divisions, 0), at((TAU * k) / divisions, reach)]);
    for (let radius = 1; radius <= reach; radius += 1) {
        const ring: Point[] = [];
        for (let i = 0; i <= 160; i += 1) ring.push(at((TAU * i) / 160, radius));
        net += line(ring) + "Z";
    }
    const seam = line([at(0, 0), at(0, reach)]);
    const marks = mark(at(0, polar.mark), [1, 0], 1);
    return { net, rim: "", seam, hidden: "", marks, collapse: "", origin: [cx, cy] };
}

/* The square [0, 2 pi] x [0, 2 pi]: u runs to the right and v upward. Its vertical edges are glued to
   each other, and so are its horizontal edges. */

export function square(): Drawing {
    const { left, top, size } = layout.flat;
    const { divisions } = torus;
    const bottom = top + size;
    const at = (u: number, v: number): Point => [left + (size * u) / TAU, bottom - (size * v) / TAU];
    let net = "";
    for (let k = 1; k < divisions; k += 1) {
        const t = (TAU * k) / divisions;
        net += line([at(t, 0), at(t, TAU)]) + line([at(0, t), at(TAU, t)]);
    }
    const seam = line([at(0, 0), at(TAU, 0), at(TAU, TAU), at(0, TAU)]) + "Z";
    const up: Point = [0, -1];
    const right: Point = [1, 0];
    const marks =
        mark(at(0, Math.PI), up, 1) +
        mark(at(TAU, Math.PI), up, 1) +
        mark(at(Math.PI, 0), right, 2) +
        mark(at(Math.PI, TAU), right, 2);
    return { net, rim: "", seam, hidden: "", marks, collapse: "" };
}

/* The torus: each vertical line of the square becomes a meridian, each horizontal line a parallel, the
   glued vertical edges the meridian u = 0, and the glued horizontal edges the top circle v = 0. */

export function torusDrawing(): Drawing {
    const { core: R, tube: r, divisions, samples } = torus;
    const [cx, cy] = layout.torus.centre;
    const s = layout.torus.scale;
    const elevation = radians(view.elevation);
    const eye: Vec = [0, -Math.cos(elevation), Math.sin(elevation)];
    const up: Vec = [0, Math.sin(elevation), Math.cos(elevation)];
    const u0 = radians(torus.offset) - Math.PI / 2;
    const reach = 4 * (R + r);

    const dot = (a: Vec, b: Vec) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    const at = (u: number, v: number): Vec => {
        const rho = R + r * Math.sin(v);
        return [rho * Math.cos(u + u0), rho * Math.sin(u + u0), r * Math.cos(v)];
    };
    const normal = (u: number, v: number): Vec => [
        Math.sin(v) * Math.cos(u + u0),
        Math.sin(v) * Math.sin(u + u0),
        Math.cos(v),
    ];
    const distance = (p: Vec) => Math.hypot(Math.hypot(p[0], p[1]) - R, p[2]) - r;
    const screen = (p: Vec): Point => [cx + s * p[0], cy - s * dot(p, up)];

    /* The ray from a point toward the eye, begun just off the surface, meets the surface again. */
    const blocked = (p: Vec, n: Vec): boolean => {
        const q: Vec = [p[0] + n[0] * 1e-3, p[1] + n[1] * 1e-3, p[2] + n[2] * 1e-3];
        let t = 2e-3;
        for (let i = 0; i < 4000; i += 1) {
            const d = distance([q[0] + eye[0] * t, q[1] + eye[1] * t, q[2] + eye[2] * t]);
            if (d < 1e-6) return true;
            t += Math.max(d, 2e-3);
            if (t > reach) return false;
        }
        return false;
    };
    const seen = (u: number, v: number) => {
        const n = normal(u, v);
        return dot(n, eye) > 0 && !blocked(at(u, v), n);
    };

    const sample = (curve: (t: number) => [number, number]) => {
        const points: Point[] = [];
        const visible: boolean[] = [];
        for (let i = 0; i <= samples; i += 1) {
            const [u, v] = curve((TAU * i) / samples);
            points.push(screen(at(u, v)));
            visible.push(seen(u, v));
        }
        return { points, visible };
    };

    let net = "";
    let seam = "";
    let hidden = "";
    for (let k = 0; k < divisions; k += 1) {
        const t = (TAU * k) / divisions;
        const meridian = sample((v) => [t, v]);
        const parallel = sample((u) => [u, t]);
        if (k === 0) {
            seam += runs(meridian.points, meridian.visible) + runs(parallel.points, parallel.visible);
            hidden +=
                runs(meridian.points, meridian.visible.map((x) => !x)) +
                runs(parallel.points, parallel.visible.map((x) => !x));
        } else {
            net += runs(meridian.points, meridian.visible) + runs(parallel.points, parallel.visible);
        }
    }

    let rim = "";
    for (const shift of [0, Math.PI]) {
        const points: Point[] = [];
        const visible: boolean[] = [];
        for (let i = 0; i <= samples; i += 1) {
            const u = (TAU * i) / samples;
            const v = Math.atan2(-Math.sin(elevation), -Math.sin(u + u0) * Math.cos(elevation)) + shift;
            points.push(screen(at(u, v)));
            visible.push(!blocked(at(u, v), normal(u, v)));
        }
        rim += runs(points, visible);
    }

    const along = (u: number, v: number, du: number, dv: number): Point => {
        const a = screen(at(u, v));
        const b = screen(at(u + du * 1e-3, v + dv * 1e-3));
        return [b[0] - a[0], b[1] - a[1]];
    };
    const vm = radians(torus.meridianMark);
    const um = radians(torus.parallelMark);
    const marks = mark(screen(at(0, vm)), along(0, vm, 0, 1), 1) + mark(screen(at(um, 0)), along(um, 0, 1, 0), 2);

    return { net, rim, seam, hidden, marks, collapse: "" };
}
