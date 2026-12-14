/* A plate for one still figure: a 700 px SVG, inks as theme variables, marks in the
   order of config/style.md, and formula labels set by MathJax in mathjax-tex.

   A figure imports this module, draws in the coordinates of its instance, and calls write.
   Two runs write the same bytes. The SVG has no background and no style element. */

import { writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const WIDTH = 700;
const PAD = 24;
const GAP = 5;
const GROUND = 1.6;
const HEAD_LONG = 7.5;
const HEAD_HALF = 2.6;
/* The shaft stops seven tenths of the head length before the tip, as the Phereclus plate does,
   so the butt cap lies inside the triangle. */
const HEAD_STOP = 0.7;
const DOT_R = 3.2;
const HOLLOW_STROKE = 1.2;
const LETTER = 15;
const COORDINATE = 13;

const INK = {
  reading: "var(--mk-figure-ink, #1f1f1f)",
  muted: "var(--mk-figure-ink-muted, #858585)",
  faint: "var(--mk-figure-ink-faint, #adadad)",
  paper: "var(--mk-figure-paper, #ffffff)",
};

const LAYERS = ["reference", "construction", "map", "class", "dot", "letter"];

let mathjaxPromise;

function mathjax() {
  if (!mathjaxPromise) {
    mathjaxPromise = import("@mathjax/src").then(({ init }) =>
      init({
        loader: { load: ["input/tex", "output/svg"] },
        tex: {
          packages: { "[+]": ["ams"] },
          /* latex-macros-preamble defines \Ran as \operatorname{ran}. */
          macros: { Ran: "\\operatorname{ran}" },
        },
        output: {
          font: "mathjax-tex",
          fontCache: "local",
          linebreaks: { inline: false },
        },
      }),
    );
  }
  return mathjaxPromise;
}

function num(n) {
  if (!Number.isFinite(n)) throw new Error(`a coordinate is not finite: ${n}`);
  const rounded = Math.round(n * 1000) / 1000;
  if (rounded === 0) return "0";
  const text = rounded.toFixed(3).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
  return text === "-0" ? "0" : text;
}

function esc(text) {
  return text.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
}

function inkOf(name) {
  if (!INK[name]) throw new Error(`unknown ink ${name}`);
  return name;
}

function compose(m, n) {
  return [m[0] * n[0], m[1] * n[1], m[0] * n[2] + m[2], m[1] * n[3] + m[3]];
}

/* SVG applies the rightmost transform to the point first. Walking the list left to right and
   composing each new transform on the right reproduces that order. Only translate and scale
   occur in MathJax's SVG. */
function transformOf(text) {
  let m = [1, 1, 0, 0];
  if (!text) return m;
  for (const match of text.matchAll(/(\w+)\(([^)]*)\)/g)) {
    const name = match[1];
    const v = match[2].trim().split(/[\s,]+/).filter(Boolean).map(Number);
    if (name === "translate") m = compose(m, [1, 1, v[0] ?? 0, v[1] ?? 0]);
    else if (name === "scale") m = compose(m, [v[0] ?? 1, v[1] ?? v[0] ?? 1, 0, 0]);
    else throw new Error(`a label uses the transform ${name}, which is not read`);
  }
  return m;
}

function matrixAttr(m) {
  const [sx, sy, tx, ty] = m;
  if (Math.abs(sx - 1) < 1e-9 && Math.abs(sy - 1) < 1e-9 && Math.abs(tx) < 1e-9 && Math.abs(ty) < 1e-9) return "";
  return ` transform="translate(${num(tx)} ${num(ty)}) scale(${num(sx)} ${num(sy)})"`;
}

function fillStyle(ink) {
  return `fill: ${INK[inkOf(ink)]}`;
}

function strokeStyle(ink, weight, dash, offset) {
  const parts = [
    `stroke: ${INK[inkOf(ink)]}`,
    `stroke-width: ${num(weight)}`,
    "stroke-linecap: butt",
    "fill: none",
  ];
  if (dash) {
    parts.push(`stroke-dasharray: ${dash.replace(" ", ", ")}`);
    if (offset) parts.push(`stroke-dashoffset: ${num(offset)}`);
  }
  return parts.join("; ");
}

/* A positive dash offset starts that far into the pattern. Choose it so the stroke ends in
   the middle of a dash and therefore meets the head. */
function dashOffset(length, dash) {
  const parts = dash.split(/[\s,]+/).map(Number);
  const cycle = parts.reduce((sum, part) => sum + part, 0);
  const dashLen = parts[0];
  let offset = (dashLen * 0.55 - length) % cycle;
  if (offset < 0) offset += cycle;
  return offset;
}

function boundsOfSegment(x1, y1, x2, y2, weight) {
  const pad = weight / 2;
  return [Math.min(x1, x2) - pad, Math.min(y1, y2) - pad, Math.max(x1, x2) + pad, Math.max(y1, y2) + pad];
}

function include(box, item) {
  box[0] = Math.min(box[0], item[0]);
  box[1] = Math.min(box[1], item[1]);
  box[2] = Math.max(box[2], item[2]);
  box[3] = Math.max(box[3], item[3]);
}

function headPoints(tipX, tipY, ux, uy) {
  const baseX = tipX - ux * HEAD_LONG;
  const baseY = tipY - uy * HEAD_LONG;
  const px = -uy * HEAD_HALF;
  const py = ux * HEAD_HALF;
  return [
    [tipX, tipY],
    [baseX + px, baseY + py],
    [baseX - px, baseY - py],
  ];
}

function pointsBox(points, pad = 0) {
  const xs = points.map((p) => p[0]);
  const ys = points.map((p) => p[1]);
  return [Math.min(...xs) - pad, Math.min(...ys) - pad, Math.max(...xs) + pad, Math.max(...ys) + pad];
}

function lerp(a, b, t) {
  return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
}

function cubicAt(p, t) {
  const u = 1 - t;
  const uu = u * u;
  const tt = t * t;
  return [
    uu * u * p[0][0] + 3 * uu * t * p[1][0] + 3 * u * tt * p[2][0] + tt * t * p[3][0],
    uu * u * p[0][1] + 3 * uu * t * p[1][1] + 3 * u * tt * p[2][1] + tt * t * p[3][1],
  ];
}

function cubicDeriv(p, t) {
  const u = 1 - t;
  return [
    3 * u * u * (p[1][0] - p[0][0]) + 6 * u * t * (p[2][0] - p[1][0]) + 3 * t * t * (p[3][0] - p[2][0]),
    3 * u * u * (p[1][1] - p[0][1]) + 6 * u * t * (p[2][1] - p[1][1]) + 3 * t * t * (p[3][1] - p[2][1]),
  ];
}

function splitLeft(p, t) {
  const a = lerp(p[0], p[1], t);
  const b = lerp(p[1], p[2], t);
  const c = lerp(p[2], p[3], t);
  const d = lerp(a, b, t);
  const e = lerp(b, c, t);
  return [p[0], a, d, lerp(d, e, t)];
}

function splitRight(p, t) {
  const a = lerp(p[0], p[1], t);
  const b = lerp(p[1], p[2], t);
  const c = lerp(p[2], p[3], t);
  const d = lerp(a, b, t);
  const e = lerp(b, c, t);
  return [lerp(d, e, t), e, c, p[3]];
}

function subcurve(p, t0, t1) {
  let curve = p;
  let end = t1;
  if (t0 > 0) {
    curve = splitRight(curve, t0);
    end = (t1 - t0) / (1 - t0);
  }
  if (end < 1) curve = splitLeft(curve, end);
  return curve;
}

function arcLengths(p, steps = 96) {
  const lengths = [0];
  let previous = cubicAt(p, 0);
  for (let i = 1; i <= steps; i += 1) {
    const point = cubicAt(p, i / steps);
    lengths.push(lengths[i - 1] + Math.hypot(point[0] - previous[0], point[1] - previous[1]));
    previous = point;
  }
  return lengths;
}

function parameterAt(lengths, target) {
  const steps = lengths.length - 1;
  const total = lengths[steps];
  const goal = Math.min(Math.max(target, 0), total);
  let i = 1;
  while (i < steps && lengths[i] < goal) i += 1;
  const span = lengths[i] - lengths[i - 1];
  const share = span > 0 ? (goal - lengths[i - 1]) / span : 0;
  return (i - 1 + share) / steps;
}

function linePath(x1, y1, x2, y2, style) {
  return `<path d="M ${num(x1)} ${num(y1)} L ${num(x2)} ${num(y2)}" style="${style}"/>`;
}

function cubicPath(curve, style) {
  const [p0, p1, p2, p3] = curve;
  const d = `M ${num(p0[0])} ${num(p0[1])} C ${num(p1[0])} ${num(p1[1])} ${num(p2[0])} ${num(p2[1])} ${num(p3[0])} ${num(p3[1])}`;
  return `<path d="${d}" style="${style}"/>`;
}

function polygon(points, ink) {
  const body = points.map((p) => `${num(p[0])},${num(p[1])}`).join(" ");
  return `<polygon points="${body}" style="${fillStyle(ink)}"/>`;
}

async function setLabel(mj, tex) {
  const adaptor = mj.startup.adaptor;
  const container = await mj.tex2svgPromise(tex, { display: false });
  const html = adaptor.outerHTML(container);
  if (html.includes("merror") || html.includes("data-mjx-error")) {
    throw new Error(`MathJax could not set ${tex}`);
  }
  let svg = null;
  for (const child of adaptor.childNodes(container)) {
    if (String(adaptor.kind(child)).toLowerCase() === "svg") svg = child;
  }
  if (!svg) throw new Error(`MathJax returned no svg for ${tex}`);
  const [, top = 0, width = 0, height = 0] = (adaptor.getAttribute(svg, "viewBox") ?? "").trim().split(/\s+/).map(Number);
  const shapes = new Map();
  const parts = [];
  const walk = (node, outer) => {
    const kind = String(adaptor.kind(node)).toLowerCase();
    if (kind === "#text" || kind === "#comment") return;
    if (kind === "path" && adaptor.getAttribute(node, "id")) {
      const id = adaptor.getAttribute(node, "id");
      const d = adaptor.getAttribute(node, "d") ?? "";
      const key = id.replace(/^MJX-\d+-/, "");
      if (shapes.has(key) && shapes.get(key) !== d) throw new Error(`the glyph ${key} differs between labels`);
      shapes.set(key, d);
      return;
    }
    const matrix = kind === "svg" ? outer : compose(outer, transformOf(adaptor.getAttribute(node, "transform")));
    if (kind === "use") {
      const href = adaptor.getAttribute(node, "href") ?? adaptor.getAttribute(node, "xlink:href") ?? "";
      parts.push({ type: "use", key: href.replace(/^#MJX-\d+-/, ""), matrix });
      return;
    }
    if (kind === "rect") {
      parts.push({
        type: "rect",
        x: Number(adaptor.getAttribute(node, "x") ?? 0),
        y: Number(adaptor.getAttribute(node, "y") ?? 0),
        width: Number(adaptor.getAttribute(node, "width") ?? 0),
        height: Number(adaptor.getAttribute(node, "height") ?? 0),
        matrix,
      });
      return;
    }
    if (kind === "path") {
      const d = adaptor.getAttribute(node, "d");
      if (d) parts.push({ type: "path", d, matrix });
      return;
    }
    for (const child of adaptor.childNodes(node)) walk(child, matrix);
  };
  walk(svg, [1, 1, 0, 0]);
  for (const part of parts) {
    if (part.type === "use") {
      if (!shapes.has(part.key)) throw new Error(`a label uses the missing glyph ${part.key}`);
      part.d = shapes.get(part.key);
    }
  }
  return { width, ascent: -top, descent: height + top, parts };
}

function placeLabel(metrics, scale, x, y, align, side, gap) {
  const width = metrics.width * scale;
  const ascent = metrics.ascent * scale;
  const descent = metrics.descent * scale;
  let baseline;
  if (side === "above") baseline = y - gap - descent;
  else if (side === "below") baseline = y + gap + ascent;
  else if (side === "middle") baseline = y + (ascent - descent) / 2;
  else throw new Error(`unknown side ${side}`);
  let left;
  if (align === "center") left = x - width / 2;
  else if (align === "left") left = x + gap;
  else if (align === "right") left = x - gap - width;
  else throw new Error(`unknown align ${align}`);
  return {
    left,
    baseline,
    top: baseline - ascent,
    bottom: baseline + descent,
    right: left + width,
  };
}

export class Plate {
  constructor({ name, title, height = null, domain = [0, 1], span = [70, 630] } = {}) {
    if (!name || !title) throw new Error("a plate needs a name and a title");
    if (span[1] <= span[0]) throw new Error("the horizontal span is empty");
    this.name = name;
    this.title = title;
    this.givenHeight = height;
    this.domain = domain;
    this.span = span;
    this.layers = Object.fromEntries(LAYERS.map((layer) => [layer, []]));
  }

  /* Map a coordinate of the instance onto the drawing, which takes 0.8 of the width and stands in the middle. */
  at(t) {
    const [t0, t1] = this.domain;
    const [x0, x1] = this.span;
    return x0 + ((t - t0) / (t1 - t0)) * (x1 - x0);
  }

  reference(y, t0 = this.domain[0], t1 = this.domain[1]) {
    this.layers.reference.push({ x1: this.at(t0), y1: y, x2: this.at(t1), y2: y, weight: 0.85 });
  }

  construction(x1, y1, x2, y2) {
    this.layers.construction.push({ x1, y1, x2, y2, weight: 0.85, dash: "2 3.5" });
  }

  /* A class drawn as a segment over a coordinate interval. Weight 2.5, butt cap. */
  segment(y, t0, t1, ink = "reading") {
    this.layers.class.push({ x1: this.at(t0), y1: y, x2: this.at(t1), y2: y, ink: inkOf(ink), weight: 2.5 });
  }

  /**
   * A map stroke. The tip is the end point after trimEnd, and the shaft stops inside the head.
   * trimStart and trimEnd shorten the stroke, in pixels, so a head can meet a dot at its rim.
   */
  map(x1, y1, x2, y2, { ink = "reading", weight = 0.85, dash = null, head = true, trimStart = 0, trimEnd = 0 } = {}) {
    if (weight !== 0.85 && weight !== 1.2) throw new Error(`a map weight must be 0.85 or 1.2, not ${weight}`);
    if (dash !== null && dash !== "4 3") throw new Error(`a map dash must be 4 3, not ${dash}`);
    this.layers.map.push({ kind: "line", x1, y1, x2, y2, ink: inkOf(ink), weight, dash, head, trimStart, trimEnd });
  }

  /* A cubic from start to end, with the same head and dash as a map. Used for a cycle. */
  curve(start, control1, control2, end, options = {}) {
    const { ink = "reading", weight = 0.85, dash = null, head = true, trimStart = 0, trimEnd = 0 } = options;
    if (weight !== 0.85 && weight !== 1.2) throw new Error(`a map weight must be 0.85 or 1.2, not ${weight}`);
    if (dash !== null && dash !== "4 3") throw new Error(`a map dash must be 4 3, not ${dash}`);
    this.layers.map.push({
      kind: "curve",
      points: [start, control1, control2, end],
      ink: inkOf(ink),
      weight,
      dash,
      head,
      trimStart,
      trimEnd,
    });
  }

  dot(x, y, { hollow = false, ink = "reading" } = {}) {
    this.layers.dot.push({ x, y, hollow, ink: inkOf(ink) });
  }

  /**
   * A formula label. role "letter" is 15 px in the reading ink; role "coordinate" is 13 px in the muted ink.
   * align is which horizontal edge sits at x, side is which vertical edge sits at y, and gap is the
   * space between that edge and the point. ground lays paper under the letter, padded by 1.6 px.
   */
  label(tex, x, y, { role = "letter", align = "center", side = "above", ink = null, ground = false, gap = GAP } = {}) {
    const size = role === "coordinate" ? COORDINATE : role === "letter" ? LETTER : null;
    if (size === null) throw new Error(`unknown label role ${role}`);
    const resolved = ink ?? (role === "coordinate" ? "muted" : "reading");
    this.layers.letter.push({ tex, x, y, size, align, side, ink: inkOf(resolved), ground, gap });
  }

  async write(file) {
    const path = file instanceof URL ? fileURLToPath(file) : file;
    const text = await this.render();
    writeFileSync(path, text);
  }

  async render() {
    const mj = await mathjax();
    for (const label of this.layers.letter) {
      label.metrics = await setLabel(mj, label.tex);
      label.placed = placeLabel(label.metrics, label.size / 1000, label.x, label.y, label.align, label.side, label.gap);
    }
    const box = [Infinity, Infinity, -Infinity, -Infinity];
    for (const layer of LAYERS) {
      for (const mark of this.layers[layer]) include(box, markBounds(mark));
    }
    if (!Number.isFinite(box[0])) throw new Error("the plate has no marks");
    const shift = this.givenHeight === null ? PAD - box[1] : 0;
    const height = this.givenHeight === null ? Math.ceil(box[3] + shift + PAD - 1e-9) : this.givenHeight;
    const minX = box[0];
    const maxX = box[2];
    if (minX < -0.05 || maxX > WIDTH + 0.05) {
      throw new Error(`marks extend outside the width (${num(minX)} to ${num(maxX)})`);
    }
    if (this.givenHeight !== null && (box[1] < -0.05 || box[3] > this.givenHeight + 0.05)) {
      throw new Error("marks extend outside the given height");
    }
    const body = [`<title>${esc(this.title)}</title>`];
    for (const layer of LAYERS) {
      for (const mark of this.layers[layer]) body.push(emit(mark, shift));
    }
    const svg = [
      `<svg xmlns="http://www.w3.org/2000/svg" width="${WIDTH}" height="${height}" viewBox="0 0 ${WIDTH} ${height}" role="img">`,
      ...body.map((line) => `  ${line}`),
      "</svg>",
      "",
    ].join("\n");
    if (/<style[\s>]/i.test(svg)) throw new Error("the svg contains a style element");
    if (/\s(?:fill|stroke)\s*=\s*["']#/.test(svg)) throw new Error("the svg contains a bare ink attribute");
    for (const match of svg.matchAll(/\sid="([^"]*)"/g)) {
      if (!match[1].startsWith(`${this.name}-`)) throw new Error(`the id ${match[1]} is not prefixed with the figure name`);
    }
    return svg;
  }
}

function markBounds(mark) {
  if (mark.x1 !== undefined && mark.kind === undefined) {
    return boundsOfSegment(mark.x1, mark.y1, mark.x2, mark.y2, mark.weight);
  }
  if (mark.kind === "line") return arrowBounds(resolveLine(mark));
  if (mark.kind === "curve") return arrowBounds(resolveCurve(mark));
  if (mark.hollow !== undefined) {
    const outer = DOT_R + (mark.hollow ? HOLLOW_STROKE / 2 : 0);
    return [mark.x - outer, mark.y - outer, mark.x + outer, mark.y + outer];
  }
  const placed = mark.placed;
  const pad = mark.ground ? GROUND : 0;
  return [placed.left - pad, placed.top - pad, placed.right + pad, placed.bottom + pad];
}

function resolveLine(mark) {
  const dx = mark.x2 - mark.x1;
  const dy = mark.y2 - mark.y1;
  const length = Math.hypot(dx, dy);
  const room = mark.trimStart + mark.trimEnd + (mark.head ? HEAD_LONG : 0);
  if (length <= room + 0.5) throw new Error("a map is shorter than its head and trims");
  const ux = dx / length;
  const uy = dy / length;
  const x1 = mark.x1 + ux * mark.trimStart;
  const y1 = mark.y1 + uy * mark.trimStart;
  const tipX = mark.x2 - ux * mark.trimEnd;
  const tipY = mark.y2 - uy * mark.trimEnd;
  const stop = mark.head ? HEAD_LONG * HEAD_STOP : 0;
  return {
    ink: mark.ink,
    weight: mark.weight,
    dash: mark.dash,
    head: mark.head,
    start: [x1, y1],
    stop: [tipX - ux * stop, tipY - uy * stop],
    tip: [tipX, tipY],
    direction: [ux, uy],
    shaft: Math.hypot(tipX - ux * stop - x1, tipY - uy * stop - y1),
  };
}

function resolveCurve(mark) {
  const lengths = arcLengths(mark.points);
  const total = lengths[lengths.length - 1];
  const room = mark.trimStart + mark.trimEnd + (mark.head ? HEAD_LONG : 0);
  if (total <= room + 0.5) throw new Error("a curved map is shorter than its head and trims");
  const tStart = parameterAt(lengths, mark.trimStart);
  const tipLength = total - mark.trimEnd;
  const tTip = parameterAt(lengths, tipLength);
  const stopLength = mark.head ? tipLength - HEAD_LONG * HEAD_STOP : tipLength;
  const tStop = parameterAt(lengths, stopLength);
  if (tStop <= tStart) throw new Error("a curved map has no shaft");
  const tip = cubicAt(mark.points, tTip);
  const derivative = cubicDeriv(mark.points, tTip);
  const speed = Math.hypot(derivative[0], derivative[1]);
  if (speed < 1e-6) throw new Error("a curved map arrives with no direction");
  return {
    ink: mark.ink,
    weight: mark.weight,
    dash: mark.dash,
    head: mark.head,
    curve: subcurve(mark.points, tStart, tStop),
    tip,
    direction: [derivative[0] / speed, derivative[1] / speed],
    shaft: stopLength - mark.trimStart,
  };
}

function arrowBounds(arrow) {
  const pad = arrow.weight / 2;
  const points = [arrow.tip];
  if (arrow.curve) points.push(...arrow.curve);
  else points.push(arrow.start, arrow.stop);
  if (arrow.head) points.push(...headPoints(arrow.tip[0], arrow.tip[1], arrow.direction[0], arrow.direction[1]));
  return pointsBox(points, pad);
}

function emit(mark, shift) {
  if (mark.metrics) return emitLabel(mark, shift);
  if (mark.hollow !== undefined) return emitDot(mark, shift);
  if (mark.kind === "line" || mark.kind === "curve") return emitArrow(mark, shift);
  const y1 = mark.y1 + shift;
  const y2 = mark.y2 + shift;
  const ink = mark.ink ?? "faint";
  const style = strokeStyle(ink, mark.weight, mark.dash ?? null, 0);
  return linePath(mark.x1, y1, mark.x2, y2, style);
}

function emitArrow(mark, shift) {
  const arrow = mark.kind === "line" ? resolveLine(mark) : resolveCurve(mark);
  const moved = shiftArrow(arrow, shift);
  const offset = moved.dash ? dashOffset(moved.shaft, moved.dash) : 0;
  const style = strokeStyle(moved.ink, moved.weight, moved.dash, offset);
  const shaft = moved.curve
    ? cubicPath(moved.curve, style)
    : linePath(moved.start[0], moved.start[1], moved.stop[0], moved.stop[1], style);
  if (!moved.head) return shaft;
  const head = polygon(headPoints(moved.tip[0], moved.tip[1], moved.direction[0], moved.direction[1]), moved.ink);
  return `${shaft}\n  ${head}`;
}

function shiftArrow(arrow, shift) {
  const move = (point) => [point[0], point[1] + shift];
  return {
    ...arrow,
    start: arrow.start ? move(arrow.start) : null,
    stop: arrow.stop ? move(arrow.stop) : null,
    tip: move(arrow.tip),
    curve: arrow.curve ? arrow.curve.map(move) : null,
  };
}

function emitDot(mark, shift) {
  const y = mark.y + shift;
  if (!mark.hollow) {
    return `<circle cx="${num(mark.x)}" cy="${num(y)}" r="${num(DOT_R)}" style="${fillStyle(mark.ink)}"/>`;
  }
  const style = `${fillStyle("paper")}; stroke: ${INK[mark.ink]}; stroke-width: ${num(HOLLOW_STROKE)}`;
  return `<circle cx="${num(mark.x)}" cy="${num(y)}" r="${num(DOT_R)}" style="${style}"/>`;
}

function emitLabel(mark, shift) {
  const scale = mark.size / 1000;
  const placed = mark.placed;
  const lines = [];
  if (mark.ground) {
    const x = placed.left - GROUND;
    const y = placed.top + shift - GROUND;
    const width = placed.right - placed.left + GROUND * 2;
    const height = placed.bottom - placed.top + GROUND * 2;
    lines.push(`<rect x="${num(x)}" y="${num(y)}" width="${num(width)}" height="${num(height)}" style="${fillStyle("paper")}"/>`);
  }
  const glyphs = [];
  for (const part of mark.metrics.parts) {
    if (part.type === "rect") {
      glyphs.push(
        `<rect x="${num(part.x)}" y="${num(part.y)}" width="${num(part.width)}" height="${num(part.height)}"${matrixAttr(part.matrix)} style="${fillStyle(mark.ink)}"/>`,
      );
    } else if (part.d) {
      glyphs.push(`<path d="${esc(part.d)}"${matrixAttr(part.matrix)} style="${fillStyle(mark.ink)}"/>`);
    }
  }
  if (glyphs.length === 0) throw new Error(`the label ${mark.tex} drew nothing`);
  const body = glyphs.map((glyph) => `    ${glyph}`).join("\n");
  lines.push(
    `<g transform="translate(${num(placed.left)} ${num(placed.baseline + shift)}) scale(${num(scale)})">\n${body}\n  </g>`,
  );
  return lines.join("\n  ");
}
