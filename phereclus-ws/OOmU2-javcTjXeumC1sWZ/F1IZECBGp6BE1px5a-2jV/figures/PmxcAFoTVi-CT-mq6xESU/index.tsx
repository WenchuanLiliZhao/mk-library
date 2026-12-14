/* Gluing.

   Two plates. On the first, a strip whose vertical edges are glued and whose lower edge is shrunk to a
   point becomes the plane in polar coordinates. On the second, a square whose opposite edges are glued in
   pairs becomes a torus. Edges glued to each other carry the same heads, and each line of a net is drawn
   again where it lands. The figure takes no hand. Every weight and place is taken from design-config.ts,
   every ink from design-config.scss, and the paths from geometry.ts. */

import type { ReactNode } from "react";
import { layout, plate, polar, unit, weight } from "./design-config";
import { fadeStops, plane, square, strip, torusDrawing, transform, type Drawing } from "./geometry";
import styles from "./s.module.scss";

const polarFlat = strip();
const polarGlued = plane();
const torusFlat = square();
const torusGlued = torusDrawing();
const arrow = transform();
const stops = fadeStops();
const [planeX, planeY] = polarGlued.origin ?? [0, 0];

const px = (tenths: number) => tenths * unit;

function Lines({ drawing }: { drawing: Drawing }) {
    return (
        <>
            {drawing.net && <path className={styles.net} d={drawing.net} strokeWidth={px(weight.net)} />}
            {drawing.rim && <path className={styles.rim} d={drawing.rim} strokeWidth={px(weight.rim)} />}
            {drawing.hidden && (
                <path
                    className={styles.hidden}
                    d={drawing.hidden}
                    strokeWidth={px(weight.hidden)}
                    strokeDasharray={weight.hiddenDash.map(px).join(" ")}
                />
            )}
            {drawing.seam && <path className={styles.seam} d={drawing.seam} strokeWidth={px(weight.seam)} />}
            {drawing.marks && <path className={styles.mark} d={drawing.marks} />}
        </>
    );
}

function Arrow() {
    return (
        <>
            <path className={styles.transform} d={arrow.shaft} strokeWidth={px(weight.transform)} />
            <path className={styles.transformHead} d={arrow.head} />
        </>
    );
}

function Fade({ id, children }: { id: string; children: ReactNode }) {
    return (
        <mask id={id} maskUnits="userSpaceOnUse" x={0} y={0} width={plate.width} height={plate.height}>
            {children}
        </mask>
    );
}

function Stops() {
    return (
        <>
            {stops.map(({ offset, opacity }, i) => (
                <stop key={i} offset={offset} stopColor="#ffffff" stopOpacity={opacity} />
            ))}
        </>
    );
}

export default function Gluing() {
    const viewBox = `0 0 ${plate.width} ${plate.height}`;
    return (
        <div className={styles.figure}>
            <svg className={styles.plate} viewBox={viewBox} aria-hidden="true">
                <defs>
                    <linearGradient
                        id="glue-strip-fade"
                        gradientUnits="userSpaceOnUse"
                        x1={0}
                        y1={polarFlat.bottom}
                        x2={0}
                        y2={polarFlat.top}
                    >
                        <Stops />
                    </linearGradient>
                    <radialGradient
                        id="glue-plane-fade"
                        gradientUnits="userSpaceOnUse"
                        cx={planeX}
                        cy={planeY}
                        r={polar.reach * layout.plane.scale}
                    >
                        <Stops />
                    </radialGradient>
                    <Fade id="glue-strip-mask">
                        <rect width={plate.width} height={plate.height} fill="url(#glue-strip-fade)" />
                    </Fade>
                    <Fade id="glue-plane-mask">
                        <rect width={plate.width} height={plate.height} fill="url(#glue-plane-fade)" />
                    </Fade>
                </defs>
                <g mask="url(#glue-strip-mask)">
                    <Lines drawing={polarFlat} />
                </g>
                <path className={styles.collapse} d={polarFlat.collapse} strokeWidth={px(weight.collapse)} />
                <Arrow />
                <g mask="url(#glue-plane-mask)">
                    <Lines drawing={polarGlued} />
                </g>
                <circle className={styles.origin} cx={planeX} cy={planeY} r={px(weight.origin)} />
            </svg>
            <svg className={styles.plate} viewBox={viewBox} aria-hidden="true">
                <Lines drawing={torusFlat} />
                <Arrow />
                <Lines drawing={torusGlued} />
            </svg>
        </div>
    );
}
