/* Design config of the gluing.

   The tokens of the figure that are numbers: the plate, the place of each drawing on it, the view of the
   torus, the nets, and the weights. The inks live in design-config.scss. A value may be changed here by
   hand; a comment states what the token governs and what a change does, and never the value. */

/* The plate.

   The size of one plate in units of its view box. A view box unit is a CSS pixel when the plate stands at
   its widest, so the weights below keep the sizes they were weighed at there. The polar pair and the torus
   pair each take one plate. */

export const plate = {
    width: 340,
    height: 170,
};

/* The unit of the drawing.

   View box units in a tenth of the body step. Every weight below is in tenths of the step; a larger unit
   thickens every stroke and enlarges every head together. */

export const unit = 1.7;

/* The weights, in tenths of the body step. */

export const weight = {
    /* A glued edge and the line it becomes. It is the matter of the figure, and a larger value makes it
       stand further above the net. */
    seam: 0.9,
    /* The part of a glued line hidden behind the torus. */
    hidden: 0.6,
    /* The dash of that hidden part, a dash and a gap. */
    hiddenDash: [2.4, 2],
    /* A line of the net, on the flat piece and where it lands. */
    net: 0.4,
    /* The outline of the torus. */
    rim: 0.5,
    /* The arrow from a flat piece to what it becomes. */
    transform: 0.5,
    /* The edge of the strip that is shrunk to a point. */
    collapse: 0.9,
    /* The radius of the point that edge becomes. */
    origin: 1.9,
    /* A head that marks a glued edge: its length, its half-width, and the distance between the two heads
       of a doubled mark. */
    mark: { long: 5.6, half: 2, gap: 4.6 },
    /* The head of the arrow from a flat piece to what it becomes. */
    transformHead: { long: 4.4, half: 1.5 },
};

/* The places on a plate, in view box units.

   The flat piece stands on the left, the arrow in the middle, and the glued surface on the right. */

export const layout = {
    /* The square or the strip: its left edge, its top edge, and its side. */
    flat: { left: 14, top: 25, size: 120 },
    /* The arrow between: where it begins, where its point stands, and its height. */
    transform: { from: 148, to: 186, y: 85 },
    /* The centre of the torus, and the view box units in one radius of its core circle. A larger scale
       draws a larger torus and may push it past the plate. */
    torus: { centre: [266, 85] as [number, number], scale: 48 },
    /* The centre of the polar plane, and the view box units in one unit of radius. */
    plane: { centre: [266, 85] as [number, number], scale: 18 },
};

/* The view of the torus.

   A parallel projection, from the front and above. The elevation is in degrees; a larger elevation shows
   more of the hole and less of the side of the tube. */

export const view = {
    elevation: 28,
};

/* The torus.

   The radius of the core circle and of the tube, in the same unit. A tube nearer the core radius closes
   the hole. The offset turns the glued meridian away from the front, in degrees, so that it is seen as a
   circle and not as an edge. The marks give where the heads stand on the glued lines, in degrees of the
   parameter along each line. */

export const torus = {
    core: 1,
    tube: 0.42,
    offset: -35,
    divisions: 8,
    samples: 240,
    meridianMark: 90,
    parallelMark: 65,
};

/* The strip and the polar plane.

   The divisions of the angle, the largest radius drawn, the radius from which the net fades out, and the
   radius at which the heads stand. A lower fade begins the fading nearer the origin. */

export const polar = {
    divisions: 8,
    reach: 4,
    fadeFrom: 2.6,
    mark: 1.5,
};
