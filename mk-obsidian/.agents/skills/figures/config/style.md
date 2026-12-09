# Style

The frame, the inks, the marks, and the letters of a figure. The values come from the Phereclus guide, `mathematical-drawing/config/color.md`, `marks.md`, and `letters.md`, turned into pixels of a column 700 px wide. They are the values the first figures were drawn with, and the user may change them here; a change holds for every figure, and every figure is then run again.

## The frame

| Measure | Value |
| --- | --- |
| Width | 700 px, written as `width="700"` and `viewBox="0 0 700 H"` |
| Share of the drawing | about 0.8 of the width, standing at the middle; the letters may reach into the margin |
| Margin above and below | 24 px, for the letters |
| Background | none |

A figure of two classes and maps between them, as the figures of the Schröder–Bernstein theorem are, draws each class as a horizontal line, the codomain above and the domain below, and a map as a stroke from one line to the other.

## The inks

A figure takes the inks of the text and no hue. Each ink is an inline style that reads a custom property of `mk-figure` and falls back to the Phereclus value on white:

| Ink | Custom property | In Obsidian | Phereclus name | Fallback on white |
| --- | --- | --- | --- | --- |
| Reading ink | `--mk-figure-ink` | `--text-normal` | `--color-text-primary`, 88 % | `#1f1f1f` |
| Muted ink | `--mk-figure-ink-muted` | `--text-muted` | `--color-text-secondary`, 48 % | `#858585` |
| Faint ink | `--mk-figure-ink-faint` | `--text-faint` | `--color-text-tertiary`, 32 % | `#adadad` |
| Paper | `--mk-figure-paper` | `--background-primary` | `--color-bg-primary` | `#ffffff` |

A stroke is written `style="stroke: var(--mk-figure-ink, #1f1f1f)"`, a fill `style="fill: var(--mk-figure-ink, #1f1f1f)"`. A presentation attribute cannot read a custom property, so the ink is never a bare `stroke=` or `fill=` attribute, and no `<style>` element is written, since an inlined figure would carry its rules into the page.

| Mark | Ink |
| --- | --- |
| The matter, the class or the map the figure is about, and its heads | reading ink |
| A letter that is read | reading ink |
| A class or a map that is derived, or the second of two that the figure compares | muted ink |
| A line that stands for a whole class as a reference, and a construction line | faint ink |
| A subordinate letter, as a coordinate on a line | muted ink |
| The inside of a hollow dot, and the ground laid under a letter | paper |

Where a figure needs one more step between two inks, it takes the form first: a dash, a dot, or a lighter weight. It does not mix a new gray.

## The marks

In pixels at the full width. The Phereclus weights are in tenths of the caption step, 1.7 px.

| Mark | Width or size |
| --- | --- |
| The matter, a class drawn as a segment | 2.5 |
| A derived class, or the second of two | 2.5, in the muted ink |
| A class drawn as a reference line | 0.85 |
| A map drawn as a stroke from one line to another | 0.85; a map that the figure is about takes 1.2 |
| A second map beside the first | 0.85, dashed `4 3` |
| A construction line | 0.85, dashed `2 3.5` |
| The head of a map | long 7.5, half-width 2.6, a filled triangle |
| A dot, a point that belongs to the class | radius 3.2 |
| A hollow dot, an endpoint that does not belong to the class | radius 3.2, stroke 1.2, filled with the paper |
| The gap between a mark and its letter | 5 |

A dashed line takes a butt cap, so its dashes keep their length; a solid segment takes a butt cap as well, so that a half-open segment ends exactly at its hollow dot. A head stops the stroke inside it.

The marks are laid in this order: reference lines, construction lines, maps, classes, dots, letters. A hollow dot is laid after the segment it ends, so that its paper covers the segment's end.

## The letters

A formula, including a single letter such as $X$ or a coordinate such as $1/2$, is set by MathJax, `@mathjax/src`, with the font `mathjax-tex`, and drawn as the paths MathJax returns, filled with its ink. This is the Computer Modern face of a formula in the vault. CMU Serif, the reading face, shares its ascender, its x-height, and its descender. `fill` of a `<text>` element, or a Unicode lookalike, is not that formula. The macros of the vault that a label uses, as `\Ran`, are defined for MathJax in `plate.mjs` with the meaning the macros file gives them.

| Letter | Size |
| --- | --- |
| A letter that is read, as the name of a class or a map | an em of 15 px |
| A coordinate on a line | an em of 13 px |

A letter stands beside the mark it names, at the gap above, and never across a stroke. Where it must stand over a stroke, a ground of the paper is laid under it, padded by 1.6 px.

A word is not drawn. When a figure seems to need one, the word goes into the caption.
