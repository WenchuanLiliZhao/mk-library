---
name: figures
description: Draws a still figure for a note of this vault as an SVG written by a script, at the width of the column (700 px, the width of the future site as well), in the text inks of the page, with formulas set as MathJax paths in the formula face, and places it in a figure callout whose size the plugin mk-figure sets. Adapted from the Phereclus skills mathematical-drawing and tex-figures. Use it when adding or changing a figure of a note, a figure callout, or a script under figures/.
---

# Figures

A figure of this vault is one SVG file that a script writes. The note embeds it in a figure callout, and the plugin `mk-figure` inlines it, so that it takes the inks of the Obsidian theme, and sets its width. The method is that of the Phereclus guide, `design-system/.cursor/skills/mathematical-drawing` and `design-system/.cursor/skills/tex-figures`, cut down to what a still figure in a column of text needs: there is no canvas, no reader's hand, and no shaded sheet.

Draw what the note asks for, and nothing more. A figure illustrates a claim the prose has already made; it adds no subject, no unit, and no caption the prose does not support. A figure of an argument about classes draws one instance of it, and the prose says which instance.

## Files

Each figure has its own directory under `figures/<subject>/`, where the subject is the subdirectory of `wiki-nodes/` that holds the note:

```
figures/<subject>/<figure-name>/
    figure.mjs           the figure; edited by hand
    <figure-name>.svg    written by figure.mjs; never edited by hand
```

The variants of one drawing may share one directory and one `figure.mjs`. The script writes one SVG for each variant, by a change of variables or of a similar parameter. Each SVG name is still unique in the vault, because Obsidian resolves an embed by its file name, and it begins with the slug of its note written in ASCII, as `schroeder-bernstein-segments`. The head of `figure.mjs` is a comment that states what the figure draws, the instance it draws, and which marks stand for what; this comment is the brief of the figure, and it is kept true when the figure changes.

The shared code stands in `.agents/skills/figures/scripts/`:

| File | What it holds |
| --- | --- |
| `package.json` | The dependencies of the scripts, `@mathjax/src` and `@mathjax/mathjax-tex-font`. Run `npm install` there once; `node_modules/` is not committed. |
| `plate.mjs` | `Plate`, the frame of one figure: the frame, the inks, the marks, the letters, and `write`. A figure imports it by a relative path. |
| `render.sh` | Renders an SVG to a PNG through Quick Look, for the check below. The PNG is written outside the vault. |

A figure is written by `node figures/<subject>/<figure-name>/figure.mjs`, run from the vault root. Two runs write the same file.

## The frame

[config/style.md](config/style.md) states the frame, the inks, the marks, and the letters. In short:

1. The SVG is 700 px wide, the width of the column in Obsidian and of the future site, with `viewBox="0 0 700 H"`. Its height follows the drawing. The drawing takes about four fifths of the width and stands at its middle; letters may reach into the margin.
2. Every mark takes a text ink: the reading ink, the muted ink, or the faint ink, and the paper for a hollow mark. No hue is used. Marks are told apart first by form, the weight, the dash, and the dot, and only then by ink.
3. A formula is set by MathJax in the formula face, `mathjax-tex`, and drawn as its paths. This is the Computer Modern face of a formula in the vault. CMU Serif, the reading face, shares its ascender, its x-height, and its descender. A word is not drawn in a figure; it belongs to the caption.
4. The SVG has no background. Its inks are inline `style` declarations that read the custom properties of `mk-figure` with the Phereclus values as fallbacks, so that the file reads on white wherever it is shown as an image, and follows the theme wherever it is inlined.

## Points and their letters

A letter is drawn only where the prose uses it to name that point in the figure. The letters by which a remark sets up a picture, such as the corners of a quadrilateral, are not drawn when the instance can be given in coordinates: the figure then marks the few coordinates that the prose cites, as $0$, $1/2$, and $1$. The sets the prose names, as $D$, $A$, and $f[A]$, are labelled where they stand.

## Placing a figure

A figure stands in a callout of the type `figure`. The title of the callout is the caption, and its body is the embed of the one SVG and nothing else:

```markdown
> [!figure] Caption
> ![[../../figures/set-theory/schroeder-bernstein/schroeder-bernstein-segments.svg]]
```

The width of the figure is the metadata of the callout, written after a bar: a number of pixels, as `[!figure|420]`, or a share of the column, as `[!figure|60%]`. Without it the figure takes the plugin's default, the whole column up to 700 px. The plugin sets the width from that metadata, and its handle and its command write the metadata back; the embed itself carries no width. One callout holds one image.

The callout is shown without its padding and without its icon, and without the shaded ground of a callout. Its title, the caption, stands under the image, at the smaller text size and in the muted ink. A caption with no text is not shown. When the title is omitted, Obsidian supplies the word Figure, and that word is not shown.

## Workflow

```
- [ ] 1. State the figure
- [ ] 2. Write figure.mjs
- [ ] 3. Run it, render it, and look at it
- [ ] 4. Place it in the note
- [ ] 5. Check and record
```

1. State the figure in the head comment of `figure.mjs`, before the drawing: what it shows, what the reader sees first, the instance, the marks and their inks, the letters. Where the note leaves a choice open, make it and say so in the comment and in the report.
2. Draw with `Plate`, in the coordinates of the instance, mapped onto the frame. Follow [config/style.md](config/style.md) for every ink, weight, dash, head, and letter, and lay the marks in its order. The closest example in [config/examples.md](config/examples.md) is the model of structure, not of values.
3. Run the script, then `bash .agents/skills/figures/scripts/render.sh <svg> <png>` with a PNG path outside the vault, and open the PNG. A blank, cropped, or dark picture is a fault to be stated and fixed, not passed over. Check that no letter is cut by the frame, that no two letters collide, and that a mark the prose cites can be found.
4. Place the callout as above. Keep the caption that the note already gives.
5. Run the library check. Enter the figure in [config/examples.md](config/examples.md) with what it settled, and report each choice the user may reverse.
