# Font research

These pages try the Latin faces of the Phereclus design system against its formula face, TeX Gyre Bonum, and they record the one change the editor makes inside that formula face. The decision taken from the trial is `decision.md`.

The serif stack opens with Source Serif 4, then Iowan Old Style, Palatino, Palatino Linotype, Times New Roman, and Times. The sans stack opens with Inter, then the system interface face, Segoe UI, Helvetica, and Arial. Both stacks, the page ink, and the loading of those two families live in `site.css`, which is the only stylesheet. Source Serif 4 and Inter come from Google Fonts, so the same family can be chosen in Figma and set on Windows and on Mac. The later names stay in the stack. The formula face is MathJax’s TeX Gyre Bonum. `mathjax.js` asks MathJax for that face and for the macros `\Ran` and `\Tuple`. The fitted alpha file, described below, is the one exception to the published Bonum files.

## Faces

`faces.html` sets the word Gödel in Source Serif 4, in TeX Gyre Bonum, and in Inter, at 52px, on one baseline. The measuring script is `faces.js`. Four rules mark the serif: the top of the ascender, the top of x, the baseline, and the bottom of the descender. The diaeresis is not part of the ascender. Under each word are that face’s own three distances from the baseline. Bonum is set as the formula `G\ddot{o}del`.

## Proofs

`proof-sans.html` and `proof-serif.html` set the proof of the Schröder–Bernstein theorem, without its headings, in a column 700px wide at 17px. One page uses the sans stack for the prose and the other uses the serif stack. The formulas are TeX Gyre Bonum. The commands `\Ran` and `\Tuple` are the macros of the vault.

## Alpha

TeX Gyre Bonum draws italic alpha with the same single-story form as italic a, so the two letters do not stay distinct in a formula. The editor leaves italic a as it is and replaces four alphas with outlines from New Computer Modern. The outlines are scaled by the ratio of the x-heights, 485/431, and shifted so that the left edge sits at 80. The advance is that right edge plus a side bearing of 70. The skew of New Computer Modern is scaled by the same ratio, so that an accent stays on the rising stroke. The four characters are U+03B1, U+1D6C2, U+1D6FC, and U+1D736. The editor writes those four metric records into the normal variant and serves one substituted file, `mjx-gb-n.woff2`, in place of the published file. The other Bonum files are unchanged, and so are the other Greek letters.

`alpha.html` draws italic a and the four alphas from the published file and from the substituted file. The substituted file is `fonts/mjx-gb-n-alpha.woff2`, the file the editor serves. The page shows the outlines. The metric records are applied by the editor when it builds a formula, and they are not a second drawing on this page.
