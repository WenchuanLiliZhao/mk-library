# Decision

The sans stack is the system font of the frontend. The serif stack is the font of the body. The formula face is TeX Gyre Bonum, which this trial loads through MathJax as `mathjax-bonum`.

The sans stack is Inter, then `-apple-system`, `BlinkMacSystemFont`, Segoe UI, Helvetica, Arial, and the generic sans. The serif stack is Source Serif 4, then Iowan Old Style, Palatino, Palatino Linotype, Times New Roman, Times, and the generic serif. Both are the custom properties in `site.css`:

```css
--sans: Inter, -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif;
--serif: "Source Serif 4", "Iowan Old Style", Palatino, "Palatino Linotype", "Times New Roman", Times, serif;
```

Source Serif 4 and Inter are loaded from Google Fonts, so the same family can be chosen in Figma and set on Windows and on Mac. The later names stay in the stack. `mathjax.js` sets the formula face with `output.font: "mathjax-bonum"`.

TeX Gyre Bonum is packaged with the frontend that uses it. The reading system does not already provide the face, so the files of `@mathjax/mathjax-bonum-font` travel with the page, and the normal file among them is the substituted file described below. Italic alpha in the published face has the same single-story form as italic a, so the two letters do not stay distinct in a formula. The override leaves italic a as it is and replaces four alphas with outlines from New Computer Modern. The outlines are scaled by the ratio of the x-heights, 485/431, and shifted so that the left edge sits at 80. The advance is that right edge plus a side bearing of 70. The skew of New Computer Modern is scaled by the same ratio, so that an accent stays on the rising stroke. The four characters are U+03B1, U+1D6C2, U+1D6FC, and U+1D736. Those four metric records are written into the normal variant, and the page serves that file as `mjx-gb-n.woff2` in place of the published file. In this directory the substituted file is `fonts/mjx-gb-n-alpha.woff2`. The other files of `@mathjax/mathjax-bonum-font` are shipped as published, and the other Greek letters stay as they are.
