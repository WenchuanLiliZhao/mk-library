# Content view

These two pages set a short note and a long note in the same column, and they ask one question: where the column sits when the note does not fill the window.

`axiom-of-extensionality.html` is the axiom of extensionality. `schroder-bernstein.html` is the Schröder–Bernstein theorem, including the two figures of its remark. `lorem.html` sets the four section headings of a note, Statement, Convention, Proof, and Remark, each over a paragraph of placeholder text. Both pages use `site.css` and `mathjax.js`, and neither page adds a control, a link, or a label of its own. The text is the note: its name, its sections, and, in the theorem, its figures. A wikilink is written as the words of the sentence.

The column is 700px wide at 17px, in Source Serif 4, which is the serif of the font trial. The formulas are TeX Gyre Bonum. `mathjax.js` asks MathJax for that face and for the macros `\Class`, `\Ran`, `\Tuple`, `\Embedto`, and `\Equipotent`.

The sheet puts an empty spacer above the column and the same spacer below it. Each spacer grows into spare height, so a note shorter than the window stands in the middle, with the same margin above and below. A note taller than the window leaves the spacers at no height, and the window scrolls from the first line.
