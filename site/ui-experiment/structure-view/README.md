# Structure view

These pages ask how a page can show the structure that a note already carries: the sections that the headings `## _…_` mark, the type of the node, its links, its Lean modules, and the reading order of the review base. The column, the faces, and the formula face are those of the content view and of the font research.

`build.py` reads the vault and writes every page of the trial except `index.html`. It needs the standard library of Python only, and it changes nothing in the vault.

```bash
python3 build.py
```

The script writes one page for each wiki-node under `nodes/`, the two pages `contents.html` and `statements.html`, the file `data.js`, which holds the titles, the names, and the statements that the card and the search read, and the file `mathjax.js`, which holds the macros of the vault. `site.css` and `site.js` are written by hand.

`start.command` builds the pages, serves this directory on the loopback address, and opens `index.html` in the browser. Close its window, or press Control-C, to stop the server. The pages need a server of this kind, since they load MathJax and the fonts from the network, and since `data.js` is read as a script.

## A node

A heading `## _…_` is not set as a heading. It becomes the label of its part, in italics. In a window that has room beside the column, the label hangs in the left margin on the first line of the part, and in a narrower window it stands above the part.

| In the note | On the page |
| --- | --- |
| `## _Statement_` | The part is labelled by the type of the node: Axiom, Definition, or Theorem. The opening node keeps the label Statement. |
| `## _Declaration_`, `## _Verification_` | The part folds and starts closed. A closed part shows the titles of its entries, or the number of its paragraphs. |
| `## _Proof_` | The part folds and starts open. A proof and a verification end with a small square. |
| `###` | An italic line. |
| `####` | An italic phrase that runs into the paragraph it opens. |
| A claim in bold | Italic. The page keeps one weight. |
| The items `Form:`, `Expansion:`, `Applies when:`, `Does not include:`, `Not used:` | A grid of two columns, where items with one label stand under that label once. |
| A correspondence comment | The control “In full” under its paragraph, which opens the comment in place. |
| A figure callout | The drawing, inlined so that it takes the inks of the page, over its caption. |
| A todo block, an issue block | Left out. |

A reader who opens or closes a part changes that part on every node, so a reader of statements only closes the proofs once.

Under the note stand rows in the sans: the Lean modules of the node, each of which opens its source; the nodes that the statement links and the nodes that the proof or the verification links; the nodes whose statements and whose proofs link this node; the other nodes of its section; and its status and the date of its last change. The foot of the page names the node before this one and the node after it in the reading order, and the left and right arrow keys turn to them.

## Links

A link keeps the ink of the sentence and is marked by a thin rule. When the pointer rests on a link, a card shows the statement of the node that the link names. When the words of the link are a term that the statement sets in italics, the card marks that term, and when the term stands in the convention instead, the card adds that item of the convention. A touch screen shows no card, and a link there leads to its node.

## Contents, statements, and search

`contents.html` is the table of contents that the review base fixes: each subject, its sections, and their nodes in the reading order, with the type of each node at the end of its line.

`statements.html` sets every statement in the reading order without its proof. The choices All, Axioms, Definitions, and Theorems restrict the page to one type.

A slash opens the search. It reads the title and every alias of a node, so that a node is found by any name it defines, and it shows the statement of the node that is marked in the list.

## What the trial leaves open

The trial was looked at in one browser, at one width, and in the light scheme. The pages have a dark scheme, a layout for a narrow window, and a sheet for paper, and none of the three has been checked. The fitted alpha of the font research is not loaded, since no note uses the letter yet.
