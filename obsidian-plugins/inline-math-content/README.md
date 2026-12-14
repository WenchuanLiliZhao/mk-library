# Inline math content

The plugin id is `inline-math-content`. It keeps an empty inline pair from being read as math. In this library, Obsidian loads the built files from `../../mk-obsidian/.obsidian/plugins/inline-math-content/`.

In Live Preview, `$$` with nothing between the two dollar signs is the opening of a display-math region, so the text after it is typeset as a formula until a later `$$`. This plugin leaves that empty pair as text, including the line that closes it. If that closing line were read as a new opening, the paragraphs up to the next `$$` would be typeset as one formula. `$...$` is rendered only after `...` contains something other than space. A display region whose opening line is only `$$`, closed by a later `$$`, with a non-empty body, is unchanged. So is a same-line `$$formula$$`, and so is `$formula$`.

A `$$` that follows other text on the same line, and has no closer on that line, stays text. The search for a closer stops at the end of that line. A `$$` at the start of a line, with text after it on that line, is display math when a closer appears before a blank line and the body is not blank. A blank line ends that search, so the following paragraphs stay prose. An escaped pair, and a pair inside code, a link, or a math region that is already open, is left to Obsidian.

The decision is `dollarPairKind` in `src/decide.ts`. `src/patch.ts` wraps the Live Preview math tokenizer and asks that function before a `$$` is allowed to open a region. `npm test` runs `src/decide.test.ts`.

`../../mk-obsidian/.obsidian/community-plugins.json` lists `inline-math-content`. Without that entry the copied files do not load. The same install is stated in `../AGENTS.md`.

## Build

In this directory:

```bash
npm install
npm test
npm run build
```

`npm run build` typechecks and writes `main.js`. `npm run dev` rebuilds `main.js` as the source changes.

## Install

From this directory, after the build:

```bash
mkdir -p ../../mk-obsidian/.obsidian/plugins/inline-math-content
cp main.js manifest.json styles.css \
  ../../mk-obsidian/.obsidian/plugins/inline-math-content/
```

Reload Obsidian after the copy, so the editor reads the new `main.js`.
