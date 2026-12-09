# Obsidian plugins

This directory is where the plugins of `../mk-obsidian` are kept. The vault does not install or update a plugin from a GitHub release. It receives the built files from the subdirectory here.

## latex-macros-preamble

`latex-macros-preamble/` is a git submodule of this repository, cloned from <https://github.com/WenchuanLiliZhao/latex-macros-preamble>; a fresh clone fetches it with `git submodule update --init`. The plugin id is `latex-macros-preamble`. Obsidian loads it from `../mk-obsidian/.obsidian/plugins/latex-macros-preamble/`.

The install copies three files: `main.js`, `manifest.json`, and `styles.css`. The file `data.json` in the vault folder is not part of the plugin. It holds the macros of the vault, and it is the only place where they are defined; the library check reads them from there. An install or an update leaves it in place.

`../mk-obsidian/.obsidian/community-plugins.json` lists `latex-macros-preamble`. Without that entry the copied files do not load.

Before changing the source of the plugin, read `latex-macros-preamble/AGENTS.md`.

### Install

From this directory, with `main.js` already built:

```bash
mkdir -p ../mk-obsidian/.obsidian/plugins/latex-macros-preamble
cp latex-macros-preamble/main.js \
  latex-macros-preamble/manifest.json \
  latex-macros-preamble/styles.css \
  ../mk-obsidian/.obsidian/plugins/latex-macros-preamble/
```

Reload Obsidian after the copy.

### Update

In `latex-macros-preamble/`, bring in the upstream and rebuild:

```bash
git pull
npm install
npm run build
```

Then run the copy under Install again. Do not copy `data.json`, and do not replace it with the sample macros shipped in the plugin. Reload Obsidian so MathJax reads the new `main.js`.

## inline-math-content

`inline-math-content/` keeps an empty inline pair from being read as math. The plugin id is `inline-math-content`. Obsidian loads it from `../mk-obsidian/.obsidian/plugins/inline-math-content/`.

In Live Preview, `$$` with nothing between the two dollar signs is the opening of a display-math region, so the text after it is typeset as a formula until a later `$$`. This plugin leaves that empty pair as text, including the line that closes it. `$...$` is rendered only after `...` contains something other than space. A display region whose opening line is only `$$`, closed by a later `$$`, with a non-empty body, is unchanged. So is a same-line `$$formula$$`, and so is `$formula$`.

`../mk-obsidian/.obsidian/community-plugins.json` lists `inline-math-content`. Without that entry the copied files do not load.

### Install

From this directory, with `main.js` already built:

```bash
mkdir -p ../mk-obsidian/.obsidian/plugins/inline-math-content
cp inline-math-content/main.js \
  inline-math-content/manifest.json \
  inline-math-content/styles.css \
  ../mk-obsidian/.obsidian/plugins/inline-math-content/
```

Reload Obsidian after the copy.

### Build

In `inline-math-content/`:

```bash
npm install
npm test
npm run build
```

Then run the copy under Install again. Reload Obsidian so the editor reads the new `main.js`.

## first-alias-title

`first-alias-title/` shows the first alias above the properties, in Live Preview and in reading view. The plugin id is `first-alias-title`. Obsidian loads it from `../mk-obsidian/.obsidian/plugins/first-alias-title/`.

In Live Preview the title can be edited. Leaving it, or pressing Enter while an input method is not composing, writes that text back to the first alias. The other aliases stay, and the filename stays. A blank result is not written. Reading view shows the title and does not accept edits. Source mode, the file explorer, the tab title, embeds, and hover previews are unchanged.

`../mk-obsidian/.obsidian/community-plugins.json` lists `first-alias-title`. Without that entry the copied files do not load.

### Install

From this directory, with `main.js` already built:

```bash
mkdir -p ../mk-obsidian/.obsidian/plugins/first-alias-title
cp first-alias-title/main.js \
  first-alias-title/manifest.json \
  first-alias-title/styles.css \
  ../mk-obsidian/.obsidian/plugins/first-alias-title/
```

Reload Obsidian after the copy.

### Build

In `first-alias-title/`:

```bash
npm install
npm test
npm run build
```

Then run the copy under Install again. Reload Obsidian so the editor reads the new `main.js`.

## things-cmu

`things-cmu/` is the theme Things CMU. It is not a plugin, and it is not listed in `community-plugins.json`. Obsidian loads it from `../mk-obsidian/.obsidian/themes/Things-CMU/`. The sheet imports Things, which must already be installed beside it. Read `things-cmu/README.md` before changing it.

### Install

From this directory, with Things already in the vault:

```bash
python3 things-cmu/install.py
```

The script inlines Things and embeds the font files, because Obsidian reads a theme as text. Copying `theme.css` by hand does not install it. In `../mk-obsidian/.obsidian/appearance.json`, set `cssTheme` to `Things-CMU`. Reload Obsidian after the script. Do not edit the copy in the vault. A later run replaces it.
