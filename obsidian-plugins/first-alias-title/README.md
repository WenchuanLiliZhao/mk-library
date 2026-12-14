# First alias title

The plugin id is `first-alias-title`. In Live Preview and in reading view it shows the first alias above the properties. In this library, Obsidian loads the built files from `../../mk-obsidian/.obsidian/plugins/first-alias-title/`.

The title is the first entry of `aliases` when that field is a list, and the string itself when the field is a string. A missing, empty, or blank alias leaves the note without this title. Source mode, the file explorer, the tab title, embeds, and hover previews are left as Obsidian draws them.

In Live Preview the title can be edited. Leaving it, or pressing Enter while an input method is not composing, writes the text back to the first alias through the frontmatter. The other aliases stay, and the filename stays. A blank result is not written, and the title returns to the alias it had. Escape restores that alias and moves focus away. Reading view shows the same title and does not accept edits.

The built-in inline title stays hidden. It is only the place above the properties where this title is inserted, because editing that element renames the file.

`../../mk-obsidian/.obsidian/community-plugins.json` lists `first-alias-title`. Without that entry the copied files do not load. The same install is stated in `../AGENTS.md`.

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
mkdir -p ../../mk-obsidian/.obsidian/plugins/first-alias-title
cp main.js manifest.json styles.css \
  ../../mk-obsidian/.obsidian/plugins/first-alias-title/
```

Reload Obsidian after the copy, so the editor reads the new `main.js`.
