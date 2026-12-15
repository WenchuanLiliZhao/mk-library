# Bases manual order

The plugin id is `bases-manual-order`. It adds a Bases layout named Manual order. The layout repeats the built-in table: the same class names, the same column widths, and the same cell renderers, inside the view's own scrollport, so a wide row scrolls instead of shrinking. Each file is a row, and the handle at the left of a row drags the row. Arrow Up and Arrow Down, while the handle has focus, move the row one place. The file name is an internal link to the note. A note property is shown in the property editor of its type, as in the built-in table, and an edit there writes the note's frontmatter. A file property or a formula is shown as its rendered value. Dragging a property heading, or pressing Arrow Left or Arrow Right while that heading has focus, rewrites the view's property order. When the view groups its rows, each group has a heading. A click on the heading folds or unfolds the group, and the fold is kept in the same place as the built-in views, so a group folded here stays folded there. The heading places the grip, then a chevron, then the property name and the value, in that order, packed at the left. While the group is open the chevron points down, and while it is closed the chevron points right. The turn is animated. A boolean value is written true or false. The grip drags the group, and Arrow Up or Arrow Down while the heading has focus moves it one place. The order is stored on the view under `groupOrder`, in the form the built-in views read. The edge of a property heading resizes that column, and a double click on the edge clears the width. The context menu of a heading hides the column, and resets its width when one is stored. Widths are stored on the view under `columnSize`. A column without a stored width takes the width of its longest value, at least the theme's minimum, and the last such column fills the rest of the pane. Unlike the built-in table, that width has no maximum, so a long value widens the table and is reached by scrolling instead of being clipped. In this library, Obsidian loads the built files from `../../mk-obsidian/.obsidian/plugins/bases-manual-order/`.

The order is a list of vault paths stored on that view, under the key `manualOrder`. A filter that hides a file leaves its place in the list, and the file returns there when the filter shows it again. A drag reorders only the rows of one group. The group is a value of the file, so a drag does not move a file into another group. A file the list has not yet recorded keeps the relative order Bases supplied and follows the files the list already records. The first drag records the rows then on screen. A file that later joins the result follows those rows until it is moved. A path whose file has been deleted is removed from the list on the next drag.

Bases applies the toolbar sort and the result limit before it hands the rows to this layout. The manual order then rearranges those rows. A file excluded by the limit is not among them; raising the limit places it after the recorded rows until it is moved. Reordering does not write the notes; only an edit in a property cell does.

`../../mk-obsidian/.obsidian/community-plugins.json` lists `bases-manual-order`. Without that entry the copied files do not load. The same install is stated in `../AGENTS.md`. Bases itself has to be enabled, or the layout is not registered. After the copy, reload Obsidian, open a base, and choose Manual order from the layout menu of the view.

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
mkdir -p ../../mk-obsidian/.obsidian/plugins/bases-manual-order
cp main.js manifest.json styles.css \
  ../../mk-obsidian/.obsidian/plugins/bases-manual-order/
```

Reload Obsidian after the copy, so the base reads the new `main.js`. Turning the plugin off and on again is not enough for a base that is already open: that tab keeps the old view until it is reopened.
