# Things CMU

Things CMU is a theme for the vault `../mk-obsidian`. It leaves Things as it is, and it sets the reading in Computer Modern Unicode, so a letter in the prose and the same letter in a formula share the ascender, the x-height, and the descender.

The sheet in this directory is the source. The vault does not read it from here. Obsidian registers a theme only when the name in `manifest.json` is the folder name, which is why that name is `Things-CMU`. It then reads `theme.css` as text and places that text in a style element, so a relative import of Things and a relative font address do not resolve. `install.py` inlines the Things sheet and embeds the six font files, and writes the result into the vault.

## What it changes

Live Preview and Reading view take CMU Serif for the prose. Emphasis takes CMU Serif Italic, and a bold word takes CMU Serif Bold. The italic is the italic file. The sheet sets `font-synthesis-style: none`, so the roman is not slanted in its place. Code, in the same two views, takes CMU Typewriter Text, at the size Obsidian already gives code.

A character the CMU file does not contain, Han among them, falls through to Songti, then to Source Han Serif. Those faces do not share the Latin metrics. The Latin letters stay in CMU.

The sizes are unchanged. At one em, measured from the files:

| | CMU Serif | MathJax TeX, the face Obsidian uses |
| --- | --- | --- |
| x | 0 to 0.431 | 0 to 0.431 |
| h, d, l | 0 to 0.694 | 0 to 0.694 |
| p | −0.194 to 0.442 | −0.194 to 0.442 |
| italic x | −0.011 to 0.442 | −0.011 to 0.442 |

The typewriter shares the x-height, 0.431. Its ascender is shorter, 0.611, and its p falls to 0.222. That is the typewriter of this family, not the roman.

## What it leaves alone

Colors, sizes, the sidebar, the tabs, the controls, and Source mode stay with Things. A frontmatter line in Live Preview stays on the editor face. The properties stay on the interface face. The Things theme itself is not edited. Formulas stay on the MathJax TeX face Obsidian ships. This theme does not replace that face.

## The files

`theme.css` holds only the faces and the rules for the reading. It does not contain the Things sheet. The copy in the vault does, because `install.py` writes Things in front of these rules.

`fonts/` holds six files, unmodified, and `fonts/OFL.txt`.

| File | Face |
| --- | --- |
| `cmunrm.ttf` | CMU Serif Roman |
| `cmunbx.ttf` | CMU Serif Bold |
| `cmunti.ttf` | CMU Serif Italic |
| `cmunbi.ttf` | CMU Serif BoldItalic |
| `cmuntt.ttf` | CMU Typewriter Text |
| `cmunit.ttf` | CMU Typewriter Text Italic |

The fonts are Computer Modern Unicode, by Andrey V. Panov, under the SIL Open Font License 1.1. The reserved family name is “Computer Modern Unicode fonts”. These files are the originals. The license is `fonts/OFL.txt`.

## Install

From `obsidian-plugins/`, with Things already present in the vault:

```bash
python3 things-cmu/install.py
```

The script replaces `../mk-obsidian/.obsidian/themes/Things-CMU/`. In `../mk-obsidian/.obsidian/appearance.json`, set `cssTheme` to `Things-CMU`. That string is the folder name, and it is also the name in the manifest. Reload Obsidian if it was already open. Copying `theme.css` by hand does not install the theme.

## Update

Change the files here, then run `install.py` again. Do not edit the copy in the vault. A later run replaces it. Reload Obsidian so it reads the new sheet.
