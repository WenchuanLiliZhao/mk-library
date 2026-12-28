#!/usr/bin/env python3
"""Build the pages of the structure view from the vault.

The script reads the wiki-nodes, the review base, the macros, the figures, and
the Lean modules of the vault, and writes `nodes/*.html`, `contents.html`,
`statements.html`, `data.js`, and `mathjax.js` beside this file. It needs the
standard library only, and it changes nothing in the vault.

    python3 build.py
"""

from __future__ import annotations

import datetime
import html
import json
import re
import shutil
import sys
import unicodedata
from dataclasses import dataclass, field
from pathlib import Path
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
VAULT = HERE.parents[2] / "mk-obsidian"
NODES = VAULT / "wiki-nodes"
BASE = VAULT / "review" / "node-review.base"
MACROS = VAULT / ".obsidian" / "plugins" / "latex-macros-preamble" / "data.json"

# Every link of a rendered passage starts with this token. A page replaces it
# with its own path to the directory of this file, and `site.js` does the same
# for the passages of `data.js`.
ROOT = "@@ROOT@@"

PARTS = ["Statement", "Convention", "Declaration", "Verification", "Proof", "Remark"]

# The parts that fold, and whether each starts open.
FOLDS = {"Declaration": False, "Verification": False, "Proof": True}

# The label of the statement is the type of the node.
STATEMENT_LABEL = {
    "axiom": "Axiom",
    "definition": "Definition",
    "theorem": "Theorem",
    "opening": "Statement",
}

# The parts whose links a node uses, and the parts whose links it cites.
USES = ("Statement", "Convention", "Declaration")
CITES = ("Verification", "Proof", "Remark")

POINTER = "This comment belongs to the nearest paragraph above"


def esc(text: str) -> str:
    return html.escape(text, quote=False)


def attr(text: str) -> str:
    return html.escape(text, quote=True)


def nfc(text: str) -> str:
    return unicodedata.normalize("NFC", text)


def fold(text: str) -> str:
    """The form in which a name is compared: lowercase, without diacritics."""
    text = unicodedata.normalize("NFKD", text.lower())
    text = "".join(ch for ch in text if not unicodedata.combining(ch))
    text = re.sub(r"[\u2010-\u2015]", "-", text)
    text = re.sub(r"[\u2018\u2019]", "'", text)
    return " ".join(text.split())


def stem(text: str) -> str:
    """The folded form with the plural endings removed. `site.js` has the same function."""
    words = []
    for word in fold(text).split():
        if len(word) > 4 and word.endswith("ies"):
            word = word[:-3] + "y"
        elif word.endswith(("sses", "xes", "ches", "shes")):
            word = word[:-2]
        elif len(word) > 3 and word.endswith("s") and not word.endswith("ss"):
            word = word[:-1]
        words.append(word)
    return " ".join(words)


def anchor(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", fold(text)).strip("-")


def plain(markup: str) -> str:
    return html.unescape(re.sub(r"<[^>]+>", "", markup))


def warn(message: str) -> None:
    print(f"warning: {message}", file=sys.stderr)


# ---------------------------------------------------------------------------
# Reading the vault


def read_note(path: Path) -> tuple[dict, str]:
    text = path.read_text(encoding="utf-8")
    match = re.match(r"---\n(.*?)\n---\n", text, re.S)
    if not match:
        raise SystemExit(f"{path}: no front matter")
    meta: dict = {}
    key = ""
    for line in match.group(1).splitlines():
        item = re.match(r"\s+-\s+(.*)$", line)
        if item:
            meta[key].append(item.group(1).strip().strip("\"'"))
            continue
        key, _, value = line.partition(":")
        key = key.strip()
        value = value.strip().strip("\"'")
        meta[key] = value if value else []
    return meta, text[match.end():]


def read_base(path: Path) -> dict[str, dict[str, list[str]]]:
    """The views of the review base: for each name, its `groupOrder` and `manualOrder`."""
    views: dict[str, dict[str, list[str]]] = {}
    view: dict[str, list[str]] | None = None
    key = None
    for line in path.read_text(encoding="utf-8").splitlines():
        if re.match(r"^  - type:", line):
            view = {}
            key = None
            continue
        if view is None:
            continue
        name = re.match(r"^    name:\s*(.*)$", line)
        if name:
            views[name.group(1).strip().strip("\"'")] = view
            continue
        opened = re.match(r"^    (\w+):\s*$", line)
        if opened:
            key = opened.group(1)
            view[key] = []
            continue
        item = re.match(r"^      - (.*)$", line)
        if item and key in ("groupOrder", "manualOrder"):
            view[key].append(item.group(1).strip().strip("\"'"))
            continue
        if re.match(r"^    \S", line):
            key = None
    return views


def read_macros(path: Path) -> dict:
    macros = {}
    for macro in json.loads(path.read_text(encoding="utf-8"))["macros"]:
        definition = macro["definition"]
        count = max((int(n) for n in re.findall(r"#(\d)", definition)), default=0)
        macros[macro["name"]] = [definition, count] if count else definition
    return macros


# ---------------------------------------------------------------------------
# The notes


@dataclass
class Block:
    kind: str  # p, h3, h4, list, decl, figure, full
    html: str
    title: str = ""  # the rendered title of a heading
    head: bool = False  # the block opens an item under a level-four heading


@dataclass
class Part:
    name: str
    blocks: list[Block]
    links: list[str]


@dataclass
class Node:
    slug: str
    path: Path
    meta: dict
    body: str
    parts: list[Part] = field(default_factory=list)
    uses: list[str] = field(default_factory=list)
    cites: list[str] = field(default_factory=list)
    used_in: list[str] = field(default_factory=list)
    cited_in: list[str] = field(default_factory=list)

    @property
    def title(self) -> str:
        return self.meta["aliases"][0]

    @property
    def kind(self) -> str:
        return self.meta["type"]

    @property
    def category(self) -> str:
        return self.meta["category"]

    @property
    def section(self) -> str:
        return self.meta["sub-category"]

    def part(self, name: str) -> Part | None:
        return next((part for part in self.parts if part.name == name), None)


MATH_DISPLAY = re.compile(r"\$\$(.+?)\$\$", re.S)
MATH_INLINE = re.compile(r"\$([^$\n]+?)\$")
WIKILINK = re.compile(r"\[\[([^\]|]+?)(?:\|([^\]]+?))?\]\]")
BOLD = re.compile(r"\*\*(.+?)\*\*", re.S)
EM_STAR = re.compile(r"(?<![\w*])\*(?!\s)([^*]+?)(?<!\s)\*(?![\w*])")
EM_UNDER = re.compile(r"(?<!\w)_(?!\s)([^_]+?)(?<!\s)_(?!\w)")
HEADING = re.compile(r"(#{3,6})\s+(.*)")
BULLET = re.compile(r"[-*] ")
ENTRY = re.compile(r"^([A-Z][A-Za-z ]{1,24}): (.*)$", re.S)


def tokenize(lines: list[str]) -> list[tuple]:
    tokens: list[tuple] = []
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        text = line.strip()
        if not text:
            i += 1
            continue
        if text == "%%":
            j = i + 1
            while j < n and lines[j].strip() != "%%":
                j += 1
            tokens.append(("comment", lines[i + 1:j]))
            i = j + 1
            continue
        heading = HEADING.match(line)
        if heading:
            tokens.append(("head", len(heading.group(1)), heading.group(2).strip()))
            i += 1
            continue
        if text.startswith(">"):
            block = []
            while i < n and lines[i].strip().startswith(">"):
                block.append(re.sub(r"^\s*>\s?", "", lines[i]))
                i += 1
            tokens.append(("callout", block))
            continue
        if BULLET.match(line):
            items = []
            while i < n and BULLET.match(lines[i]):
                items.append(lines[i][2:].strip())
                i += 1
            tokens.append(("list", items))
            continue
        paragraph: list[str] = []
        fenced = False
        while i < n:
            text = lines[i].strip()
            if text == "$$":
                fenced = not fenced
            elif not fenced and (
                not text
                or text == "%%"
                or text.startswith(">")
                or HEADING.match(lines[i])
                or BULLET.match(lines[i])
            ):
                break
            paragraph.append(lines[i])
            i += 1
        tokens.append(("para", "\n".join(paragraph)))
    return tokens


class Renderer:
    """Turns the markdown of one note into blocks, and records the links it meets."""

    def __init__(self, node: Node, slugs: set[str]):
        self.node = node
        self.slugs = slugs
        self.links: list[str] = []

    def inline(self, text: str) -> str:
        kept: list[str] = []

        def keep(markup: str) -> str:
            kept.append(markup)
            return f"\x00{len(kept) - 1}\x00"

        text = MATH_DISPLAY.sub(lambda m: keep("\\[" + esc(m.group(1).strip()) + "\\]"), text)
        text = MATH_INLINE.sub(lambda m: keep("\\(" + esc(m.group(1)) + "\\)"), text)
        text = esc(text)
        text = BOLD.sub(r"<strong>\1</strong>", text)
        text = EM_STAR.sub(r"<em>\1</em>", text)
        text = EM_UNDER.sub(r"<em>\1</em>", text)
        text = WIKILINK.sub(self.link, text)
        return re.sub(r"\x00(\d+)\x00", lambda m: kept[int(m.group(1))], text)

    def link(self, match: re.Match) -> str:
        target, text = match.group(1), match.group(2)
        slug = nfc(html.unescape(target).split("#")[0].rsplit("/", 1)[-1])
        if text is None:
            text = esc(slug)
        if slug not in self.slugs:
            warn(f"{self.node.slug}: the link to {target} names no wiki-node")
            return text
        self.links.append(slug)
        return f'<a class="wl" href="{ROOT}nodes/{quote(slug)}.html" data-node="{attr(slug)}">{text}</a>'

    def render(self, lines: list[str]) -> list[Block]:
        blocks: list[Block] = []
        for token in tokenize(lines):
            kind = token[0]
            if kind == "head":
                level, title = token[1], self.inline(token[2])
                if level == 3:
                    blocks.append(Block("h3", f"<h3>{title}</h3>", title=title))
                else:
                    blocks.append(Block("h4", f"<h4>{title}</h4>", title=title, head=True))
            elif kind == "para":
                body = self.inline(token[1])
                if blocks and blocks[-1].kind == "h4":
                    # A level-four heading runs into the paragraph it opens.
                    title = blocks.pop().title
                    if not plain(title).rstrip().endswith((".", "?", "!", ":")):
                        title += "."
                    blocks.append(Block(
                        "p",
                        f'<p class="step"><span class="runin" role="heading" aria-level="4">{title}</span> {body}</p>',
                        head=True,
                    ))
                else:
                    blocks.append(Block("p", f"<p>{body}</p>"))
            elif kind == "list":
                blocks.append(self.list(token[1]))
            elif kind == "callout":
                block = self.callout(token[1])
                if block:
                    blocks.append(block)
            elif kind == "comment":
                block = self.comment(token[1])
                if block:
                    blocks.append(block)
        return blocks

    def list(self, items: list[str]) -> Block:
        entries = [ENTRY.match(item) for item in items]
        if all(entries):
            # The labelled items of an entry of a declaration. Items with one
            # label stand under that label once.
            rows, previous = [], None
            for entry in entries:
                label, text = entry.group(1), entry.group(2)
                if label != previous:
                    rows.append(f"<dt>{esc(label)}</dt>")
                rows.append(f'<dd class="{anchor(label)}">{self.inline(text)}</dd>')
                previous = label
            return Block("decl", f'<dl class="decl">{"".join(rows)}</dl>')
        rows = "".join(f"<li>{self.inline(item)}</li>" for item in items)
        return Block("list", f"<ul>{rows}</ul>")

    def callout(self, lines: list[str]) -> Block | None:
        head = re.match(r"\[!(\w+)\]\s*(.*)", lines[0])
        if not head or head.group(1) != "figure":
            # A todo block and an issue block are not passages of the note.
            return None
        drawings = []
        for line in lines[1:]:
            embed = re.search(r"!\[\[(.+?)\]\]", line)
            if not embed:
                continue
            path = (self.node.path.parent / embed.group(1)).resolve()
            if not path.is_file():
                warn(f"{self.node.slug}: the figure {embed.group(1)} is missing")
                continue
            drawing = path.read_text(encoding="utf-8")
            drawings.append(re.sub(r"<\?xml.*?\?>", "", drawing).strip())
        caption = self.inline(head.group(2)) if head.group(2) else ""
        caption = f"<figcaption>{caption}</figcaption>" if caption else ""
        return Block("figure", f'<figure>{"".join(drawings)}{caption}</figure>')

    def comment(self, lines: list[str]) -> Block | None:
        while lines and not lines[0].strip():
            lines = lines[1:]
        if not lines or not lines[0].strip().startswith(POINTER):
            return None
        inner = "".join(block.html for block in self.render(lines[1:]))
        return Block(
            "full",
            '<details class="full"><summary title="This paragraph, with every step written out">In full</summary>'
            f'<div class="full-body">{inner}</div></details>',
        )


def read_nodes() -> dict[str, Node]:
    nodes: dict[str, Node] = {}
    for path in sorted(NODES.rglob("*.md")):
        meta, body = read_note(path)
        slug = nfc(path.stem)
        nodes[slug] = Node(slug, path, meta, body)
    slugs = set(nodes)
    for node in nodes.values():
        name, lines = None, []
        sections: list[tuple[str, list[str]]] = []
        for line in node.body.splitlines():
            mark = re.match(r"^## _(.+)_\s*$", line)
            if mark:
                if name:
                    sections.append((name, lines))
                name, lines = mark.group(1), []
            else:
                lines.append(line)
        if name:
            sections.append((name, lines))
        for name, lines in sections:
            if name not in PARTS:
                warn(f"{node.slug}: the section {name} is not a part of a node")
            renderer = Renderer(node, slugs)
            blocks = renderer.render(lines)
            node.parts.append(Part(name, blocks, renderer.links))
    return nodes


def reading_order(nodes: dict[str, Node], views: dict) -> list[tuple[str, list[tuple[str, list[str]]]]]:
    """The book: each category with its sections, and each section with its nodes."""
    overview = views["Overview"]
    book = []
    seen: set[str] = set()
    for category in overview["groupOrder"]:
        view = views.get(category)
        if view is None:
            # The category of the opening node has no view of its own.
            listed = [(category, overview["manualOrder"])]
        else:
            listed = [(section, view["manualOrder"]) for section in view["groupOrder"]]
        sections = []
        for section, order in listed:
            members = []
            for entry in order:
                slug = nfc(Path(entry).stem)
                node = nodes.get(slug)
                if node and node.category == category and node.section == section and slug not in seen:
                    members.append(slug)
                    seen.add(slug)
            if members:
                sections.append((section, members))
        book.append((category, sections))
    for slug in nodes:
        if slug not in seen:
            warn(f"{slug}: the review base does not list the node")
    return book


def link_graph(nodes: dict[str, Node], order: list[str]) -> None:
    place = {slug: i for i, slug in enumerate(order)}

    def unique(slugs, without):
        seen = set(without)
        out = []
        for slug in slugs:
            if slug not in seen:
                seen.add(slug)
                out.append(slug)
        return out

    for node in nodes.values():
        uses = [slug for part in node.parts if part.name in USES for slug in part.links]
        cites = [slug for part in node.parts if part.name in CITES for slug in part.links]
        node.uses = unique(uses, [node.slug])
        node.cites = unique(cites, [node.slug, *node.uses])
    for node in nodes.values():
        for slug in node.uses:
            nodes[slug].used_in.append(node.slug)
        for slug in node.cites:
            nodes[slug].cited_in.append(node.slug)
    for node in nodes.values():
        for group in (node.uses, node.cites, node.used_in, node.cited_in):
            group.sort(key=lambda slug: place.get(slug, len(place)))


# ---------------------------------------------------------------------------
# The pages


def count(n: int, noun: str) -> str:
    return f"{n} {noun}" if n == 1 else f"{n} {noun}s"


def with_qed(blocks: list[Block]) -> str:
    """The blocks of a proof, closed by the mark that ends it."""
    mark = '<span class="qed" aria-hidden="true"></span>'
    last = max((i for i, block in enumerate(blocks) if block.kind != "full"), default=None)
    out = []
    for i, block in enumerate(blocks):
        markup = block.html
        if i == last and block.kind == "p":
            markup = markup[: -len("</p>")] + mark + "</p>"
        out.append(markup)
        if i == last and block.kind != "p":
            out.append(f'<p class="qed-line">{mark}</p>')
    return "".join(out)


def part_markup(node: Node, part: Part) -> str:
    ident = part.name.lower()
    label = STATEMENT_LABEL.get(node.kind, "Statement") if part.name == "Statement" else part.name
    if part.name in ("Verification", "Proof"):
        inner = with_qed(part.blocks)
    else:
        inner = "".join(block.html for block in part.blocks)
    if part.name not in FOLDS:
        return (
            f'<section class="part" id="{ident}" data-part="{ident}">'
            f'<h2 class="label">{label}</h2><div class="body">{inner}</div></section>'
        )
    if part.name == "Declaration":
        hint = " · ".join(block.title for block in part.blocks if block.kind == "h3")
    else:
        hint = count(sum(1 for block in part.blocks if block.kind == "p"), "paragraph")
    opened = " open" if FOLDS[part.name] else ""
    return (
        f'<details class="part" id="{ident}" data-part="{ident}"{opened}>'
        f'<summary><h2 class="label">{label}</h2><span class="hint">{hint}</span></summary>'
        f'<div class="body">{inner}</div></details>'
    )


def statement(node: Node, full: bool) -> str:
    part = node.part("Statement")
    if part is None:
        return ""
    return "".join(block.html for block in part.blocks if full or block.kind != "full")


def convention_terms(node: Node) -> tuple[list[str], dict[str, int]]:
    """The items of the convention, and the item in which each italic term stands."""
    part = node.part("Convention")
    if part is None:
        return [], {}
    items: list[list[Block]] = []
    for block in part.blocks:
        if block.head or not items:
            items.append([])
        items[-1].append(block)
    markup = ["".join(block.html for block in item if block.kind != "full") for item in items]
    terms: dict[str, int] = {}
    for i, item in enumerate(markup):
        for term in re.findall(r"<em>(.*?)</em>", item, re.S):
            terms.setdefault(stem(plain(term)), i)
    return markup, terms


def wikilink(nodes: dict[str, Node], slug: str) -> str:
    return (
        f'<a class="wl" href="{ROOT}nodes/{quote(slug)}.html" data-node="{attr(slug)}">'
        f"{esc(nodes[slug].title)}</a>"
    )


def link_list(nodes: dict[str, Node], slugs: list[str], current: str | None = None) -> str:
    items = []
    for slug in slugs:
        if slug == current:
            items.append(f'<li aria-current="page">{esc(nodes[slug].title)}</li>')
        else:
            items.append(f"<li>{wikilink(nodes, slug)}</li>")
    return f'<ul class="inline">{"".join(items)}</ul>'


def head(title: str, root: str) -> str:
    return f"""<!DOCTYPE html>
<html lang="en" data-root="{root}">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{esc(title)}</title>
  <link rel="stylesheet" href="{root}site.css">
  <script>
    document.documentElement.classList.add("typesetting");
    setTimeout(function () {{ document.documentElement.classList.remove("typesetting"); }}, 3000);
  </script>
  <script src="{root}mathjax.js"></script>
  <script src="{root}data.js" defer></script>
  <script src="{root}site.js" defer></script>
  <script src="https://cdn.jsdelivr.net/npm/mathjax@4/tex-chtml.js" defer></script>
</head>
"""


def running_head(root: str, where: list[tuple[str, str | None]], current: str = "") -> str:
    crumbs = "".join(
        f'<li><a href="{root}{href}">{esc(text)}</a></li>' if href else f"<li>{esc(text)}</li>"
        for text, href in where
    )
    tools = []
    for text, href in (("Contents", "contents.html"), ("Statements", "statements.html")):
        mark = ' aria-current="page"' if text == current else ""
        tools.append(f'<a href="{root}{href}"{mark}>{text}</a>')
    return f"""<header class="head">
  <nav class="where" aria-label="Position">
    <a class="mark" href="{root}contents.html">mklib</a>
    <ol>{crumbs}</ol>
  </nav>
  <nav class="tools" aria-label="Library">
    {"".join(tools)}
    <button type="button" data-search aria-keyshortcuts="/">Search <kbd>/</kbd></button>
  </nav>
</header>
"""


def page(title: str, root: str, body_class: str, header: str, main: str) -> str:
    markup = f"{head(title, root)}<body class=\"{body_class}\">\n{header}{main}\n</body>\n</html>\n"
    return markup.replace(ROOT, root)


def node_page(nodes: dict[str, Node], node: Node, order: list[str], siblings: list[str]) -> str:
    root = "../"
    parts = "\n".join(part_markup(node, part) for part in node.parts)

    rows = []
    modules = []
    for module in node.meta.get("lean", []):
        source = VAULT / module
        if not source.is_file():
            warn(f"{node.slug}: the module {module} is missing")
            continue
        name = module.removeprefix("lean/")
        modules.append(
            f'<details class="module"><summary>{esc(name)}</summary>'
            f'<pre class="lean">{esc(source.read_text(encoding="utf-8").rstrip())}</pre></details>'
        )
    if modules:
        rows.append(("Checked in Lean", "".join(modules)))
    cites = "Verification cites" if node.kind == "definition" else "Proof cites"
    for label, slugs in (
        ("Statement uses", node.uses),
        (cites, node.cites),
        ("Used in statements", node.used_in),
        ("Cited in proofs", node.cited_in),
    ):
        if slugs:
            rows.append((label, link_list(nodes, slugs)))
    if len(siblings) > 1:
        rows.append((node.section, link_list(nodes, siblings, node.slug)))
    changed = datetime.date.fromisoformat(node.meta["update"])
    rows.append((
        "Record",
        f'{esc(node.meta["status"].capitalize())}. Last changed on '
        f'<time datetime="{changed.isoformat()}">{changed.day} {changed:%B} {changed.year}</time>.',
    ))
    apparatus = "".join(f'<div class="row"><dt>{esc(label)}</dt><dd>{value}</dd></div>' for label, value in rows)

    place = order.index(node.slug)
    turn = []
    if place > 0:
        before = nodes[order[place - 1]]
        turn.append(
            f'<a class="prev" rel="prev" href="{quote(before.slug)}.html" title="Previous (←)">'
            f"<small>Previous</small>{esc(before.title)}</a>"
        )
    if place + 1 < len(order):
        after = nodes[order[place + 1]]
        turn.append(
            f'<a class="next" rel="next" href="{quote(after.slug)}.html" title="Next (→)">'
            f"<small>Next</small>{esc(after.title)}</a>"
        )

    where: list[tuple[str, str | None]] = [(node.category, f"contents.html#{anchor(node.category)}")]
    if node.section != node.category:
        where.append((node.section, f"contents.html#{anchor(node.section)}"))

    main = f"""<main>
  <article>
    <h1>{esc(node.title)}</h1>
{parts}
  </article>
  <dl class="apparatus">{apparatus}</dl>
  <nav class="turn" aria-label="Reading order">{"".join(turn)}</nav>
</main>"""
    return page(f"{node.title} · mklib", root, "node", running_head(root, where), main)


def contents_page(nodes: dict[str, Node], book) -> str:
    kinds = {kind: sum(1 for node in nodes.values() if node.kind == kind) for kind in ("axiom", "definition", "theorem")}
    groups = []
    for category, sections in book:
        titled = any(section != category for section, _ in sections)
        if titled:
            groups.append(f'<h2 class="chapter" id="{anchor(category)}">{esc(category)}</h2>')
        for section, members in sections:
            rows = "".join(
                f'<li>{wikilink(nodes, slug)}<span class="kind">{STATEMENT_LABEL[nodes[slug].kind] if nodes[slug].kind != "opening" else ""}</span></li>'
                for slug in members
            )
            level = "h3" if titled else "h2"
            groups.append(
                f'<section class="group" id="{anchor(section)}">'
                f'<{level} class="label">{esc(section)}</{level}><ol>{rows}</ol></section>'
            )
    main = f"""<main class="toc">
  <h1>mklib</h1>
  <p class="lede">Morse–Kelley set theory, stated as notes and checked in Lean. The library holds {count(kinds["axiom"], "axiom")}, {count(kinds["definition"], "definition")}, and {count(kinds["theorem"], "theorem")}, and the order below is the order in which they are read.</p>
{chr(10).join(groups)}
</main>"""
    return page("Contents · mklib", "", "contents", running_head("", [], "Contents"), main)


def statements_page(nodes: dict[str, Node], book) -> str:
    groups = []
    for category, sections in book:
        titled = any(section != category for section, _ in sections)
        if titled:
            groups.append(f'<h2 class="chapter">{esc(category)}</h2>')
        for section, members in sections:
            entries = []
            for slug in members:
                node = nodes[slug]
                entries.append(
                    f'<article class="entry part" data-kind="{node.kind}">'
                    f'<h4 class="label">{STATEMENT_LABEL[node.kind]}</h4>'
                    f'<div class="body"><p class="name"><a href="{ROOT}nodes/{quote(slug)}.html">{esc(node.title)}</a></p>'
                    f"{statement(node, full=True)}</div></article>"
                )
            has = " ".join(sorted({nodes[slug].kind for slug in members}))
            title = f'<h3 class="section-title">{esc(section)}</h3>' if titled else ""
            groups.append(f'<section class="group" data-has="{has}">{title}{"".join(entries)}</section>')
    main = f"""<main class="sheet">
  <h1>Statements</h1>
  <p class="lede">Every statement of the library in the order of reading, without its proof. The title of a statement leads to its node.</p>
  <nav class="filter" aria-label="Kind">
    <a href="#all">All</a><a href="#axioms">Axioms</a><a href="#definitions">Definitions</a><a href="#theorems">Theorems</a>
  </nav>
{chr(10).join(groups)}
</main>"""
    return page("Statements · mklib", "", "statements", running_head("", [("Statements", None)], "Statements"), main)


def library_data(nodes: dict[str, Node], order: list[str]) -> str:
    data = {"order": order, "nodes": {}}
    for slug in order:
        node = nodes[slug]
        names = []
        for alias in node.meta["aliases"]:
            folded = fold(alias)
            if folded not in names:
                names.append(folded)
        items, terms = convention_terms(node)
        entry = {
            "t": node.title,
            "k": STATEMENT_LABEL[node.kind] if node.kind != "opening" else "Opening",
            "s": node.section,
            "a": names,
            "st": statement(node, full=False),
        }
        if terms:
            entry["cv"] = items
            entry["ct"] = terms
        data["nodes"][slug] = entry
    return "window.MKLIB = " + json.dumps(data, ensure_ascii=False, separators=(",", ":")) + ";\n"


def mathjax_config(macros: dict) -> str:
    return f"""MathJax = {{
  output: {{ font: "mathjax-bonum", displayOverflow: "overflow" }},
  tex: {{
    inlineMath: [["\\\\(", "\\\\)"]],
    displayMath: [["\\\\[", "\\\\]"]],
    macros: {json.dumps(macros, ensure_ascii=False, indent=6)[:-1]}    }}
  }},
  startup: {{
    pageReady() {{
      const restore = window.mklibPrepare ? window.mklibPrepare() : null;
      return MathJax.startup.defaultPageReady().then(() => {{
        if (restore) restore();
        document.documentElement.classList.remove("typesetting");
      }});
    }}
  }}
}};
"""


def main() -> None:
    nodes = read_nodes()
    book = reading_order(nodes, read_base(BASE))
    order = [slug for _, sections in book for _, members in sections for slug in members]
    link_graph(nodes, order)

    out = HERE / "nodes"
    if out.exists():
        shutil.rmtree(out)
    out.mkdir()
    for _, sections in book:
        for _, members in sections:
            for slug in members:
                (out / f"{slug}.html").write_text(node_page(nodes, nodes[slug], order, members), encoding="utf-8")
    (HERE / "contents.html").write_text(contents_page(nodes, book), encoding="utf-8")
    (HERE / "statements.html").write_text(statements_page(nodes, book), encoding="utf-8")
    (HERE / "data.js").write_text(library_data(nodes, order), encoding="utf-8")
    (HERE / "mathjax.js").write_text(mathjax_config(read_macros(MACROS)), encoding="utf-8")
    print(f"{len(order)} nodes written to {out.relative_to(HERE)}/")


if __name__ == "__main__":
    main()
