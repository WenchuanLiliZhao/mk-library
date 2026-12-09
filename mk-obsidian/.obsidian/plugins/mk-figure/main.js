"use strict";

const obsidian = require("obsidian");

const DEFAULT_WIDTH = "100%";
const MAX_FIGURE_PX = 700;
const MIN_DRAG_PX = 80;
const DRAG_CLICK_PX = 4;

// An <img> cannot read the page's custom properties, so an SVG is parsed and inlined.
const FIGURE_HEADER = /^(\s*>\s*)\[!\s*figure\s*(?:\|\s*([^\]]*?)\s*)?\]([+-])?(.*)$/i;
const WIDTH_PERCENT = /^(\d+(?:\.\d+)?)\s*%$/;
const WIDTH_PIXELS = /^(\d+(?:\.\d+)?)\s*px$/i;
const WIDTH_NUMBER = /^(\d+(?:\.\d+)?)$/;
const IMAGE_EXT = /\.(svg|png|jpe?g|gif|webp|bmp|avif)$/i;

function domParserClass() {
	if (typeof DOMParser !== "undefined") return DOMParser;
	if (typeof globalThis !== "undefined" && globalThis.DOMParser) return globalThis.DOMParser;
	return null;
}

function xmlSerializerClass() {
	if (typeof XMLSerializer !== "undefined") return XMLSerializer;
	if (typeof globalThis !== "undefined" && globalThis.XMLSerializer) return globalThis.XMLSerializer;
	return null;
}

function localNameOf(node) {
	const raw = node.localName || node.nodeName || "";
	const parts = String(raw).split(":");
	return parts[parts.length - 1].toLowerCase();
}

function attrLocal(attr) {
	const raw = attr.localName || attr.name || "";
	const parts = String(raw).split(":");
	return parts[parts.length - 1].toLowerCase();
}

function snapshotAttributes(el) {
	const list = [];
	const attrs = el.attributes;
	if (!attrs) return list;
	for (let i = 0; i < attrs.length; i++) list.push(attrs[i]);
	return list;
}

function removeAttr(el, attr) {
	if (attr.namespaceURI && typeof el.removeAttributeNS === "function") {
		el.removeAttributeNS(attr.namespaceURI, attr.localName || attrLocal(attr));
	}
	if (typeof el.removeAttribute === "function") el.removeAttribute(attr.name);
}

function removeNode(node) {
	if (!node.parentNode) return;
	if (typeof node.remove === "function") node.remove();
	else node.parentNode.removeChild(node);
}

function walkElements(root, visit) {
	const stack = [root];
	while (stack.length) {
		const el = stack.pop();
		visit(el);
		const children = el.childNodes;
		if (!children) continue;
		for (let i = children.length - 1; i >= 0; i--) {
			if (children[i].nodeType === 1) stack.push(children[i]);
		}
	}
}

// orientation is an SVG marker attribute, not an event handler.
function isEventAttribute(name) {
	return name.startsWith("on") && name !== "orientation";
}

function isJavascriptUrl(value) {
	return /^\s*javascript:/i.test(String(value || ""));
}

function stripRootSizeStyle(el) {
	const style = el.getAttribute("style");
	if (!style) return;
	const kept = style.split(";").map((part) => part.trim()).filter((part) => {
		if (!part) return false;
		const prop = part.split(":")[0].trim().toLowerCase();
		return prop !== "width" && prop !== "height";
	});
	if (kept.length === 0) el.removeAttribute("style");
	else el.setAttribute("style", kept.join("; "));
}

function parseSvgDocument(markup) {
	const Parser = domParserClass();
	if (!Parser || typeof markup !== "string" || markup.trim() === "") return null;
	let parser;
	try {
		parser = new Parser({ onError: function () {} });
	} catch (err) {
		parser = new Parser();
	}
	let doc;
	try {
		doc = parser.parseFromString(markup, "image/svg+xml");
	} catch (err) {
		return null;
	}
	if (!doc || !doc.documentElement) return null;
	if (localNameOf(doc.documentElement) !== "svg") return null;
	if (typeof doc.getElementsByTagName === "function") {
		const errors = doc.getElementsByTagName("parsererror");
		if (errors && errors.length > 0) return null;
	}
	return doc;
}

function sanitizeSvgDocument(doc) {
	if (!doc || !doc.documentElement) return null;
	const root = doc.documentElement;
	if (localNameOf(root) !== "svg") return null;
	const doomed = [];
	walkElements(root, (el) => {
		if (el === root) return;
		const name = localNameOf(el);
		if (name === "script" || name === "foreignobject") doomed.push(el);
	});
	for (let i = 0; i < doomed.length; i++) removeNode(doomed[i]);
	walkElements(root, (el) => {
		const attrs = snapshotAttributes(el);
		for (let i = 0; i < attrs.length; i++) {
			const attr = attrs[i];
			const local = attrLocal(attr);
			if (isEventAttribute(local)) {
				removeAttr(el, attr);
				continue;
			}
			if (local === "href" && isJavascriptUrl(attr.value)) removeAttr(el, attr);
		}
	});
	const sizeAttrs = snapshotAttributes(root);
	for (let i = 0; i < sizeAttrs.length; i++) {
		const local = attrLocal(sizeAttrs[i]);
		if (local === "width" || local === "height") removeAttr(root, sizeAttrs[i]);
	}
	stripRootSizeStyle(root);
	root.setAttribute("width", "100%");
	root.setAttribute("height", "auto");
	return root;
}

function sanitizeSvgMarkup(markup) {
	const doc = parseSvgDocument(markup);
	if (!doc) return null;
	const root = sanitizeSvgDocument(doc);
	if (!root) return null;
	const Serializer = xmlSerializerClass();
	if (!Serializer) return null;
	return new Serializer().serializeToString(root);
}

function parseWidthSpec(raw) {
	if (raw == null) return null;
	const text = String(raw).trim();
	if (!text) return null;
	let match = WIDTH_PERCENT.exec(text);
	if (match) {
		const value = Number(match[1]);
		if (!Number.isFinite(value) || value <= 0) return null;
		return { kind: "percent", value: value };
	}
	match = WIDTH_PIXELS.exec(text) || WIDTH_NUMBER.exec(text);
	if (!match) return null;
	const value = Number(match[1]);
	if (!Number.isFinite(value) || value <= 0) return null;
	return { kind: "px", value: value };
}

function formatCssNumber(value) {
	if (Number.isInteger(value)) return String(value);
	return String(value);
}

function resolveFigureWidth(metadata, defaultWidth) {
	const chosen = parseWidthSpec(metadata) || parseWidthSpec(defaultWidth) || { kind: "percent", value: 100 };
	if (chosen.kind === "px") {
		const px = Math.min(chosen.value, MAX_FIGURE_PX);
		return { width: formatCssNumber(px) + "px", maxWidth: "min(100%, 700px)" };
	}
	return { width: formatCssNumber(chosen.value) + "%", maxWidth: "min(100%, 700px)" };
}

function roundDragPixels(px) {
	if (!Number.isFinite(px)) return MIN_DRAG_PX;
	const rounded = Math.round(px / 10) * 10;
	if (rounded < MIN_DRAG_PX) return MIN_DRAG_PX;
	if (rounded > MAX_FIGURE_PX) return MAX_FIGURE_PX;
	return rounded;
}

function roundDragPercent(px, columnWidth) {
	if (!Number.isFinite(px) || !Number.isFinite(columnWidth) || columnWidth <= 0) return null;
	const rounded = Math.round((px / columnWidth) * 100 / 5) * 5;
	if (rounded < 5) return 5;
	if (rounded > 100) return 100;
	return rounded;
}

// The frame is centered, so the width changes by twice the pointer's travel and the right edge follows it.
function resizedWidth(startWidth, deltaX, limit) {
	const cap = Number.isFinite(limit) ? limit : MAX_FIGURE_PX;
	const next = startWidth + 2 * deltaX;
	const floor = MIN_DRAG_PX;
	if (cap < floor) return floor;
	if (next < floor) return floor;
	if (next > cap) return cap;
	return next;
}

function isCalloutLine(line) {
	return /^\s*>/.test(line);
}

function parseFigureHeader(line) {
	if (typeof line !== "string") return null;
	const match = FIGURE_HEADER.exec(line);
	if (!match) return null;
	const metadata = match[2] === undefined ? "" : match[2].trim();
	return {
		prefix: match[1],
		metadata: metadata === "" ? null : metadata,
		fold: match[3] || "",
		title: match[4] || "",
	};
}

function rewriteFigureHeader(line, newMeta) {
	const parsed = parseFigureHeader(line);
	if (!parsed) return line;
	const meta = newMeta == null ? "" : String(newMeta).trim();
	const token = meta ? "[!figure|" + meta + "]" : "[!figure]";
	return parsed.prefix + token + parsed.fold + parsed.title;
}

function baseName(link) {
	const clean = String(link || "").trim().split("#")[0].split("|")[0].trim();
	const parts = clean.split(/[\\/]/);
	return parts[parts.length - 1] || "";
}

function embedTargets(line) {
	const targets = [];
	const wiki = /!\[\[([^\]\n]+)\]\]/g;
	let match;
	while ((match = wiki.exec(line))) {
		targets.push(match[1].split("|")[0].split("#")[0].trim());
	}
	const markdown = /!\[[^\]]*\]\(\s*<?([^)\s>]+)>?\s*\)/g;
	while ((match = markdown.exec(line))) targets.push(match[1].trim());
	return targets;
}

function bodyContainsEmbed(bodyLines, embedLink) {
	const needle = String(embedLink || "").trim();
	if (!needle) return false;
	const needleBase = baseName(needle);
	for (let i = 0; i < bodyLines.length; i++) {
		const targets = embedTargets(bodyLines[i]);
		for (let t = 0; t < targets.length; t++) {
			if (targets[t] === needle) return true;
			const targetBase = baseName(targets[t]);
			if (needleBase && targetBase === needleBase) return true;
		}
	}
	return false;
}

function figureBlock(lines, headerIndex) {
	const body = [];
	let end = headerIndex + 1;
	while (end < lines.length && isCalloutLine(lines[end])) {
		body.push(lines[end]);
		end += 1;
	}
	return { index: headerIndex, end: end, body: body };
}

function findFigureCalloutByEmbed(lines, embedLink) {
	if (!embedLink || !String(embedLink).trim()) return null;
	for (let i = 0; i < lines.length; i++) {
		if (!parseFigureHeader(lines[i])) continue;
		const block = figureBlock(lines, i);
		if (bodyContainsEmbed(block.body, embedLink)) return block;
		i = block.end - 1;
	}
	return null;
}

function findFigureHeaderLine(lines, cursorLine) {
	if (!Number.isInteger(cursorLine) || cursorLine < 0 || cursorLine >= lines.length) return null;
	if (!isCalloutLine(lines[cursorLine])) return null;
	let index = cursorLine;
	while (index > 0 && isCalloutLine(lines[index - 1])) index -= 1;
	if (!parseFigureHeader(lines[index])) return null;
	return index;
}

function headerOwnsEmbed(lines, index, embedLink) {
	if (index < 0 || index >= lines.length) return false;
	if (!parseFigureHeader(lines[index])) return false;
	return bodyContainsEmbed(figureBlock(lines, index).body, embedLink);
}

function locateFigureHeader(lines, embedLink, sectionInfo) {
	if (sectionInfo && typeof sectionInfo.text === "string" && Number.isInteger(sectionInfo.lineStart)) {
		const sectionLines = sectionInfo.text.split(/\r?\n/);
		const local = findFigureCalloutByEmbed(sectionLines, embedLink);
		if (local) {
			const index = sectionInfo.lineStart + local.index;
			if (headerOwnsEmbed(lines, index, embedLink)) return index;
		}
	}
	const found = findFigureCalloutByEmbed(lines, embedLink);
	return found ? found.index : -1;
}

function applyFigureMetadata(content, embedLink, newMeta, sectionInfo) {
	const newline = content.includes("\r\n") ? "\r\n" : "\n";
	const lines = content.split(/\r?\n/);
	const index = locateFigureHeader(lines, embedLink, sectionInfo);
	if (index < 0) return { found: false, text: content };
	const next = rewriteFigureHeader(lines[index], newMeta);
	if (next === lines[index]) return { found: true, text: content };
	const copy = lines.slice();
	copy[index] = next;
	return { found: true, text: copy.join(newline) };
}

function cleanLinkpath(src) {
	let text = String(src || "").trim();
	if (!text) return "";
	try {
		text = decodeURI(text);
	} catch (err) {
		text = String(src || "").trim();
	}
	const hash = text.indexOf("#");
	if (hash >= 0) text = text.slice(0, hash);
	const bar = text.indexOf("|");
	if (bar >= 0) text = text.slice(0, bar);
	return text.trim();
}

function isResolvedUrl(src) {
	return /^(app:|data:|blob:|https?:|file:)/i.test(src);
}

function looksLikeImagePath(text) {
	return !!text && !/\s/.test(text) && IMAGE_EXT.test(text);
}

function readEmbedLink(el) {
	const candidates = [];
	if (el.getAttribute) {
		const own = el.getAttribute("src");
		if (own) candidates.push(own);
	}
	const img = el.matches && el.matches("img") ? el : (el.querySelector ? el.querySelector("img") : null);
	if (img && img.getAttribute) {
		const attr = img.getAttribute("src");
		if (attr) candidates.push(attr);
		const alt = img.getAttribute("alt");
		if (looksLikeImagePath(alt)) candidates.push(alt);
	}
	let resolved = "";
	for (let i = 0; i < candidates.length; i++) {
		const clean = cleanLinkpath(candidates[i]);
		if (!clean) continue;
		if (!isResolvedUrl(clean)) return clean;
		if (!resolved) resolved = clean;
	}
	return resolved;
}

function looksLikeImageEmbed(el) {
	if (el.classList && (el.classList.contains("image-embed") || el.classList.contains("media-embed"))) {
		const src = el.getAttribute("src") || "";
		if (el.classList.contains("image-embed")) return true;
		if (el.querySelector && el.querySelector("img")) return true;
		return looksLikeImagePath(cleanLinkpath(src));
	}
	if (el.querySelector && el.querySelector("img")) return true;
	return looksLikeImagePath(cleanLinkpath(el.getAttribute ? el.getAttribute("src") || "" : ""));
}

function frameHasMedia(frame) {
	return !!(frame && frame.querySelector && frame.querySelector("svg, img"));
}

function captionText(callout) {
	const inner = callout.querySelector(":scope > .callout-title > .callout-title-inner")
		|| callout.querySelector(":scope > .callout-title .callout-title-inner");
	if (!inner) return "";
	return String(inner.textContent || "").replace(/\u00a0/g, " ").trim();
}

/* The written title, or null when the source of this callout cannot be read. */
function writtenCaption(callout, ctx) {
	if (!ctx || typeof ctx.getSectionInfo !== "function") return null;
	let info = null;
	try {
		info = ctx.getSectionInfo(callout);
	} catch (err) {
		return null;
	}
	if (!info || typeof info.text !== "string") return null;
	const content = callout.querySelector(":scope > .callout-content") || callout.querySelector(".callout-content");
	if (!content) return null;
	const embed = findSingleImageEmbed(content);
	const link = embed ? readEmbedLink(embed) : "";
	if (!link) return null;
	const lines = info.text.split("\n");
	const block = findFigureCalloutByEmbed(lines, link);
	if (!block) return null;
	const parsed = parseFigureHeader(lines[block.index]);
	return parsed ? parsed.title : null;
}

function captionIsEmpty(callout, ctx) {
	const written = writtenCaption(callout, ctx);
	if (written != null) return written.trim() === "";
	const text = captionText(callout);
	return text === "" || text === "Figure";
}

function ownedByCallout(content, el) {
	if (!el.closest) return true;
	const host = el.closest(".callout");
	const owner = content.closest ? content.closest(".callout") : content.parentElement;
	return host === owner;
}

function findSingleImageEmbed(content) {
	const embeds = [];
	const internals = content.querySelectorAll(".internal-embed, .image-embed");
	for (let i = 0; i < internals.length; i++) {
		const el = internals[i];
		if (el.closest && el.closest(".mk-figure-frame")) continue;
		if (!ownedByCallout(content, el)) continue;
		const parentEmbed = el.parentElement && el.parentElement.closest
			? el.parentElement.closest(".internal-embed, .image-embed")
			: null;
		if (parentEmbed && content.contains(parentEmbed)) continue;
		if (looksLikeImageEmbed(el)) embeds.push(el);
	}
	if (embeds.length === 1) return embeds[0];
	if (embeds.length > 1) return null;
	const imgs = content.querySelectorAll("img");
	const loose = [];
	for (let i = 0; i < imgs.length; i++) {
		const img = imgs[i];
		if (img.closest && img.closest(".mk-figure-frame")) continue;
		if (img.closest && img.closest(".internal-embed, .image-embed")) continue;
		if (!ownedByCallout(content, img)) continue;
		loose.push(img);
	}
	if (loose.length === 1) return loose[0];
	return null;
}

function replaceEditorLine(editor, index, text) {
	const current = editor.getLine(index);
	if (current === text) return;
	if (typeof editor.setLine === "function") {
		editor.setLine(index, text);
		return;
	}
	editor.replaceRange(text, { line: index, ch: 0 }, { line: index, ch: current.length });
}

class FigureWidthModal extends obsidian.Modal {
	constructor(app, initial, commit) {
		super(app);
		this.initial = initial || "";
		this.commit = commit;
	}

	onOpen() {
		const contentEl = this.contentEl;
		contentEl.empty();
		contentEl.addClass("mk-figure-width-modal");
		contentEl.createEl("h2", { text: "Set figure width" });
		contentEl.createEl("p", {
			text: "Enter a pixel width, such as 420 or 420px, or a percentage of the column, such as 60%. Leave the field empty to use the default.",
		});
		const input = contentEl.createEl("input", { type: "text" });
		input.value = this.initial;
		input.placeholder = "420, 420px, or 60%";
		const submit = () => {
			const raw = input.value.trim();
			if (raw !== "" && !parseWidthSpec(raw)) {
				new obsidian.Notice("Enter a pixel width, such as 420 or 420px, or a percentage, such as 60%, or leave the field empty.");
				return;
			}
			Promise.resolve()
				.then(() => this.commit(raw))
				.then(() => this.close())
				.catch((err) => {
					console.error("[mk-figure]", err);
					new obsidian.Notice("The figure width could not be saved.");
				});
		};
		input.addEventListener("keydown", (event) => {
			if (event.key !== "Enter") return;
			event.preventDefault();
			event.stopPropagation();
			submit();
		});
		const actions = contentEl.createDiv({ cls: "mk-figure-width-actions" });
		const button = actions.createEl("button", { text: "Set width", type: "button" });
		button.addClass("mod-cta");
		button.addEventListener("click", submit);
		input.focus();
		input.select();
	}

	onClose() {
		this.contentEl.empty();
	}
}

class MkFigureSettingTab extends obsidian.PluginSettingTab {
	constructor(app, plugin) {
		super(app, plugin);
		this.plugin = plugin;
	}

	display() {
		const containerEl = this.containerEl;
		containerEl.empty();
		new obsidian.Setting(containerEl)
			.setName("Default width")
			.setDesc("Width of a figure callout that does not set one. Use a percentage of the column, such as 100%, or a pixel width, such as 420. A pixel width is not drawn wider than 700.")
			.addText((text) => {
				text.setPlaceholder(DEFAULT_WIDTH)
					.setValue(this.plugin.settings.defaultWidth)
					.onChange(async (value) => {
						const stored = value.trim();
						this.plugin.settings.defaultWidth = stored || DEFAULT_WIDTH;
						await this.plugin.saveSettings();
						this.plugin.scheduleScan();
					});
			});
	}
}

class MkFigurePlugin extends obsidian.Plugin {
	async onload() {
		this.svgCache = new Map();
		this.svgReads = new Map();
		this.svgEpoch = new Map();
		this.sectionContexts = new WeakMap();
		this.seq = 0;
		this.scanQueued = false;
		this.scanFrame = 0;
		await this.loadSettings();
		this.addSettingTab(new MkFigureSettingTab(this.app, this));
		this.registerMarkdownPostProcessor((el, ctx) => this.collectRendered(el, ctx));
		this.registerEvent(this.app.workspace.on("layout-change", () => this.scheduleScan()));
		this.registerEvent(this.app.workspace.on("active-leaf-change", () => this.scheduleScan()));
		this.registerEvent(this.app.vault.on("modify", (file) => this.onSvgModify(file)));
		this.registerEvent(this.app.metadataCache.on("resolved", () => this.scheduleScan()));
		this.addCommand({
			id: "set-figure-width",
			name: "Set figure width",
			callback: () => this.commandSetWidth(),
		});
		this.addCommand({
			id: "reset-figure-width",
			name: "Reset figure width",
			callback: () => this.commandResetWidth(),
		});
		this.app.workspace.onLayoutReady(() => {
			this.observeWorkspace();
			this.scheduleScan();
		});
	}

	onunload() {
		if (this.scanFrame) cancelAnimationFrame(this.scanFrame);
		this.scanQueued = false;
		const frames = document.querySelectorAll(".mk-figure-frame");
		for (let i = 0; i < frames.length; i++) frames[i].remove();
		const hidden = document.querySelectorAll("[data-mk-figure-hidden]");
		for (let i = 0; i < hidden.length; i++) hidden[i].removeAttribute("data-mk-figure-hidden");
		const marked = document.querySelectorAll(".callout[data-mk-figure-key], .callout[data-mk-figure-token]");
		for (let i = 0; i < marked.length; i++) {
			delete marked[i].dataset.mkFigureKey;
			delete marked[i].dataset.mkFigureToken;
			delete marked[i].dataset.mkFigureSource;
			delete marked[i].dataset.mkFigureCaption;
		}
	}

	async loadSettings() {
		const data = (await this.loadData()) || {};
		const stored = typeof data.defaultWidth === "string" ? data.defaultWidth.trim() : "";
		this.settings = { defaultWidth: stored || DEFAULT_WIDTH };
	}

	async saveSettings() {
		await this.saveData(this.settings);
	}

	observeWorkspace() {
		if (this.observer) return;
		const root = this.app.workspace.containerEl;
		if (!root) return;
		this.observer = new MutationObserver(() => this.scheduleScan());
		// childList only: rewriting a figure inserts nodes, and attribute updates must not scan again.
		this.observer.observe(root, { childList: true, subtree: true });
		this.register(() => this.observer.disconnect());
	}

	scheduleScan() {
		if (this.scanQueued) return;
		this.scanQueued = true;
		this.scanFrame = requestAnimationFrame(() => {
			this.scanQueued = false;
			this.scanFrame = 0;
			this.scanWorkspace();
		});
	}

	scanWorkspace() {
		const root = this.app.workspace.containerEl;
		if (!root) return;
		const nodes = root.querySelectorAll('.callout[data-callout="figure"]');
		for (let i = 0; i < nodes.length; i++) this.processCallout(nodes[i], "");
	}

	collectRendered(el, ctx) {
		if (!el || typeof el.querySelectorAll !== "function") return;
		const nodes = [];
		if (typeof el.matches === "function" && el.matches('.callout[data-callout="figure"]')) nodes.push(el);
		const found = el.querySelectorAll('.callout[data-callout="figure"]');
		for (let i = 0; i < found.length; i++) nodes.push(found[i]);
		const source = ctx && ctx.sourcePath ? ctx.sourcePath : "";
		for (let i = 0; i < nodes.length; i++) {
			if (ctx) this.sectionContexts.set(nodes[i], ctx);
			this.processCallout(nodes[i], source);
		}
	}

	onSvgModify(file) {
		if (!(file instanceof obsidian.TFile)) return;
		if (String(file.extension || "").toLowerCase() !== "svg") return;
		this.svgCache.delete(file.path);
		this.svgEpoch.set(file.path, (this.svgEpoch.get(file.path) || 0) + 1);
		this.scheduleScan();
	}

	async processCallout(callout, hintedSource) {
		try {
			await this.renderCallout(callout, hintedSource || "");
		} catch (err) {
			console.error("[mk-figure]", err);
		}
	}

	syncCaption(callout) {
		const ctx = this.sectionContexts.get(callout);
		if (captionIsEmpty(callout, ctx)) callout.dataset.mkFigureCaption = "empty";
		else delete callout.dataset.mkFigureCaption;
	}

	async renderCallout(callout, hintedSource) {
		this.syncCaption(callout);
		const content = callout.querySelector(":scope > .callout-content") || callout.querySelector(".callout-content");
		if (!content) return;
		const embed = findSingleImageEmbed(content);
		if (!embed) return;
		const link = readEmbedLink(embed);
		if (!link) return;
		const sourcePath = hintedSource || callout.dataset.mkFigureSource || this.sourcePathFor(callout) || "";
		if (sourcePath) callout.dataset.mkFigureSource = sourcePath;
		const meta = callout.getAttribute("data-callout-metadata") || "";
		const fallback = this.settings.defaultWidth;
		let file = null;
		if (this.app.metadataCache && typeof this.app.metadataCache.getFirstLinkpathDest === "function") {
			file = this.app.metadataCache.getFirstLinkpathDest(link, sourcePath);
		}
		const isSvg = !!(file && String(file.extension || "").toLowerCase() === "svg");
		const epoch = file ? (this.svgEpoch.get(file.path) || 0) : 0;
		const mtime = file && file.stat ? file.stat.mtime : "";
		const fileMark = file ? file.path + "@" + mtime + "#" + epoch : link;
		const key = [sourcePath, link, meta, fallback, fileMark].join("\u0000");
		const existing = content.querySelector(":scope > .mk-figure-frame, .mk-figure-frame");
		if (callout.dataset.mkFigureKey === key && frameHasMedia(existing)) return;
		if (frameHasMedia(existing) && existing.dataset.mkFigureLink === link && existing.dataset.mkFigureFileMark === fileMark) {
			this.applyFrameWidth(existing, meta);
			existing.dataset.mkFigureMeta = meta;
			existing.dataset.mkFigureSource = sourcePath;
			callout.dataset.mkFigureKey = key;
			return;
		}
		const token = String(++this.seq);
		callout.dataset.mkFigureToken = token;
		let svgMarkup = null;
		if (isSvg) {
			svgMarkup = await this.loadSvg(file);
			if (callout.dataset.mkFigureToken !== token) return;
			if (!svgMarkup) return;
		} else {
			const img = embed.matches && embed.matches("img") ? embed : embed.querySelector("img");
			if (!img) return;
		}
		if (callout.dataset.mkFigureToken !== token) return;
		const frame = existing || this.createFrame(embed);
		if (!frame) return;
		const placed = this.fillFrame(frame, {
			svgMarkup: svgMarkup,
			embed: embed,
			link: link,
			sourcePath: sourcePath,
			meta: meta,
			file: file,
			fileMark: fileMark,
		});
		if (!placed) return;
		callout.dataset.mkFigureKey = key;
	}

	sourcePathFor(callout) {
		const nest = callout.closest ? callout.closest(".markdown-embed") : null;
		if (nest && nest.getAttribute("src") && this.app.metadataCache) {
			const src = cleanLinkpath(nest.getAttribute("src"));
			const dest = this.app.metadataCache.getFirstLinkpathDest(src, "");
			if (dest && dest.path) return dest.path;
		}
		let path = "";
		this.app.workspace.iterateAllLeaves((leaf) => {
			if (path) return;
			const view = leaf && leaf.view;
			if (!view || !view.containerEl || !view.file) return;
			if (view.containerEl.contains(callout)) path = view.file.path;
		});
		return path;
	}

	async loadSvg(file) {
		const mtime = file.stat ? file.stat.mtime : 0;
		const hit = this.svgCache.get(file.path);
		if (hit && hit.mtime === mtime) return hit.markup;
		let pending = this.svgReads.get(file.path);
		if (!pending) {
			const epochAtStart = this.svgEpoch.get(file.path) || 0;
			pending = this.app.vault.read(file).then((raw) => {
				const markup = sanitizeSvgMarkup(raw);
				// A modify during the read has already dropped the cache; do not put the stale text back.
				if ((this.svgEpoch.get(file.path) || 0) !== epochAtStart) return markup;
				const fresh = file.stat ? file.stat.mtime : mtime;
				if (fresh !== mtime) return markup;
				this.svgCache.set(file.path, { mtime: fresh, markup: markup });
				return markup;
			}).finally(() => {
				this.svgReads.delete(file.path);
			});
			this.svgReads.set(file.path, pending);
		}
		return pending;
	}

	createFrame(embed) {
		if (!embed.parentNode) return null;
		const frame = embed.ownerDocument.createElement("div");
		frame.className = "mk-figure-frame";
		embed.parentNode.insertBefore(frame, embed);
		return frame;
	}

	applyFrameWidth(frame, meta) {
		const resolved = resolveFigureWidth(meta, this.settings.defaultWidth);
		frame.style.width = resolved.width;
		frame.style.maxWidth = resolved.maxWidth;
		frame.style.marginInline = "auto";
	}

	fillFrame(frame, info) {
		const doc = frame.ownerDocument;
		let node = null;
		if (info.svgMarkup) {
			const parsed = parseSvgDocument(info.svgMarkup);
			const root = parsed && parsed.documentElement;
			if (root && localNameOf(root) === "svg") node = doc.importNode(root, true);
		} else {
			const img = info.embed.matches && info.embed.matches("img")
				? info.embed
				: info.embed.querySelector("img");
			if (img) {
				node = img.cloneNode(true);
				node.removeAttribute("width");
				node.removeAttribute("height");
				node.draggable = false;
			}
		}
		if (!node) return false;
		frame.replaceChildren();
		frame.dataset.mkFigureLink = info.link;
		frame.dataset.mkFigureSource = info.sourcePath || "";
		frame.dataset.mkFigureMeta = info.meta || "";
		frame.dataset.mkFigureFileMark = info.fileMark;
		if (info.file) frame.dataset.mkFigureFile = info.file.path;
		else delete frame.dataset.mkFigureFile;
		this.applyFrameWidth(frame, info.meta);
		frame.appendChild(node);
		// Hidden, not removed: Live Preview owns the embed node and will rebuild it.
		info.embed.setAttribute("data-mk-figure-hidden", "1");
		this.bindMenu(frame);
		this.bindHandle(frame);
		return true;
	}

	bindMenu(frame) {
		if (frame.dataset.mkFigureMenu === "1") return;
		frame.dataset.mkFigureMenu = "1";
		frame.addEventListener("contextmenu", (event) => {
			event.preventDefault();
			event.stopPropagation();
			this.openMenu(event, frame);
		}, true);
	}

	bindHandle(frame) {
		const doc = frame.ownerDocument;
		const handle = doc.createElement("div");
		handle.className = "mk-figure-handle";
		handle.setAttribute("aria-hidden", "true");
		frame.appendChild(handle);
		// Live Preview turns a callout back into source on pointerdown inside the widget.
		const suppress = (event) => {
			event.preventDefault();
			event.stopPropagation();
		};
		handle.addEventListener("mousedown", suppress, true);
		handle.addEventListener("pointerdown", (event) => this.onHandlePointerDown(event, frame, handle), true);
		handle.addEventListener("dblclick", (event) => {
			suppress(event);
			this.writeBack(frame, "");
		});
		handle.addEventListener("dragstart", suppress);
	}

	onHandlePointerDown(event, frame, handle) {
		event.preventDefault();
		event.stopPropagation();
		if (event.button !== 0) return;
		const doc = handle.ownerDocument;
		const startX = event.clientX;
		const startY = event.clientY;
		const startWidth = frame.getBoundingClientRect().width;
		const parentWidth = frame.parentElement ? frame.parentElement.clientWidth : MAX_FIGURE_PX;
		const limit = Math.min(MAX_FIGURE_PX, parentWidth || MAX_FIGURE_PX);
		let delta = 0;
		frame.classList.add("is-resizing");
		const detach = () => {
			doc.removeEventListener("pointermove", move, true);
			doc.removeEventListener("pointerup", up, true);
			doc.removeEventListener("pointercancel", up, true);
			frame.classList.remove("is-resizing");
		};
		const move = (ev) => {
			ev.preventDefault();
			ev.stopPropagation();
			delta = ev.clientX - startX;
			frame.style.width = resizedWidth(startWidth, delta, limit) + "px";
		};
		const up = (ev) => {
			const dy = ev.clientY - startY;
			detach();
			if (ev.type === "pointercancel") return;
			ev.preventDefault();
			const moved = Math.abs(delta) >= DRAG_CLICK_PX || Math.abs(dy) >= DRAG_CLICK_PX;
			if (!moved) {
				const now = Date.now();
				const previous = Number(handle.dataset.mkFigureClick || "0");
				if (previous && now - previous < 400) {
					handle.dataset.mkFigureClick = "0";
					this.writeBack(frame, "");
				} else {
					handle.dataset.mkFigureClick = String(now);
				}
				return;
			}
			handle.dataset.mkFigureClick = "0";
			const rendered = frame.getBoundingClientRect().width;
			if (ev.altKey) {
				const column = frame.parentElement ? frame.parentElement.clientWidth : parentWidth;
				const pct = roundDragPercent(rendered, column);
				if (pct == null) return;
				this.writeBack(frame, String(pct) + "%");
				return;
			}
			this.writeBack(frame, String(roundDragPixels(rendered)));
		};
		doc.addEventListener("pointermove", move, true);
		doc.addEventListener("pointerup", up, true);
		doc.addEventListener("pointercancel", up, true);
		if (typeof handle.setPointerCapture === "function") {
			try {
				handle.setPointerCapture(event.pointerId);
			} catch (err) {
				// The handle can be rebuilt before capture is taken.
			}
		}
	}

	openMenu(event, frame) {
		const menu = new obsidian.Menu();
		menu.addItem((item) => {
			item.setTitle("Set width…").onClick(() => this.openWidthModal(frame));
		});
		menu.addItem((item) => {
			item.setTitle("Reset width").onClick(() => this.writeBack(frame, ""));
		});
		menu.showAtMouseEvent(event);
	}

	openWidthModal(frame) {
		const modal = new FigureWidthModal(this.app, frame.dataset.mkFigureMeta || "", (raw) => {
			return this.writeBack(frame, raw);
		});
		modal.open();
	}

	commandSetWidth() {
		const located = this.figureAtCursor();
		if (!located) {
			new obsidian.Notice("The cursor is not inside a figure callout.");
			return;
		}
		const current = located.header.metadata || "";
		const modal = new FigureWidthModal(this.app, current, (raw) => {
			const again = this.figureAtCursor();
			const index = again ? again.index : located.index;
			const line = located.editor.getLine(index);
			if (!parseFigureHeader(line)) {
				new obsidian.Notice("The cursor is not inside a figure callout.");
				return;
			}
			replaceEditorLine(located.editor, index, rewriteFigureHeader(line, raw));
		});
		modal.open();
	}

	commandResetWidth() {
		const located = this.figureAtCursor();
		if (!located) {
			new obsidian.Notice("The cursor is not inside a figure callout.");
			return;
		}
		const line = located.editor.getLine(located.index);
		replaceEditorLine(located.editor, located.index, rewriteFigureHeader(line, ""));
	}

	figureAtCursor() {
		const view = this.app.workspace.getActiveViewOfType(obsidian.MarkdownView);
		if (!view || !view.editor) return null;
		if (typeof view.getMode === "function" && view.getMode() === "preview") return null;
		const editor = view.editor;
		if (typeof editor.getCursor !== "function" || typeof editor.getLine !== "function") return null;
		const cursor = editor.getCursor();
		const count = editor.lineCount();
		const lines = [];
		for (let i = 0; i < count; i++) lines.push(editor.getLine(i));
		const index = findFigureHeaderLine(lines, cursor.line);
		if (index == null) return null;
		return { editor: editor, index: index, header: parseFigureHeader(lines[index]) };
	}

	async writeBack(frame, newMeta) {
		const sourcePath = frame.dataset.mkFigureSource || "";
		const link = frame.dataset.mkFigureLink || "";
		const file = this.app.vault.getAbstractFileByPath(sourcePath);
		if (!(file instanceof obsidian.TFile) || !link) {
			new obsidian.Notice("The figure callout could not be found in the note.");
			return;
		}
		const callout = frame.closest ? frame.closest(".callout") : null;
		const ctx = callout ? this.sectionContexts.get(callout) : null;
		let sectionInfo = null;
		if (ctx && typeof ctx.getSectionInfo === "function" && callout) {
			try {
				sectionInfo = ctx.getSectionInfo(callout);
			} catch (err) {
				sectionInfo = null;
			}
		}
		let found = false;
		await this.app.vault.process(file, (data) => {
			const result = applyFigureMetadata(data, link, newMeta, sectionInfo);
			found = result.found;
			return result.text;
		});
		if (!found) {
			new obsidian.Notice("The figure callout could not be found in the note.");
			return;
		}
		frame.dataset.mkFigureMeta = newMeta ? String(newMeta).trim() : "";
		if (callout) {
			const trimmed = newMeta ? String(newMeta).trim() : "";
			if (trimmed) callout.setAttribute("data-callout-metadata", trimmed);
			else callout.removeAttribute("data-callout-metadata");
			delete callout.dataset.mkFigureKey;
		}
		this.applyFrameWidth(frame, newMeta ? String(newMeta).trim() : "");
	}
}

module.exports = MkFigurePlugin;
module.exports.parseWidthSpec = parseWidthSpec;
module.exports.resolveFigureWidth = resolveFigureWidth;
module.exports.roundDragPixels = roundDragPixels;
module.exports.roundDragPercent = roundDragPercent;
module.exports.resizedWidth = resizedWidth;
module.exports.parseFigureHeader = parseFigureHeader;
module.exports.rewriteFigureHeader = rewriteFigureHeader;
module.exports.findFigureCalloutByEmbed = findFigureCalloutByEmbed;
module.exports.findFigureHeaderLine = findFigureHeaderLine;
module.exports.applyFigureMetadata = applyFigureMetadata;
module.exports.sanitizeSvgMarkup = sanitizeSvgMarkup;
module.exports.sanitizeSvgDocument = sanitizeSvgDocument;
