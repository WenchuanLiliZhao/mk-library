import {MarkdownView, Plugin, TFile} from "obsidian";
import {firstAlias, writeFirstAlias} from "./alias";

const TITLE_CLASS = "first-alias-title";

export default class FirstAliasTitlePlugin extends Plugin {
	private frame = 0;
	private placing = false;
	private readonly observed = new WeakSet<HTMLElement>();

	onload(): void {
		this.registerEvent(this.app.workspace.on("layout-change", () => this.refresh()));
		this.registerEvent(this.app.workspace.on("active-leaf-change", () => this.refresh()));
		this.registerEvent(this.app.metadataCache.on("changed", () => this.refresh()));
		this.app.workspace.onLayoutReady(() => this.refresh());
	}

	onunload(): void {
		cancelAnimationFrame(this.frame);
		this.app.workspace.iterateAllLeaves((leaf) => {
			leaf.view.containerEl.querySelectorAll(`.${TITLE_CLASS}`).forEach((el) => el.remove());
		});
	}

	private refresh(): void {
		if (this.placing) return;
		this.placeAll();
		cancelAnimationFrame(this.frame);
		this.frame = requestAnimationFrame(() => {
			if (this.placing) return;
			this.placeAll();
			this.frame = requestAnimationFrame(() => {
				if (!this.placing) this.placeAll();
			});
		});
	}

	private placeAll(): void {
		this.placing = true;
		try {
			this.app.workspace.iterateAllLeaves((leaf) => {
				const view = leaf.view;
				if (view instanceof MarkdownView) this.place(view);
			});
		} finally {
			this.placing = false;
		}
	}

	private place(view: MarkdownView): void {
		this.watch(view);
		const anchor = inlineTitleEl(view);
		const file = view.file;
		const title = file ? firstAlias(this.app.metadataCache.getFileCache(file)?.frontmatter?.aliases) : null;
		const existing = view.containerEl.querySelector(`.${TITLE_CLASS}`);
		const el = existing instanceof HTMLElement ? existing : null;
		if (!title || !anchor?.parentElement || isSideView(view)) {
			if (el && !isEditing(el)) el.remove();
			return;
		}

		const titleEl = el ?? this.createTitle(anchor.ownerDocument, view);
		const parent = anchor.parentElement;
		if (titleEl.parentElement !== parent || titleEl.nextSibling !== anchor) {
			parent.insertBefore(titleEl, anchor);
		}

		const editable = inLivePreview(titleEl) ? "true" : "false";
		if (titleEl.contentEditable !== editable) titleEl.contentEditable = editable;
		if (!isEditing(titleEl) && titleEl.textContent !== title) titleEl.textContent = title;
	}

	private createTitle(doc: Document, view: MarkdownView): HTMLElement {
		const el = doc.createElement("div");
		el.className = TITLE_CLASS;
		el.addEventListener("keydown", (event) => this.onTitleKeydown(event, view));
		el.addEventListener("blur", () => {
			void this.commitTitle(view, el);
		});
		el.addEventListener("focus", () => {
			const current = view.file;
			if (current) el.dataset.aliasPath = current.path;
		});
		return el;
	}

	private onTitleKeydown(event: KeyboardEvent, view: MarkdownView): void {
		const el = event.currentTarget;
		if (!(el instanceof HTMLElement) || !el.isContentEditable) return;
		if (event.isComposing || event.keyCode === 229) return;
		if (event.key === "Escape") {
			event.preventDefault();
			event.stopPropagation();
			const current = this.aliasOf(this.fileFrom(el, view));
			if (current) el.textContent = current;
			el.blur();
			return;
		}
		if (event.key === "Enter") {
			event.preventDefault();
			event.stopPropagation();
			el.blur();
		}
	}

	private async commitTitle(view: MarkdownView, el: HTMLElement): Promise<void> {
		if (el.dataset.aliasCommitting === "1") return;
		const file = this.fileFrom(el, view);
		const current = this.aliasOf(file);
		if (!file || !current) return;
		const next = (el.textContent ?? "").replace(/[\r\n]+/g, " ").trim();
		if (next.length === 0 || next === current) {
			if (!isEditing(el)) el.textContent = current;
			return;
		}
		el.dataset.aliasCommitting = "1";
		let wrote = false;
		try {
			await this.app.fileManager.processFrontMatter(file, (frontmatter) => {
				wrote = writeFirstAlias(frontmatter, next);
			});
		} catch {
			wrote = false;
		} finally {
			delete el.dataset.aliasCommitting;
		}
		if (!isEditing(el)) el.textContent = wrote ? next : current;
	}

	private fileFrom(el: HTMLElement, view: MarkdownView): TFile | null {
		const path = el.dataset.aliasPath ?? view.file?.path;
		if (!path) return null;
		const file = this.app.vault.getAbstractFileByPath(path);
		return file instanceof TFile ? file : null;
	}

	private aliasOf(file: TFile | null): string | null {
		if (!file) return null;
		return firstAlias(this.app.metadataCache.getFileCache(file)?.frontmatter?.aliases);
	}

	private watch(view: MarkdownView): void {
		const source = view.containerEl.querySelector(".markdown-source-view");
		if (!(source instanceof HTMLElement) || this.observed.has(source)) return;
		this.observed.add(source);
		const observer = new MutationObserver(() => this.refresh());
		observer.observe(source, {attributes: true, attributeFilter: ["class"]});
		this.register(() => observer.disconnect());
	}
}

function inlineTitleEl(view: MarkdownView): HTMLElement | null {
	const el = (view as unknown as {inlineTitleEl?: unknown}).inlineTitleEl;
	return el instanceof HTMLElement ? el : null;
}

function inLivePreview(el: HTMLElement): boolean {
	return el.closest(".markdown-source-view.is-live-preview") !== null;
}

function isEditing(el: HTMLElement): boolean {
	return el.ownerDocument.activeElement === el;
}

function isSideView(view: MarkdownView): boolean {
	return view.containerEl.closest(".hover-popover, .markdown-embed, .inline-embed, .canvas-node") !== null;
}
