import {
	BasesView,
	Keymap,
	Menu,
	parsePropertyId,
	setIcon,
	type App,
	type BasesEntry,
	type BasesEntryGroup,
	type BasesPropertyId,
	type Value,
	type QueryController,
	type QueryController as QueryControllerType,
	type TFile,
} from "obsidian";
import {
	COLUMN_SIZE_KEY,
	FALLBACK_MIN_WIDTH,
	HANDLE_COLUMN_WIDTH,
	layoutColumns,
	readColumnSizes,
	resizeCustomWidth,
	withColumnSize,
} from "./column-size";
import {readRawProperty, writeRawProperty} from "./frontmatter";
import {GROUP_ORDER_KEY, applyGroupOrder, commitGroupOrder, groupStored, readGroupOrder} from "./groups";
import {
	ORDER_KEY,
	applyOrder,
	commitVisibleOrder,
	insertionBeforeSpan,
	keepExisting,
	listsEqual,
	moveBefore,
	moveBy,
	readOrder,
	type AxisSpan,
} from "./order";

export const VIEW_TYPE = "bases-manual-order";

const DRAG_SLOP = 4;
const GROUP_FOLDS_PREFIX = "bases-group-fold-";

interface RowDrag {
	path: string;
	body: HTMLElement;
	pointerId: number;
	startY: number;
	moved: boolean;
	before: string | null | undefined;
}

interface ColumnDrag {
	property: string;
	pointerId: number;
	startX: number;
	moved: boolean;
	before: string | null | undefined;
}

interface ResizeDrag {
	property: string;
	pointerId: number;
	startX: number;
	startWidth: number;
	width: number;
	moved: boolean;
	ltr: boolean;
}

interface GroupDrag {
	stored: string;
	pointerId: number;
	startY: number;
	moved: boolean;
	before: string | null | undefined;
}

interface Limits {
	min: number;
	header: number;
	row: number;
	gap: number;
}

/**
 * The laid-out table. `cells[i]` holds the header cell and every body cell
 * of column `i`; `spans` holds every element whose width is the full track.
 */
interface Track {
	properties: BasesPropertyId[];
	custom: Record<string, number>;
	measured: Record<string, number>;
	cells: HTMLElement[][];
	spans: HTMLElement[];
	widths: number[];
	total: number;
}

interface PropertyEditor {
	type?: string;
	focus?: (position?: string) => void;
}

interface PropertyWidget {
	type: string;
	render: (el: HTMLElement, value: unknown, context: Record<string, unknown>) => PropertyEditor | void;
}

interface MetadataTypeManager {
	getTypeInfo: (name: string, value: unknown) => {inferred?: PropertyWidget};
	getPropertyInfo: (name: string) => {widget?: string} | undefined;
	getWidget: (widget: string | undefined) => {icon?: string} | undefined;
}

/**
 * The built-in table is not an HTML table. Columns are absolutely positioned
 * at pixel widths, and the wide box lives inside `.bases-view`, which is the
 * scrollport. This view repeats that arrangement, the class names, and the
 * cell renderers, and adds a handle column for manual row order.
 */
export class ManualOrderView extends BasesView {
	/** The controller the view was built with. The type does not expose it. */
	private readonly queryController: QueryControllerType;
	readonly type = VIEW_TYPE;
	private readonly root: HTMLElement;
	private track: Track | null = null;
	private orderOverride: readonly string[] | null = null;
	private pendingFocus: string | null = null;
	private pendingColumn: string | null = null;
	private rowDrag: RowDrag | null = null;
	private columnDrag: ColumnDrag | null = null;
	private resizeDrag: ResizeDrag | null = null;
	private groupDrag: GroupDrag | null = null;
	private stale = false;
	private awaitingWidth = false;

	constructor(controller: QueryControllerType, parent: HTMLElement) {
		super(controller);
		this.queryController = controller;
		this.root = parent.createDiv({cls: "bases-manual-order"});
		this.root.addEventListener("focusout", () => window.setTimeout(() => this.flush(), 0));
	}

	onunload(): void {
		this.endDrag();
		this.track = null;
		this.root.remove();
	}

	onDataUpdated(): void {
		if (this.isBusy()) {
			this.stale = true;
			return;
		}
		this.render();
	}

	onResize(): void {
		if (this.track && !this.resizeDrag) this.relayout();
	}

	/**
	 * A redraw replaces every cell, so it waits while a cell editor has focus
	 * or a drag is under way. Without this, an edit that rewrites the file
	 * would throw away the editor that is being typed into.
	 */
	private isBusy(): boolean {
		if (this.rowDrag || this.columnDrag || this.resizeDrag || this.groupDrag) return true;
		const active = this.root.ownerDocument.activeElement;
		if (!active || !this.root.contains(active)) return false;
		if (active.matches("input[type=checkbox]")) return false;
		return active.closest(".bases-tbody .bases-table-cell") !== null;
	}

	private flush(): void {
		if (this.stale && !this.isBusy()) this.render();
	}

	private currentOrder(): readonly string[] {
		return this.orderOverride ?? readOrder(this.config.get(ORDER_KEY));
	}

	private columns(): BasesPropertyId[] {
		const order = this.config.getOrder();
		return order.length > 0 ? order : ["file.name"];
	}

	private scrollport(): HTMLElement {
		return this.root.parentElement ?? this.root;
	}

	private limits(): Limits {
		const style = getComputedStyle(this.scrollport());
		const min = readCssNumber(style, "--bases-table-column-min-width", FALLBACK_MIN_WIDTH);
		const header = readCssNumber(style, "--bases-table-row-height", 30);
		const gap = readCssNumber(style, "--bases-table-group-gap", 10);
		return {min, header, row: header * rowMultiplier(this.config.get("rowHeight")), gap};
	}

	private render(): void {
		this.stale = false;
		const properties = this.columns();
		const limits = this.limits();
		const track: Track = {
			properties,
			custom: readColumnSizes(this.config.get(COLUMN_SIZE_KEY)),
			measured: {},
			cells: properties.map(() => []),
			spans: [],
			widths: [],
			total: 0,
		};
		this.track = track;
		const longest = this.longestEntries(track);
		const probes = new Map<string, HTMLElement>();
		const labels: HTMLElement[] = [];

		this.root.empty();
		this.renderHeader(track, labels);
		this.renderBody(track, limits, longest, probes);
		this.measure(track, labels, probes);
		this.relayout();
		this.focusPending();

		if (this.scrollport().clientWidth === 0 && !this.awaitingWidth) {
			this.awaitingWidth = true;
			requestAnimationFrame(() => {
				this.awaitingWidth = false;
				if (this.track === track) this.relayout();
			});
		}
	}

	/** As in the built-in table: the entry whose value has the longest text sets the column's content width. */
	private longestEntries(track: Track): Map<string, BasesEntry> {
		const result = new Map<string, BasesEntry>();
		for (const property of track.properties) {
			if ((track.custom[property] ?? 0) > 0) continue;
			let best: BasesEntry | null = null;
			let length = 0;
			for (const group of this.data.groupedData) {
				for (const entry of group.entries) {
					let text = "";
					try {
						text = entry.getValue(property)?.toString() ?? "";
					} catch {
						text = "";
					}
					if (text.length > length) {
						length = text.length;
						best = entry;
					}
				}
			}
			if (best) result.set(property, best);
		}
		return result;
	}

	private measure(track: Track, labels: readonly HTMLElement[], probes: ReadonlyMap<string, HTMLElement>): void {
		for (const cell of probes.values()) cell.addClass("is-measuring");
		track.properties.forEach((property, index) => {
			if ((track.custom[property] ?? 0) > 0) return;
			const header = labels[index]?.scrollWidth ?? 0;
			const inner = probes.get(property)?.firstElementChild;
			const content = inner instanceof HTMLElement ? inner.scrollWidth : 0;
			track.measured[property] = Math.max(header, content) + 1;
		});
		for (const cell of probes.values()) cell.removeClass("is-measuring");
	}

	private relayout(override?: {property: string; width: number}): void {
		const track = this.track;
		if (!track) return;
		const {min} = this.limits();
		const custom = override ? {...track.custom, [override.property]: override.width} : track.custom;
		// Unlike the built-in table, a column without a stored width is not
		// capped at --bases-table-column-max-width: a cap clips the value, and
		// a clipped cell cannot be scrolled.
		const {widths, total} = layoutColumns(
			track.properties,
			custom,
			track.measured,
			min,
			Number.POSITIVE_INFINITY,
			this.scrollport().clientWidth,
			HANDLE_COLUMN_WIDTH,
		);
		track.widths = widths;
		track.total = total;
		const px = `${total}px`;
		this.root.style.width = px;
		for (const el of track.spans) el.style.width = px;
		let inset = HANDLE_COLUMN_WIDTH;
		track.cells.forEach((cells, index) => {
			const width = widths[index] ?? 0;
			for (const cell of cells) {
				cell.style.insetInlineStart = `${inset}px`;
				cell.style.width = `${width}px`;
			}
			inset += width;
		});
	}

	private renderHeader(track: Track, labels: HTMLElement[]): void {
		const head = this.root.createDiv({cls: "bases-thead"});
		const row = head.createDiv({cls: "bases-tr", attr: {"data-ignore-swipe": "true"}});
		track.spans.push(head, row);
		this.placeHandle(row, null);
		track.properties.forEach((property, index) => {
			const cell = this.placeHeader(row, property, track, labels);
			track.cells[index]?.push(cell);
		});
	}

	private placeHeader(row: HTMLElement, property: BasesPropertyId, track: Track, labels: HTMLElement[]): HTMLElement {
		const {type, name} = parsePropertyId(property);
		const display = this.config.getDisplayName(property);
		const cell = row.createDiv({cls: "bases-td"});
		cell.dataset.property = property;
		cell.tabIndex = 0;
		cell.toggleClass("mod-implicit", type === "file");
		cell.toggleClass("mod-formula", type === "formula");
		cell.setAttr("aria-label", display);
		const label = cell.createDiv({cls: "bases-table-header"}).createDiv({cls: "bases-table-header-label"});
		const icon = headerIcon(this.app, type, name);
		if (icon) setIcon(label.createDiv({cls: "bases-table-header-icon"}), icon);
		label.createDiv({cls: "bases-table-header-name", text: display});
		labels.push(label);
		const resizer = cell.createDiv({
			cls: "bases-table-header-resizer",
			attr: {role: "separator", "aria-orientation": "vertical", "aria-label": `Resize ${display}`},
		});
		this.bindResizer(resizer, property);
		this.bindColumn(cell);
		cell.addEventListener("contextmenu", (event) => {
			if (event.defaultPrevented) return;
			if (event.target instanceof Element && event.target.closest(".bases-table-header-resizer")) return;
			event.preventDefault();
			this.showColumnMenu(event, property, (track.custom[property] ?? 0) > 0);
		});
		return cell;
	}

	private showColumnMenu(event: MouseEvent, property: BasesPropertyId, hasCustomWidth: boolean): void {
		const menu = new Menu();
		menu.addItem((item) =>
			item
				.setTitle("Hide column")
				.setIcon("lucide-eye-off")
				.onClick(() => this.commitColumns(this.columns().filter((p) => p !== property), null)),
		);
		if (hasCustomWidth) {
			menu.addItem((item) =>
				item
					.setTitle("Reset column width")
					.setIcon("lucide-rotate-ccw")
					.onClick(() => this.commitWidth(property, null)),
			);
		}
		menu.showAtMouseEvent(event);
	}

	private renderBody(track: Track, limits: Limits, longest: ReadonlyMap<string, BasesEntry>, probes: Map<string, HTMLElement>): void {
		const container = this.root.createDiv({cls: "bases-table-container"});
		container.toggleClass("mod-multiline", limits.row > limits.header);
		track.spans.push(container);
		const groups = this.data.groupedData.filter((group) => group.entries.length > 0);
		if (groups.length === 0) {
			container.createDiv({cls: "bases-manual-order-empty", text: "No files match this view."});
			return;
		}
		const order = this.currentOrder();
		const arranged = this.arrangeGroups(groups);
		const folded = this.foldedGroups();
		let top = 0;
		arranged.forEach((group, index) => {
			const block = container.createDiv({cls: "bases-table"});
			block.style.top = `${top}px`;
			track.spans.push(block);
			let height = 0;
			const key = group.key;
			const stored = group.hasKey() && key ? groupStored(rawOf(key)) : null;
			if (group.hasKey() && key && stored !== null) {
				const collapsed = folded.has(groupFoldId(key));
				this.placeGroupHeading(block, key, stored, collapsed);
				block.toggleClass("is-collapsed", collapsed);
				height += limits.header;
			}
			const entries = orderedEntries(group, order);
			const body = block.createDiv({cls: "bases-tbody"});
			body.style.height = block.hasClass("is-collapsed") ? "0px" : `${entries.length * limits.row}px`;
			body.style.setProperty("--bases-table-row-height", `${limits.row}px`);
			entries.forEach((entry, rowIndex) => {
				const row = body.createDiv({cls: "bases-tr"});
				row.dataset.path = entry.file.path;
				row.style.top = `${rowIndex * limits.row}px`;
				track.spans.push(row);
				this.placeHandle(row, entry);
				track.properties.forEach((property, column) => {
					const cell = row.createDiv({cls: "bases-td"});
					cell.dataset.property = property;
					this.renderValue(cell.createDiv({cls: "bases-table-cell"}), entry, property);
					track.cells[column]?.push(cell);
					if (longest.get(property) === entry) probes.set(property, cell);
				});
			});
			if (!block.hasClass("is-collapsed")) height += entries.length * limits.row;
			top += height + (index < arranged.length - 1 ? limits.gap : 0);
		});
		container.style.height = `${top}px`;
	}

	/**
	 * The heading of one group, packed at the left: the grip, the chevron,
	 * then the property name and the value. While the group is
	 * open the chevron points down, and while it is closed the chevron points
	 * right; the turn is a transition on the element that stays in place.
	 * A click on the heading folds the group. The grip drags the group, and
	 * does not fold it. A boolean value is the word true or the word false.
	 */
	private placeGroupHeading(block: HTMLElement, key: Value, stored: string, collapsed: boolean): void {
		const heading = block.createDiv({cls: "bases-group-heading mod-collapsible"});
		heading.dataset.group = stored;
		heading.dataset.fold = groupFoldId(key);
		heading.toggleClass("is-collapsed", collapsed);
		const grip = heading.createEl("button", {
			cls: "bases-manual-order-grip bases-manual-order-group-grip",
			attr: {type: "button", "aria-label": `Reorder group ${key.toString()}`},
		});
		setIcon(grip, "grip-vertical");
		this.bindGroup(grip, heading);
		const chevron = heading.createDiv({cls: "bases-manual-order-chevron"});
		setIcon(chevron, "lucide-chevron-right");
		const rest = heading.createDiv({cls: "bases-group-heading-rest"});
		const property = this.groupByProperty();
		if (property) rest.createDiv({cls: "bases-group-property", text: this.config.getDisplayName(property)});
		renderGroupValue(rest.createDiv({cls: "bases-group-value"}), key, this.app);
		heading.addEventListener("click", (event) => {
			if (event.button !== 0 || event.defaultPrevented) return;
			if (event.target instanceof Element && event.target.closest(".bases-manual-order-grip")) return;
			event.preventDefault();
			this.toggleGroup(groupFoldId(key));
		});
		heading.addEventListener("keydown", (event) => {
			if (event.target !== heading || (event.key !== "ArrowUp" && event.key !== "ArrowDown")) return;
			event.preventDefault();
			this.commitGroups(moveBy(groupOrderOf(this.root), stored, event.key === "ArrowUp" ? -1 : 1));
		});
	}

	private arrangeGroups(groups: BasesEntryGroup[]): BasesEntryGroup[] {
		const valued: {group: BasesEntryGroup; stored: string; text: string}[] = [];
		const plain: BasesEntryGroup[] = [];
		for (const group of groups) {
			const key = group.key;
			const stored = group.hasKey() && key ? groupStored(rawOf(key)) : null;
			if (stored === null || !key) plain.push(group);
			else valued.push({group, stored, text: key.toString()});
		}
		const ordered = applyGroupOrder(valued, readGroupOrder(this.config.get(GROUP_ORDER_KEY)));
		return ordered.map((item) => valued.find((entry) => entry.stored === item.stored)?.group).concat(plain).filter((group): group is BasesEntryGroup => group !== undefined);
	}

	private groupByProperty(): BasesPropertyId | null {
		const config = this.config as unknown as {groupBy?: {property?: BasesPropertyId}};
		return config.groupBy?.property ?? null;
	}

	private toggleGroup(id: string): void {
		const folds = this.foldedGroups();
		const collapsed = !folds.has(id);
		if (collapsed) folds.add(id);
		else folds.delete(id);
		this.saveFolds(folds);
		if (!this.applyFold(id, collapsed)) this.render();
	}

	/**
	 * Fold or unfold one group without rebuilding the view, so the chevron
	 * that is already on screen can turn. Returns false when that heading is
	 * not in the view, and the caller redraws instead.
	 */
	private applyFold(id: string, collapsed: boolean): boolean {
		const heading = Array.from(this.root.querySelectorAll<HTMLElement>(".bases-group-heading[data-fold]")).find((el) => el.dataset.fold === id);
		const block = heading?.parentElement;
		if (!heading || !(block instanceof HTMLElement)) return false;
		const body = block.querySelector<HTMLElement>(":scope > .bases-tbody");
		if (!body) return false;
		heading.toggleClass("is-collapsed", collapsed);
		block.toggleClass("is-collapsed", collapsed);
		const limits = this.limits();
		const rows = body.querySelectorAll(".bases-tr[data-path]").length;
		body.style.height = collapsed ? "0px" : `${rows * limits.row}px`;
		this.placeBlocks();
		return true;
	}

	/** The same tops and container height that a full draw would assign. */
	private placeBlocks(): void {
		const container = this.root.querySelector<HTMLElement>(":scope > .bases-table-container");
		if (!container) return;
		const limits = this.limits();
		const blocks = Array.from(container.querySelectorAll<HTMLElement>(":scope > .bases-table"));
		let top = 0;
		blocks.forEach((block, index) => {
			block.style.top = `${top}px`;
			const body = block.querySelector<HTMLElement>(":scope > .bases-tbody");
			const rows = body ? body.querySelectorAll(".bases-tr[data-path]").length : 0;
			const heading = block.querySelector(".bases-group-heading");
			let height = heading ? limits.header : 0;
			if (!block.hasClass("is-collapsed")) height += rows * limits.row;
			top += height + (index < blocks.length - 1 ? limits.gap : 0);
		});
		container.style.height = `${top}px`;
	}

	/** The same record the built-in views read: one set of folded group ids per view, under the base's path. */
	private foldedGroups(): Set<string> {
		const path = this.basePath();
		const folds = new Set<string>();
		if (!path) return folds;
		const raw = this.app.loadLocalStorage(GROUP_FOLDS_PREFIX + path);
		if (!raw || typeof raw !== "object") return folds;
		const ids = (raw as Record<string, unknown>)[this.config.name];
		if (Array.isArray(ids)) {
			for (const id of ids) if (typeof id === "string") folds.add(id);
		}
		return folds;
	}

	private saveFolds(folds: ReadonlySet<string>): void {
		const path = this.basePath();
		if (!path) return;
		const raw = this.app.loadLocalStorage(GROUP_FOLDS_PREFIX + path);
		const record: Record<string, string[]> = {};
		if (raw && typeof raw === "object") {
			for (const [name, ids] of Object.entries(raw)) {
				if (Array.isArray(ids)) record[name] = ids.filter((id): id is string => typeof id === "string");
			}
		}
		const ids = Array.from(folds);
		if (ids.length > 0) record[this.config.name] = ids;
		else delete record[this.config.name];
		this.app.saveLocalStorage(GROUP_FOLDS_PREFIX + path, Object.keys(record).length > 0 ? record : null);
	}

	private basePath(): string | null {
		const controller = this.queryController as unknown as {query?: {file?: {path?: string}}};
		return controller.query?.file?.path ?? null;
	}

	private bindGroup(grip: HTMLButtonElement, heading: HTMLElement): void {
		grip.addEventListener("pointerdown", (event) => {
			if (event.button !== 0 || this.rowDrag || this.columnDrag || this.resizeDrag || this.groupDrag) return;
			const stored = heading.dataset.group;
			if (stored === undefined) return;
			event.preventDefault();
			event.stopPropagation();
			this.groupDrag = {stored, pointerId: event.pointerId, startY: event.clientY, moved: false, before: undefined};
			heading.tabIndex = 0;
			heading.focus();
			grip.setPointerCapture(event.pointerId);
			this.root.addClass("is-reordering-groups");
			heading.addClass("is-dragging");
		});
		grip.addEventListener("pointermove", (event) => {
			const drag = this.groupDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			if (!drag.moved && Math.abs(event.clientY - drag.startY) < DRAG_SLOP) return;
			drag.moved = true;
			drag.before = insertionBeforeSpan(groupSpans(this.root), event.clientY);
			this.markGroups(drag.before, drag.stored);
		});
		grip.addEventListener("pointerup", (event) => {
			const drag = this.groupDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			const {stored, moved, before} = drag;
			this.endDrag();
			if (moved && before !== undefined && before !== stored) this.commitGroups(moveBefore(groupOrderOf(this.root), stored, before));
			else this.flush();
		});
		grip.addEventListener("pointercancel", (event) => {
			if (!this.groupDrag || event.pointerId !== this.groupDrag.pointerId) return;
			this.endDrag();
			this.flush();
		});
	}

	private commitGroups(nextVisible: readonly string[]): void {
		const next = commitGroupOrder(readGroupOrder(this.config.get(GROUP_ORDER_KEY)), nextVisible);
		if (listsEqual(next, readGroupOrder(this.config.get(GROUP_ORDER_KEY)))) return;
		this.config.set(GROUP_ORDER_KEY, next);
		this.render();
	}

	private markGroups(before: string | null | undefined, stored: string): void {
		for (const el of Array.from(this.root.querySelectorAll(".bases-group-heading.is-drop-before, .bases-group-heading.is-drop-after"))) {
			el.removeClasses(["is-drop-before", "is-drop-after"]);
		}
		if (before === undefined || before === stored) return;
		const headings = Array.from(this.root.querySelectorAll<HTMLElement>(".bases-group-heading[data-group]"));
		if (before === null) {
			headings[headings.length - 1]?.addClass("is-drop-after");
			return;
		}
		headings.find((heading) => heading.dataset.group === before)?.addClass("is-drop-before");
	}

	private placeHandle(row: HTMLElement, entry: BasesEntry | null): void {
		const cell = row.createDiv({cls: "bases-td bases-manual-order-handle"});
		cell.style.insetInlineStart = "0px";
		cell.style.width = `${HANDLE_COLUMN_WIDTH}px`;
		if (!entry) return;
		const button = cell.createEl("button", {
			cls: "bases-manual-order-grip",
			attr: {type: "button", "aria-label": `Reorder ${entry.file.basename}`},
		});
		setIcon(button, "grip-vertical");
		this.bindRow(button, row);
	}

	/**
	 * The same three renderers as the built-in table: a file link for the
	 * name, the property editor for a note property, and the rendered value
	 * for a file property or a formula.
	 */
	private renderValue(inner: HTMLElement, entry: BasesEntry, property: BasesPropertyId): void {
		const {type, name} = parsePropertyId(property);
		if (property === "file.name") {
			inner.addClass("bases-rendered-value");
			if (!renderFileLink(this.app.renderContext, entry.file, inner)) this.renderPlainLink(inner, entry.file);
			return;
		}
		if (type === "note") {
			if (entry.file.extension !== "md") {
				inner.setAttr("disabled", "true");
				return;
			}
			if (this.renderEditor(inner, entry, name)) return;
		}
		inner.addClass("bases-rendered-value");
		try {
			const value = entry.getValue(property);
			if (value) value.renderTo(inner, this.app.renderContext);
		} catch (error) {
			inner.createDiv({cls: "bases-formula-error", text: error instanceof Error ? error.message : String(error)});
		}
	}

	private renderEditor(inner: HTMLElement, entry: BasesEntry, name: string): boolean {
		const types = (this.app as unknown as {metadataTypeManager?: MetadataTypeManager}).metadataTypeManager;
		const raw = readRawProperty(this.app.metadataCache.getFileCache(entry.file)?.frontmatter, name);
		const widget = types?.getTypeInfo(name, raw)?.inferred;
		if (!widget || typeof widget.render !== "function") return false;
		const file = entry.file;
		let last = JSON.stringify(raw);
		inner.addClass("bases-metadata-value", "metadata-property-value");
		inner.setAttr("data-property-type", widget.type);
		const editor = widget.render(inner, raw, {
			app: this.app,
			key: name,
			hoverSource: "bases",
			sourcePath: file.path,
			blur: () => {
				inner.scrollLeft = 0;
			},
			onChange: (value: unknown) => {
				const serialized = JSON.stringify(value);
				if (serialized === last) return;
				last = serialized;
				void this.app.fileManager.processFrontMatter(file, (frontmatter: Record<string, unknown>) => {
					writeRawProperty(frontmatter, name, value);
				});
			},
		});
		inner.addEventListener("click", (event) => {
			if (event.defaultPrevented || event.target !== inner || !editor || editor.type === "checkbox") return;
			editor.focus?.("end");
		});
		return true;
	}

	private renderPlainLink(inner: HTMLElement, file: TFile): void {
		const link = inner.createEl("a", {text: file.basename, href: file.path, cls: "internal-link"});
		link.addEventListener("click", (event) => {
			if (event.button !== 0 && event.button !== 1) return;
			event.preventDefault();
			void this.app.workspace.openLinkText(file.path, "", Keymap.isModEvent(event));
		});
	}

	private bindRow(button: HTMLButtonElement, row: HTMLElement): void {
		const body = row.parentElement;
		if (!(body instanceof HTMLElement)) return;
		button.addEventListener("pointerdown", (event) => {
			if (event.button !== 0 || this.rowDrag || this.columnDrag || this.resizeDrag || this.groupDrag) return;
			const path = row.dataset.path;
			if (!path) return;
			event.preventDefault();
			event.stopPropagation();
			this.rowDrag = {path, body, pointerId: event.pointerId, startY: event.clientY, moved: false, before: undefined};
			button.focus();
			button.setPointerCapture(event.pointerId);
			this.root.addClass("is-reordering");
			row.addClass("is-dragging");
		});
		button.addEventListener("pointermove", (event) => {
			const drag = this.rowDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			if (!drag.moved && Math.abs(event.clientY - drag.startY) < DRAG_SLOP) return;
			drag.moved = true;
			drag.before = insertionBeforeSpan(rowSpans(drag.body), event.clientY);
			this.markRows(drag.body, drag.before, drag.path);
		});
		button.addEventListener("pointerup", (event) => {
			const drag = this.rowDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			const {path, moved, before} = drag;
			this.endDrag();
			if (moved && before !== undefined && before !== path) this.commitRows(moveBefore(pathsOf(body), path, before), path);
			else this.flush();
		});
		button.addEventListener("pointercancel", (event) => {
			if (!this.rowDrag || event.pointerId !== this.rowDrag.pointerId) return;
			this.endDrag();
			this.flush();
		});
		button.addEventListener("keydown", (event) => {
			if (event.key !== "ArrowUp" && event.key !== "ArrowDown") return;
			const path = row.dataset.path;
			if (!path) return;
			event.preventDefault();
			this.commitRows(moveBy(pathsOf(body), path, event.key === "ArrowUp" ? -1 : 1), path);
		});
	}

	private bindColumn(cell: HTMLElement): void {
		cell.addEventListener("pointerdown", (event) => {
			if (event.button !== 0 || this.rowDrag || this.columnDrag || this.resizeDrag || this.groupDrag) return;
			if (event.target instanceof Element && event.target.closest(".bases-table-header-resizer")) return;
			const property = cell.dataset.property;
			if (!property) return;
			event.preventDefault();
			this.columnDrag = {property, pointerId: event.pointerId, startX: event.clientX, moved: false, before: undefined};
			cell.focus();
			cell.setPointerCapture(event.pointerId);
			this.root.addClass("is-reordering-columns");
			cell.addClass("is-dragging");
		});
		cell.addEventListener("pointermove", (event) => {
			const drag = this.columnDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			if (!drag.moved && Math.abs(event.clientX - drag.startX) < DRAG_SLOP) return;
			drag.moved = true;
			drag.before = insertionBeforeSpan(headerSpans(this.root), event.clientX);
			this.markColumns(drag.before, drag.property);
		});
		cell.addEventListener("pointerup", (event) => {
			const drag = this.columnDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			const {property, moved, before} = drag;
			this.endDrag();
			if (moved && before !== undefined && before !== property) this.commitColumns(moveBefore(this.columns(), property, before), property);
			else this.flush();
		});
		cell.addEventListener("pointercancel", (event) => {
			if (!this.columnDrag || event.pointerId !== this.columnDrag.pointerId) return;
			this.endDrag();
			this.flush();
		});
		cell.addEventListener("keydown", (event) => {
			if (event.target !== cell || (event.key !== "ArrowLeft" && event.key !== "ArrowRight")) return;
			const property = cell.dataset.property;
			if (!property) return;
			event.preventDefault();
			this.commitColumns(moveBy(this.columns(), property, event.key === "ArrowLeft" ? -1 : 1), property);
		});
	}

	private bindResizer(resizer: HTMLElement, property: string): void {
		resizer.addEventListener("pointerdown", (event) => {
			if (event.button !== 0 || this.rowDrag || this.columnDrag || this.resizeDrag || this.groupDrag) return;
			event.preventDefault();
			event.stopPropagation();
			const startWidth = this.columnWidth(property);
			this.resizeDrag = {
				property,
				pointerId: event.pointerId,
				startX: event.clientX,
				startWidth,
				width: startWidth,
				moved: false,
				ltr: getComputedStyle(this.root).direction !== "rtl",
			};
			resizer.setPointerCapture(event.pointerId);
			this.root.addClass("is-resizing");
			resizer.addClass("is-active");
		});
		resizer.addEventListener("pointermove", (event) => {
			const drag = this.resizeDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			const delta = (event.clientX - drag.startX) * (drag.ltr ? 1 : -1);
			if (!drag.moved && Math.abs(delta) < DRAG_SLOP) return;
			drag.moved = true;
			drag.width = resizeCustomWidth(drag.startWidth, delta, this.limits().min);
			this.relayout({property: drag.property, width: drag.width});
		});
		resizer.addEventListener("pointerup", (event) => {
			const drag = this.resizeDrag;
			if (!drag || event.pointerId !== drag.pointerId) return;
			const {width, moved} = drag;
			this.endDrag();
			if (moved) this.commitWidth(property, width);
			else this.flush();
		});
		resizer.addEventListener("pointercancel", (event) => {
			if (!this.resizeDrag || event.pointerId !== this.resizeDrag.pointerId) return;
			this.endDrag();
			this.relayout();
			this.flush();
		});
		resizer.addEventListener("dblclick", (event) => {
			event.preventDefault();
			event.stopPropagation();
			this.commitWidth(property, null);
		});
	}

	private columnWidth(property: string): number {
		const track = this.track;
		const index = track ? track.properties.indexOf(property as BasesPropertyId) : -1;
		return (track && index >= 0 ? track.widths[index] : undefined) ?? this.limits().min;
	}

	private commitRows(nextVisible: readonly string[], focus: string): void {
		const stored = keepExisting(this.currentOrder(), (path) => this.app.vault.getFileByPath(path) !== null);
		const next = commitVisibleOrder(stored, nextVisible);
		if (listsEqual(next, this.currentOrder())) return;
		this.orderOverride = next;
		this.pendingFocus = focus;
		try {
			this.config.set(ORDER_KEY, next);
		} finally {
			this.render();
			this.orderOverride = null;
			this.pendingFocus = null;
		}
	}

	private commitColumns(next: readonly string[], focus: string | null): void {
		if (listsEqual(this.columns(), next)) return;
		this.pendingColumn = focus;
		try {
			const config = this.config as unknown as {setOrder?: (order: string[]) => void};
			if (typeof config.setOrder === "function") config.setOrder(next.slice());
			else this.config.set("order", next.slice());
		} finally {
			this.render();
			this.pendingColumn = null;
		}
	}

	private commitWidth(property: string, width: number | null): void {
		const next = withColumnSize(readColumnSizes(this.config.get(COLUMN_SIZE_KEY)), property, width);
		this.config.set(COLUMN_SIZE_KEY, Object.keys(next).length > 0 ? next : null);
		this.render();
	}

	private markRows(body: HTMLElement, before: string | null | undefined, path: string): void {
		for (const el of Array.from(body.querySelectorAll(".is-drop-before, .is-drop-after"))) {
			el.removeClasses(["is-drop-before", "is-drop-after"]);
		}
		if (before === undefined || before === path) return;
		const rows = Array.from(body.querySelectorAll<HTMLElement>(".bases-tr"));
		if (before === null) {
			rows[rows.length - 1]?.addClass("is-drop-after");
			return;
		}
		rows.find((row) => row.dataset.path === before)?.addClass("is-drop-before");
	}

	private markColumns(before: string | null | undefined, property: string): void {
		for (const el of Array.from(this.root.querySelectorAll(".bases-thead .is-drop-before, .bases-thead .is-drop-after"))) {
			el.removeClasses(["is-drop-before", "is-drop-after"]);
		}
		if (before === undefined || before === property) return;
		const cells = Array.from(this.root.querySelectorAll<HTMLElement>(".bases-thead .bases-td[data-property]"));
		if (before === null) {
			cells[cells.length - 1]?.addClass("is-drop-after");
			return;
		}
		cells.find((cell) => cell.dataset.property === before)?.addClass("is-drop-before");
	}

	private endDrag(): void {
		this.rowDrag = null;
		this.columnDrag = null;
		this.resizeDrag = null;
		this.groupDrag = null;
		this.root.removeClasses(["is-reordering", "is-reordering-columns", "is-resizing", "is-reordering-groups"]);
		for (const el of Array.from(this.root.querySelectorAll(".is-dragging, .is-drop-before, .is-drop-after, .bases-table-header-resizer.is-active"))) {
			el.removeClasses(["is-dragging", "is-drop-before", "is-drop-after", "is-active"]);
		}
	}

	private focusPending(): void {
		const property = this.pendingColumn;
		if (property) {
			for (const cell of Array.from(this.root.querySelectorAll<HTMLElement>(".bases-thead .bases-td[data-property]"))) {
				if (cell.dataset.property !== property) continue;
				cell.focus({preventScroll: true});
				cell.scrollIntoView({block: "nearest", inline: "nearest"});
				return;
			}
		}
		const path = this.pendingFocus;
		if (!path) return;
		for (const row of Array.from(this.root.querySelectorAll<HTMLElement>(".bases-tr[data-path]"))) {
			if (row.dataset.path !== path) continue;
			const button = row.querySelector("button");
			if (!(button instanceof HTMLButtonElement)) return;
			button.focus({preventScroll: true});
			button.scrollIntoView({block: "nearest", inline: "nearest"});
			return;
		}
	}
}

function orderedEntries(group: BasesEntryGroup, order: readonly string[]): BasesEntry[] {
	const byPath = new Map<string, BasesEntry>();
	for (const entry of group.entries) byPath.set(entry.file.path, entry);
	const entries: BasesEntry[] = [];
	for (const path of applyOrder(Array.from(byPath.keys()), order)) {
		const entry = byPath.get(path);
		if (entry) entries.push(entry);
	}
	return entries;
}

function pathsOf(body: HTMLElement): string[] {
	const paths: string[] = [];
	for (const row of Array.from(body.querySelectorAll<HTMLElement>(".bases-tr[data-path]"))) {
		const path = row.dataset.path;
		if (path) paths.push(path);
	}
	return paths;
}

function rowSpans(body: HTMLElement): AxisSpan[] {
	const spans: AxisSpan[] = [];
	for (const row of Array.from(body.querySelectorAll<HTMLElement>(".bases-tr[data-path]"))) {
		const path = row.dataset.path;
		if (!path) continue;
		const rect = row.getBoundingClientRect();
		spans.push({path, start: rect.top, end: rect.bottom});
	}
	return spans;
}

function groupOrderOf(root: HTMLElement): string[] {
	const order: string[] = [];
	for (const heading of Array.from(root.querySelectorAll<HTMLElement>(".bases-group-heading[data-group]"))) {
		const stored = heading.dataset.group;
		if (stored !== undefined) order.push(stored);
	}
	return order;
}

function groupSpans(root: HTMLElement): AxisSpan[] {
	const spans: AxisSpan[] = [];
	for (const heading of Array.from(root.querySelectorAll<HTMLElement>(".bases-group-heading[data-group]"))) {
		const stored = heading.dataset.group;
		const block = heading.parentElement;
		if (stored === undefined || !(block instanceof HTMLElement)) continue;
		const rect = block.getBoundingClientRect();
		spans.push({path: stored, start: rect.top, end: rect.bottom});
	}
	return spans;
}

/** The id the built-in views store for a folded group: the value's constructor and the value itself. */
/** The raw content of a value, which the public type does not expose. */
function rawOf(key: Value): unknown {
	return (key as unknown as {data?: unknown}).data;
}

function groupFoldId(key: Value): string {
	const name = key.constructor.name;
	return `${name}:${key.toString()}`;
}

function renderGroupValue(el: HTMLElement, key: Value, app: App): void {
	const type = (key.constructor as {type?: string}).type;
	if (type === "Null") {
		el.setText("None");
		return;
	}
	const raw = rawOf(key);
	if (type === "Boolean" || typeof raw === "boolean") {
		const on = raw === true || (typeof raw !== "boolean" && key.toString() === "true");
		el.setText(on ? "true" : "false");
		return;
	}
	key.renderTo(el, app.renderContext);
}

function headerSpans(root: HTMLElement): AxisSpan[] {
	const spans: AxisSpan[] = [];
	for (const cell of Array.from(root.querySelectorAll<HTMLElement>(".bases-thead .bases-td[data-property]"))) {
		const property = cell.dataset.property;
		if (!property) continue;
		const rect = cell.getBoundingClientRect();
		spans.push({path: property, start: rect.left, end: rect.right});
	}
	return spans;
}

function headerIcon(app: App, type: string, name: string): string | null {
	if (type === "file") return "lucide-info";
	if (type === "formula") return "lucide-square-function";
	const types = (app as unknown as {metadataTypeManager?: MetadataTypeManager}).metadataTypeManager;
	try {
		return types?.getWidget(types.getPropertyInfo(name)?.widget)?.icon ?? null;
	} catch {
		return null;
	}
}

function rowMultiplier(value: unknown): number {
	if (value === "medium") return 2;
	if (value === "tall") return 4;
	if (value === "extra") return 8;
	return 1;
}

function readCssNumber(style: CSSStyleDeclaration, name: string, fallback: number): number {
	const value = Number.parseFloat(style.getPropertyValue(name));
	return Number.isFinite(value) && value > 0 ? value : fallback;
}

function renderFileLink(ctx: object, file: TFile, el: HTMLElement): boolean {
	const render = (ctx as {renderFileLink?: (file: TFile, display: null, el: HTMLElement) => void}).renderFileLink;
	if (typeof render !== "function") return false;
	render.call(ctx, file, null, el);
	return true;
}
