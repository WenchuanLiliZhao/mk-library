import {ViewPlugin, type EditorView, type ViewUpdate} from "@codemirror/view";
import {applyGuard, carryEmptyClose, noteBlankLine, type LineStream, type MathStreamState, type TokenFn} from "./decide";

const HYPERMD_MARK = "formatting-math-begin";

interface StreamParser {
	token: TokenFn;
	startState?: () => unknown;
	copyState?: (state: unknown) => unknown;
	blankLine?: (state: MathStreamState, indent?: number) => string | null | undefined;
}

interface ParseContext {
	fragments: unknown[];
	tree: unknown;
	treeLen: number;
	parse: unknown;
	skipped?: unknown[];
	work?: unknown;
}

const wrappedParsers = new WeakSet<StreamParser>();
const reparsedViews = new WeakSet<EditorView>();

function isHypermdToken(token: TokenFn): boolean {
	return Function.prototype.toString.call(token).includes(HYPERMD_MARK);
}

function wrapParser(parser: StreamParser): void {
	if (wrappedParsers.has(parser)) return;
	if (!isHypermdToken(parser.token)) return;
	const original = parser.token;
	parser.token = (stream: LineStream, state: MathStreamState) => applyGuard(original, stream, state);
	if (typeof parser.copyState === "function") {
		const copyState = parser.copyState;
		parser.copyState = (state: unknown) => {
			const next = copyState(state);
			carryEmptyClose(state, next);
			return next;
		};
	}
	if (typeof parser.blankLine === "function") {
		const blankLine = parser.blankLine;
		parser.blankLine = (state: MathStreamState, indent?: number) => {
			noteBlankLine(state);
			return blankLine(state, indent);
		};
	}
	wrappedParsers.add(parser);
}

function stateSlots(state: unknown): unknown[] {
	const record = state as {
		values?: unknown[];
		config?: {staticValues?: unknown[]};
	};
	const slots: unknown[] = [];
	if (Array.isArray(record.values)) slots.push(...record.values);
	if (Array.isArray(record.config?.staticValues)) slots.push(...record.config.staticValues);
	return slots;
}

function findStreamParsers(state: unknown): StreamParser[] {
	const slots = stateSlots(state);
	const found: StreamParser[] = [];
	const seen = new Set<unknown>();
	const consider = (value: unknown) => {
		if (!value || typeof value !== "object" || seen.has(value)) return;
		seen.add(value);
		const parser = (value as {streamParser?: StreamParser}).streamParser;
		if (parser && typeof parser.token === "function" && typeof parser.startState === "function") {
			found.push(parser);
		}
	};
	for (const value of slots) {
		consider(value);
		if (!value || typeof value !== "object") continue;
		const record = value as {context?: {parser?: unknown}; parser?: unknown; language?: unknown};
		consider(record.context);
		consider(record.parser);
		consider(record.context?.parser);
		consider(record.language);
	}
	return found;
}

function findParseContexts(state: unknown): ParseContext[] {
	const slots = stateSlots(state);
	const found: ParseContext[] = [];
	const seen = new Set<unknown>();
	const consider = (value: unknown, depth: number) => {
		if (!value || typeof value !== "object" || seen.has(value) || depth > 3) return;
		seen.add(value);
		const ctx = value as ParseContext;
		if (Array.isArray(ctx.fragments) && typeof ctx.treeLen === "number" && typeof ctx.work === "function") {
			found.push(ctx);
			return;
		}
		const nested = (value as {context?: unknown}).context;
		if (nested) consider(nested, depth + 1);
	};
	for (const value of slots) consider(value, 0);
	return found;
}

function dropCachedTree(ctx: ParseContext): void {
	ctx.fragments = [];
	ctx.treeLen = 0;
	ctx.parse = null;
	if (Array.isArray(ctx.skipped)) ctx.skipped = [];
	// The field update reparses only when this tree is not the one it stored.
	ctx.tree = Object.create(null);
}

/** Replace the live HyperMD token and drop the parse that was built with the old one. */
export function patchEditorView(view: EditorView): void {
	if ((view as unknown as {destroyed?: boolean}).destroyed) return;
	const parsers = findStreamParsers(view.state);
	for (const parser of parsers) wrapParser(parser);
	const wrapped = parsers.filter((parser) => wrappedParsers.has(parser)).length;
	if (reparsedViews.has(view)) return;
	if (wrapped === 0) return;
	const contexts = findParseContexts(view.state);
	if (contexts.length === 0) return;
	for (const ctx of contexts) dropCachedTree(ctx);
	reparsedViews.add(view);
	try {
		view.dispatch({});
	} catch (err) {
		reparsedViews.delete(view);
		console.error("[inline-math-content]", err);
	}
}

function schedulePatch(view: EditorView): void {
	queueMicrotask(() => {
		if (!reparsedViews.has(view)) patchEditorView(view);
	});
}

export const inlineMathContentExtension = ViewPlugin.fromClass(
	class {
		constructor(view: EditorView) {
			schedulePatch(view);
		}
		update(update: ViewUpdate): void {
			if (!reparsedViews.has(update.view)) schedulePatch(update.view);
		}
	}
);
