/**
 * Live Preview treats `$$` as the opening of a display-math region and
 * keeps that region open until a later `$$`. An empty inline pair is the
 * same two characters. This module decides which of those two readings
 * applies, using only the current line and the lines after it.
 *
 * The line that closes an empty pair is not itself an opener. The stream
 * cannot see the line above, so the opener records how many lines remain
 * until that closer. Each later line counts the record down. At zero, that
 * lone `$$` stays text, and the paragraphs before the next formula stay prose.
 */

export interface LineStream {
	string: string;
	pos: number;
	next(): string | void;
	lookAhead?(n: number): string | undefined;
}

export interface MathStreamState {
	hmdOverride?: unknown;
	hmdInnerMode?: unknown;
	code?: number | boolean;
	indentedCode?: boolean;
	linkHref?: boolean;
	comment?: boolean;
	internalLink?: boolean;
	internalEmbed?: boolean;
	inMathBlock?: boolean;
	hmdLinkType?: number;
}

export type DollarKind = "display" | "plain";

const MAX_BLOCK_LINES = 500;
const MAX_PARAGRAPH_LINES = 80;

export type TokenFn = (stream: LineStream, state: MathStreamState) => string | null;

/** True when the stream is in ordinary prose, where `$` can start math. */
export function canTouchDollars(state: MathStreamState | null | undefined): boolean {
	if (!state || typeof state !== "object") return false;
	if (state.hmdOverride || state.hmdInnerMode || state.inMathBlock) return false;
	if (state.code || state.indentedCode || state.linkHref) return false;
	if (state.comment || state.internalLink || state.internalEmbed) return false;
	if (state.hmdLinkType) return false;
	return true;
}

/**
 * `plain` means the two dollar signs are an empty inline pair and must not
 * open a math region. `display` means a non-empty `$$...$$` region that
 * Obsidian should render as it does now. `null` means the cursor is not on
 * such a pair.
 */
export function dollarPairKind(stream: LineStream): DollarKind | null {
	const line = stream.string;
	const pos = stream.pos;
	if (line.slice(pos, pos + 2) !== "$$") return null;
	if (pos > 0 && line[pos - 1] === "\\") return null;

	const before = line.slice(0, pos);
	const rest = line.slice(pos + 2);
	const sameLine = findUnescapedDisplayClose(rest);
	if (sameLine >= 0) {
		return rest.slice(0, sameLine).trim() ? "display" : "plain";
	}

	// A line that is only `$$` can open a display block. The block counts
	// only when a later line closes it and the body is not blank.
	if (before.trim() === "" && rest.trim() === "") {
		return closedBlockKind(stream);
	}

	// `$$` at the start of a line, with text after it on that line, may
	// still be display math closed before the paragraph ends. It must not
	// cross a blank line: that is the case that turns the following
	// paragraphs into one formula.
	if (before.trim() === "") {
		return closedInParagraphKind(rest, stream);
	}

	// `$$` after other text on the line, with no closer on this line, is
	// an empty inline pair. Do not search the rest of the note for `$$`.
	return "plain";
}

const notedLines = new WeakSet<object>();
const emptyCloseIn = new WeakMap<object, number>();

function advanceEmptyClose(state: object): void {
	const left = emptyCloseIn.get(state);
	if (left == null) return;
	if (left <= 0) emptyCloseIn.delete(state);
	else emptyCloseIn.set(state, left - 1);
}

/** Count one line toward the closer of an empty pair. Once per line. */
function noteLine(stream: LineStream, state: MathStreamState): void {
	if (stream.pos !== 0) return;
	if (notedLines.has(stream)) return;
	notedLines.add(stream);
	advanceEmptyClose(state);
}

/** A blank line is not passed to the token function, so it is counted here. */
export function noteBlankLine(state: object | null | undefined): void {
	if (!state || typeof state !== "object") return;
	advanceEmptyClose(state);
}

/** Keep the count when the editor copies the parse state onto the next chunk. */
export function carryEmptyClose(from: unknown, to: unknown): void {
	if (!from || !to || typeof from !== "object" || typeof to !== "object") return;
	const left = emptyCloseIn.get(from);
	if (left == null) return;
	emptyCloseIn.set(to, left);
}

function scheduledClose(state: MathStreamState): boolean {
	return emptyCloseIn.get(state) === 0;
}

/** A `$$` with no other text on its line, the cursor standing on that pair. */
function atLonePair(stream: LineStream): boolean {
	if (stream.string.slice(stream.pos, stream.pos + 2) !== "$$") return false;
	if (stream.pos > 0 && stream.string[stream.pos - 1] === "\\") return false;
	return stream.string.slice(0, stream.pos).trim() === "" && stream.string.slice(stream.pos + 2).trim() === "";
}

/**
 * How many lines ahead the closer of an empty block stands, or null when
 * this `$$` is not that opener. The closer's own line must contain nothing
 * besides the pair.
 */
function emptyBlockCloseIn(stream: LineStream): number | null {
	if (!atLonePair(stream)) return null;
	let body = "";
	for (let i = 1; i <= MAX_BLOCK_LINES; i++) {
		const next = lineAhead(stream, i);
		if (next === undefined) return null;
		const close = findUnescapedDisplayClose(next);
		if (close >= 0) {
			body += "\n" + next.slice(0, close);
			const after = next.slice(close + 2);
			if (!body.trim() && !after.trim()) return i;
			return null;
		}
		body += "\n" + next;
	}
	return null;
}

export function applyGuard(
	original: TokenFn,
	stream: LineStream,
	state: MathStreamState
): string | null {
	noteLine(stream, state);
	if (canTouchDollars(state) && (scheduledClose(state) && atLonePair(stream) || dollarPairKind(stream) === "plain")) {
		if (scheduledClose(state) && atLonePair(stream)) emptyCloseIn.delete(state);
		else {
			const distance = emptyBlockCloseIn(stream);
			if (distance != null) emptyCloseIn.set(state, distance);
		}
		stream.next();
		stream.next();
		return null;
	}
	return original(stream, state);
}

function closedBlockKind(stream: LineStream): DollarKind {
	let body = "";
	for (let i = 1; i <= MAX_BLOCK_LINES; i++) {
		const next = lineAhead(stream, i);
		if (next === undefined) break;
		const close = findUnescapedDisplayClose(next);
		if (close >= 0) {
			body += "\n" + next.slice(0, close);
			return body.trim() ? "display" : "plain";
		}
		body += "\n" + next;
	}
	return "plain";
}

function closedInParagraphKind(rest: string, stream: LineStream): DollarKind {
	let body = rest;
	for (let i = 1; i <= MAX_PARAGRAPH_LINES; i++) {
		const next = lineAhead(stream, i);
		if (next === undefined) break;
		if (next.trim() === "") return "plain";
		const close = findUnescapedDisplayClose(next);
		if (close >= 0) {
			body += "\n" + next.slice(0, close);
			return body.trim() ? "display" : "plain";
		}
		body += "\n" + next;
	}
	return "plain";
}

function lineAhead(stream: LineStream, n: number): string | undefined {
	if (typeof stream.lookAhead !== "function") return undefined;
	try {
		const line = stream.lookAhead(n);
		return typeof line === "string" ? line : undefined;
	} catch {
		return undefined;
	}
}

/** Index of a `$$` that is not escaped by a backslash, or -1. */
export function findUnescapedDisplayClose(text: string): number {
	for (let i = 0; i < text.length - 1; i++) {
		if (text[i] === "\\") {
			i++;
			continue;
		}
		if (text[i] === "$" && text[i + 1] === "$") return i;
	}
	return -1;
}
