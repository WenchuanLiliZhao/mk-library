/**
 * The manual order of one Bases view is a list of vault paths, stored on
 * that view. A path keeps its place while a filter hides the file. A drag
 * reorders only the paths that are on screen: each of those paths occupies
 * a slot in the stored list, and the drag fills those slots in the new
 * sequence. Paths that are not on screen stay in the slots they had.
 * A path the list has never stored follows the ones it has, in the order
 * Bases supplied.
 */

export const ORDER_KEY = "manualOrder";

export interface RowSpan {
	path: string;
	top: number;
	bottom: number;
}

export interface AxisSpan {
	path: string;
	start: number;
	end: number;
}

export function readOrder(value: unknown): string[] {
	if (!Array.isArray(value)) return [];
	const order: string[] = [];
	const seen = new Set<string>();
	for (const item of value) {
		if (typeof item !== "string" || item.length === 0 || seen.has(item)) continue;
		seen.add(item);
		order.push(item);
	}
	return order;
}

export function listsEqual(a: readonly string[], b: readonly string[]): boolean {
	if (a.length !== b.length) return false;
	for (let i = 0; i < a.length; i++) {
		if (a[i] !== b[i]) return false;
	}
	return true;
}

export function keepExisting(order: readonly string[], exists: (path: string) => boolean): string[] {
	return order.filter((path) => exists(path));
}

/** Paths named in `order` keep that sequence. Any other path keeps its relative place and follows them. */
export function applyOrder(paths: readonly string[], order: readonly string[]): string[] {
	const rank = new Map<string, number>();
	order.forEach((path, index) => {
		if (!rank.has(path)) rank.set(path, index);
	});
	const known: {path: string; rank: number}[] = [];
	const unknown: string[] = [];
	const seen = new Set<string>();
	for (const path of paths) {
		if (seen.has(path)) continue;
		seen.add(path);
		const placed = rank.get(path);
		if (placed === undefined) unknown.push(path);
		else known.push({path, rank: placed});
	}
	known.sort((a, b) => a.rank - b.rank);
	return known.map((item) => item.path).concat(unknown);
}

/**
 * Write the new sequence of the visible paths back into the stored list.
 * `visible` is that sequence. A stored path that is not visible stays where
 * it is. A visible path the list did not yet contain is appended.
 */
export function commitVisibleOrder(stored: readonly string[], visible: readonly string[]): string[] {
	const visibleSet = new Set(visible);
	const queue = visible.slice();
	const next: string[] = [];
	const used = new Set<string>();
	for (const path of stored) {
		if (used.has(path)) continue;
		if (visibleSet.has(path)) {
			const placed = queue.shift();
			if (placed === undefined || used.has(placed)) continue;
			next.push(placed);
			used.add(placed);
			continue;
		}
		next.push(path);
		used.add(path);
	}
	for (const path of queue) {
		if (used.has(path)) continue;
		next.push(path);
		used.add(path);
	}
	return next;
}

/** Place `path` immediately before `before`. `before === null` places it last. Dropping a row onto itself does not move it. */
export function moveBefore(paths: readonly string[], path: string, before: string | null): string[] {
	if (before === path) return paths.slice();
	const without = paths.filter((item) => item !== path);
	if (before === null) return without.concat(path);
	const index = without.indexOf(before);
	if (index < 0) return without.concat(path);
	return without.slice(0, index).concat(path, without.slice(index));
}

export function moveBy(paths: readonly string[], path: string, delta: -1 | 1): string[] {
	const index = paths.indexOf(path);
	const target = index + delta;
	if (index < 0 || target < 0 || target >= paths.length) return paths.slice();
	const next = paths.slice();
	const [item] = next.splice(index, 1);
	if (item === undefined) return paths.slice();
	next.splice(target, 0, item);
	return next;
}

/**
 * Which item the pointer would insert before, measured along one axis.
 * `null` places the dragged item last. `undefined` means the pointer is
 * not over an item. The caller treats a result equal to the dragged id as
 * no move.
 */
export function insertionBeforeSpan(spans: readonly AxisSpan[], cursor: number): string | null | undefined {
	for (let i = 0; i < spans.length; i++) {
		const span = spans[i];
		if (!span || cursor < span.start || cursor > span.end) continue;
		const mid = span.start + (span.end - span.start) / 2;
		if (cursor < mid) return span.path;
		const next = spans[i + 1];
		return next ? next.path : null;
	}
	return undefined;
}

export function insertionBefore(rows: readonly RowSpan[], y: number): string | null | undefined {
	return insertionBeforeSpan(
		rows.map((row) => ({path: row.path, start: row.top, end: row.bottom})),
		y,
	);
}
