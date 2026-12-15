/**
 * The manual order of the groups of one Bases view, stored on that view
 * under `groupOrder`. Each entry is the group's value written the way Bases
 * writes a group value, so the built-in views read the same list.
 *
 * A value the list has never stored keeps the place Bases gave it and
 * follows the values the list records. A value the list records that no
 * group currently has stays in the list, so the group returns to its place
 * when it has entries again. A drag reorders only the groups on screen.
 */

export const GROUP_ORDER_KEY = "groupOrder";

export interface GroupValue {
	/** The stored form of the value, and the identity of the group. */
	stored: string;
	/** The text of the value, used to match a stored entry back to a group. */
	text: string;
}

export function readGroupOrder(value: unknown): string[] {
	if (!Array.isArray(value)) return [];
	const order: string[] = [];
	const seen = new Set<string>();
	for (const item of value) {
		if (typeof item !== "string" || seen.has(item)) continue;
		seen.add(item);
		order.push(item);
	}
	return order;
}

/**
 * Groups named in `order` keep that sequence. A group the list has never
 * stored keeps its relative place and follows them. A group is named by the
 * text of its value, because that is what a stored entry compares against.
 */
export function applyGroupOrder(groups: readonly GroupValue[], order: readonly string[]): GroupValue[] {
	const rank = new Map<string, number>();
	order.forEach((stored, index) => {
		if (!rank.has(stored)) rank.set(stored, index);
	});
	const known: {group: GroupValue; rank: number}[] = [];
	const unknown: GroupValue[] = [];
	const seen = new Set<string>();
	for (const group of groups) {
		if (seen.has(group.stored)) continue;
		seen.add(group.stored);
		const placed = rank.get(group.text);
		if (placed === undefined) unknown.push(group);
		else known.push({group, rank: placed});
	}
	known.sort((a, b) => a.rank - b.rank);
	return known.map((item) => item.group).concat(unknown);
}

/**
 * Write the new sequence of the visible groups back into the stored list.
 * `visible` is that sequence, already in stored form. A stored entry that
 * no visible group matches stays where it is. A visible group the list did
 * not yet contain is appended.
 */
export function commitGroupOrder(stored: readonly string[], visible: readonly string[]): string[] {
	const visibleSet = new Set(visible);
	const queue = visible.slice();
	const next: string[] = [];
	const used = new Set<string>();
	for (const item of stored) {
		if (used.has(item)) continue;
		if (visibleSet.has(item)) {
			const placed = queue.shift();
			if (placed === undefined || used.has(placed)) continue;
			next.push(placed);
			used.add(placed);
			continue;
		}
		next.push(item);
		used.add(item);
	}
	for (const item of queue) {
		if (used.has(item)) continue;
		next.push(item);
		used.add(item);
	}
	return next;
}

/**
 * The stored form of one group value, matching the form Bases itself writes
 * into `groupOrder`. `null` is a value the layout cannot store, and such a
 * group is left out of the manual order.
 */
export function groupStored(value: unknown): string | null {
	if (value === null || value === undefined) return "";
	if (typeof value === "string") return value;
	if (typeof value === "number") return Number.isFinite(value) ? String(value) : null;
	if (typeof value === "boolean") return value ? "true" : "false";
	if (Array.isArray(value)) return value.map((item) => scalarText(item)).join(", ");
	return null;
}

function scalarText(value: unknown): string {
	if (value === null || value === undefined) return "null";
	if (typeof value === "string" || typeof value === "number" || typeof value === "boolean") return String(value);
	return "";
}
