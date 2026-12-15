/**
 * Frontmatter keys match case-insensitively, as in the built-in table: an
 * edit to `Status` lands on an existing `status` key instead of adding a
 * second one.
 */
export function frontmatterKey(frontmatter: Readonly<Record<string, unknown>>, name: string): string {
	if (Object.prototype.hasOwnProperty.call(frontmatter, name)) return name;
	const lower = name.toLowerCase();
	for (const key of Object.keys(frontmatter)) {
		if (key.toLowerCase() === lower) return key;
	}
	return name;
}

export function readRawProperty(frontmatter: Readonly<Record<string, unknown>> | undefined, name: string): unknown {
	if (!frontmatter) return null;
	const key = frontmatterKey(frontmatter, name);
	return Object.prototype.hasOwnProperty.call(frontmatter, key) ? frontmatter[key] : null;
}

/** An empty string or an empty list is stored as null. */
export function normalizeValue(value: unknown): unknown {
	if (value === "" || (Array.isArray(value) && value.length === 0)) return null;
	return value;
}

/** Writes in place. A null value for a key that is absent leaves the frontmatter unchanged. */
export function writeRawProperty(frontmatter: Record<string, unknown>, name: string, value: unknown): void {
	const next = normalizeValue(value);
	const key = frontmatterKey(frontmatter, name);
	if (!Object.prototype.hasOwnProperty.call(frontmatter, key) && next == null) return;
	frontmatter[key] = next;
}
