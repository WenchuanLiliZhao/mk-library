/** The first alias, or null when there is nothing to show as a title. */
export function firstAlias(aliases: unknown): string | null {
	if (typeof aliases === "string") return nonempty(aliases);
	if (!Array.isArray(aliases)) return null;
	return nonempty(aliases[0]);
}

/**
 * Replace the first alias with `next`. A blank commit is refused and the
 * frontmatter is left unchanged. A list keeps every later alias. A string
 * is replaced by the new text.
 */
export function writeFirstAlias(frontmatter: {aliases?: unknown}, next: string): boolean {
	const text = next.replace(/[\r\n]+/g, " ").trim();
	if (text.length === 0) return false;
	const aliases = frontmatter.aliases;
	if (typeof aliases === "string") {
		frontmatter.aliases = text;
		return true;
	}
	if (!Array.isArray(aliases) || aliases.length === 0) return false;
	if (typeof aliases[0] !== "string") return false;
	aliases[0] = text;
	return true;
}

function nonempty(value: unknown): string | null {
	if (typeof value !== "string") return null;
	const text = value.trim();
	return text.length > 0 ? text : null;
}
