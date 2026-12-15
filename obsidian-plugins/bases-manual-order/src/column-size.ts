/**
 * Column widths follow the built-in table. A custom width is a pixel value
 * stored under `columnSize` and is only forced up to the minimum. A width
 * that has not been dragged is the measured content, clamped to the minimum
 * and the maximum. When the columns are narrower than the scrollport and
 * the last column has no custom width, that column takes the leftover.
 */

export const COLUMN_SIZE_KEY = "columnSize";
export const HANDLE_COLUMN_WIDTH = 36;
export const FALLBACK_MIN_WIDTH = 40;
export const FALLBACK_MAX_WIDTH = 300;

export function readColumnSizes(value: unknown): Record<string, number> {
	if (!value || typeof value !== "object" || Array.isArray(value)) return {};
	const sizes: Record<string, number> = {};
	for (const [property, width] of Object.entries(value)) {
		if (typeof width !== "number" || !Number.isFinite(width) || width <= 0) continue;
		sizes[property] = width;
	}
	return sizes;
}

export function displayWidth(custom: number | undefined, measured: number, min: number, max: number): number {
	if (custom !== undefined && custom > 0) return Math.max(min, Math.round(custom));
	const auto = Number.isFinite(measured) ? measured : min;
	return Math.min(max, Math.max(min, Math.round(auto)));
}

export function resizeCustomWidth(startWidth: number, delta: number, min: number): number {
	return Math.max(min, Math.round(startWidth + delta));
}

/**
 * `widths` lines up with `properties`. `total` includes the handle column.
 * `clientWidth` is the scrollport. Pass 0 when it is not known yet.
 */
export function layoutColumns(
	properties: readonly string[],
	custom: Readonly<Record<string, number>>,
	measured: Readonly<Record<string, number>>,
	min: number,
	max: number,
	clientWidth: number,
	handleWidth: number,
): {widths: number[]; total: number} {
	const widths = properties.map((property) => displayWidth(custom[property], measured[property] ?? min, min, max));
	let total = handleWidth + widths.reduce((sum, width) => sum + width, 0);
	const last = widths.length - 1;
	const lastProperty = last >= 0 ? properties[last] : undefined;
	const lastIsCustom = lastProperty !== undefined && (custom[lastProperty] ?? 0) > 0;
	if (last >= 0 && !lastIsCustom && clientWidth > 1 && total < clientWidth - 1) {
		const extra = clientWidth - 1 - total;
		widths[last] = (widths[last] ?? 0) + extra;
		total += extra;
	}
	return {widths, total};
}

/** `width === null` clears the custom size. The result is a new map. */
export function withColumnSize(
	sizes: Readonly<Record<string, number>>,
	property: string,
	width: number | null,
): Record<string, number> {
	const next = {...sizes};
	if (width === null) delete next[property];
	else next[property] = width;
	return next;
}
