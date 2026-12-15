import assert from "node:assert/strict";
import test from "node:test";
import {displayWidth, layoutColumns, readColumnSizes, resizeCustomWidth, withColumnSize} from "./column-size.ts";

test("a stored map keeps positive finite widths", () => {
	assert.deepEqual(readColumnSizes({"file.name": 240, "note.tags": 0, missing: "wide"}), {"file.name": 240});
	assert.deepEqual(readColumnSizes(null), {});
});

test("a custom width may pass the maximum, and a measured width may not", () => {
	assert.equal(displayWidth(800, 10, 40, 300), 800);
	assert.equal(displayWidth(10, 10, 40, 300), 40);
	assert.equal(displayWidth(undefined, 900, 40, 300), 300);
	assert.equal(displayWidth(undefined, 20, 40, 300), 40);
});

test("a drag is rounded and kept at or above the minimum", () => {
	assert.equal(resizeCustomWidth(180, 40.4, 40), 220);
	assert.equal(resizeCustomWidth(180, -1000, 40), 40);
});

test("narrow columns give the leftover to the last column when it has no custom width", () => {
	const laid = layoutColumns(["file.name", "note.tags"], {"file.name": 100}, {"note.tags": 80}, 40, 300, 501, 36);
	assert.deepEqual(laid.widths, [100, 364]);
	assert.equal(laid.total, 500);
});

test("columns wider than the scrollport keep their widths", () => {
	const laid = layoutColumns(["file.name", "note.tags"], {"file.name": 800, "note.tags": 800}, {}, 40, 300, 400, 36);
	assert.deepEqual(laid.widths, [800, 800]);
	assert.equal(laid.total, 1636);
});

test("writing a width leaves the other columns, and null clears one column", () => {
	const sizes = {"file.name": 240, "note.tags": 120};
	assert.deepEqual(withColumnSize(sizes, "note.tags", 160), {"file.name": 240, "note.tags": 160});
	assert.deepEqual(sizes, {"file.name": 240, "note.tags": 120});
	assert.deepEqual(withColumnSize(sizes, "note.tags", null), {"file.name": 240});
});
