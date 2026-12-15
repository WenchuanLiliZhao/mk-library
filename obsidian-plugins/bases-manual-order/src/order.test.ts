import assert from "node:assert/strict";
import test from "node:test";
import {
	applyOrder,
	commitVisibleOrder,
	insertionBefore,
	insertionBeforeSpan,
	keepExisting,
	listsEqual,
	moveBefore,
	moveBy,
	readOrder,
} from "./order.ts";

test("a stored list keeps only non-empty strings, in their first occurrence", () => {
	assert.deepEqual(readOrder(["a.md", "", "a.md", 1, "b.md", null]), ["a.md", "b.md"]);
	assert.deepEqual(readOrder(undefined), []);
	assert.deepEqual(readOrder({}), []);
});

test("paths already stored keep that sequence, and a new path follows them", () => {
	assert.deepEqual(applyOrder(["c.md", "a.md", "b.md", "d.md"], ["b.md", "a.md"]), ["b.md", "a.md", "c.md", "d.md"]);
});

test("an empty stored list leaves the order Bases supplied", () => {
	assert.deepEqual(applyOrder(["b.md", "a.md"], []), ["b.md", "a.md"]);
});

test("a drag fills the slots of the visible paths and leaves a hidden path where it was", () => {
	assert.deepEqual(
		commitVisibleOrder(["a.md", "hidden.md", "b.md", "c.md"], ["a.md", "c.md", "b.md"]),
		["a.md", "hidden.md", "c.md", "b.md"],
	);
});

test("a path the list has not stored is appended", () => {
	assert.deepEqual(commitVisibleOrder(["z.md"], ["b.md", "a.md"]), ["z.md", "b.md", "a.md"]);
});

test("a deleted path is dropped only when the caller says it is gone", () => {
	assert.deepEqual(keepExisting(["a.md", "gone.md", "b.md"], (path) => path !== "gone.md"), ["a.md", "b.md"]);
});

test("dropping a row onto itself does not move it", () => {
	assert.deepEqual(moveBefore(["a.md", "b.md"], "a.md", "a.md"), ["a.md", "b.md"]);
});

test("a row moves before another row, or to the end", () => {
	assert.deepEqual(moveBefore(["a.md", "b.md", "c.md"], "a.md", "c.md"), ["b.md", "a.md", "c.md"]);
	assert.deepEqual(moveBefore(["a.md", "b.md", "c.md"], "a.md", null), ["b.md", "c.md", "a.md"]);
});

test("an arrow key swaps a row with its neighbor and stops at the end", () => {
	assert.deepEqual(moveBy(["a.md", "b.md", "c.md"], "b.md", -1), ["b.md", "a.md", "c.md"]);
	assert.deepEqual(moveBy(["a.md", "b.md", "c.md"], "a.md", -1), ["a.md", "b.md", "c.md"]);
	assert.deepEqual(moveBy(["a.md", "b.md"], "a.md", 1), ["b.md", "a.md"]);
});

test("the upper half of a row inserts before it, and the lower half of the last row inserts at the end", () => {
	const rows = [
		{path: "a.md", top: 0, bottom: 20},
		{path: "b.md", top: 20, bottom: 40},
	];
	assert.equal(insertionBefore(rows, 5), "a.md");
	assert.equal(insertionBefore(rows, 30), null);
	assert.equal(insertionBefore(rows, 50), undefined);
});

test("the left half of a column inserts before it, and the right half of the last column inserts at the end", () => {
	const spans = [
		{path: "file.name", start: 0, end: 40},
		{path: "note.tags", start: 40, end: 80},
	];
	assert.equal(insertionBeforeSpan(spans, 10), "file.name");
	assert.equal(insertionBeforeSpan(spans, 60), null);
	assert.equal(insertionBeforeSpan(spans, 90), undefined);
});

test("two lists match only when every path agrees", () => {
	assert.equal(listsEqual(["a.md"], ["a.md"]), true);
	assert.equal(listsEqual(["a.md"], ["b.md"]), false);
	assert.equal(listsEqual(["a.md"], ["a.md", "b.md"]), false);
});
