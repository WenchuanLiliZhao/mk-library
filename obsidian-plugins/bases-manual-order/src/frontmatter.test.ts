import assert from "node:assert/strict";
import {test} from "node:test";
import {frontmatterKey, normalizeValue, readRawProperty, writeRawProperty} from "./frontmatter.ts";

test("frontmatterKey prefers an exact key, then a case-insensitive one", () => {
	assert.equal(frontmatterKey({status: 1, Status: 2}, "Status"), "Status");
	assert.equal(frontmatterKey({status: 1}, "Status"), "status");
	assert.equal(frontmatterKey({other: 1}, "status"), "status");
});

test("readRawProperty returns null for a missing key or frontmatter", () => {
	assert.equal(readRawProperty(undefined, "a"), null);
	assert.equal(readRawProperty({b: 1}, "a"), null);
	assert.equal(readRawProperty({Done: true}, "done"), true);
});

test("normalizeValue stores empty strings and lists as null", () => {
	assert.equal(normalizeValue(""), null);
	assert.equal(normalizeValue([]), null);
	assert.deepEqual(normalizeValue(["a"]), ["a"]);
	assert.equal(normalizeValue(false), false);
	assert.equal(normalizeValue(0), 0);
});

test("writeRawProperty updates the matching key and skips null for an absent key", () => {
	const fm: Record<string, unknown> = {Done: false};
	writeRawProperty(fm, "done", true);
	assert.deepEqual(fm, {Done: true});
	writeRawProperty(fm, "tags", []);
	assert.deepEqual(fm, {Done: true});
	writeRawProperty(fm, "Done", "");
	assert.deepEqual(fm, {Done: null});
});
