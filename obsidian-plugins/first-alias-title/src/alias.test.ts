import assert from "node:assert/strict";
import test from "node:test";
import {firstAlias, writeFirstAlias} from "./alias.ts";

test("a list yields its first alias", () => {
	assert.equal(firstAlias(["Russell’s Paradox", "Russell’s paradox"]), "Russell’s Paradox");
});

test("a string alias is that string", () => {
	assert.equal(firstAlias("Classes and Sets"), "Classes and Sets");
});

test("surrounding space is not part of the title", () => {
	assert.equal(firstAlias(["  One  ", "two"]), "One");
	assert.equal(firstAlias("  One  "), "One");
});

test("a missing, empty, or blank alias yields nothing", () => {
	assert.equal(firstAlias(undefined), null);
	assert.equal(firstAlias(null), null);
	assert.equal(firstAlias([]), null);
	assert.equal(firstAlias(""), null);
	assert.equal(firstAlias("   "), null);
	assert.equal(firstAlias(["  ", "two"]), null);
	assert.equal(firstAlias([1, "two"]), null);
});

test("a list keeps every alias after the first", () => {
	const frontmatter = {aliases: ["One", "two", "Two"]};
	assert.equal(writeFirstAlias(frontmatter, "Won"), true);
	assert.deepEqual(frontmatter.aliases, ["Won", "two", "Two"]);
});

test("a string alias is replaced by the new text", () => {
	const frontmatter = {aliases: "One"};
	assert.equal(writeFirstAlias(frontmatter, "Won"), true);
	assert.equal(frontmatter.aliases, "Won");
});

test("a line break in the title becomes a space", () => {
	const frontmatter = {aliases: ["One"]};
	assert.equal(writeFirstAlias(frontmatter, "Won\nagain"), true);
	assert.deepEqual(frontmatter.aliases, ["Won again"]);
});

test("a blank commit leaves the frontmatter in place", () => {
	const listed = {aliases: ["One", "two"]};
	assert.equal(writeFirstAlias(listed, "  \n "), false);
	assert.deepEqual(listed.aliases, ["One", "two"]);

	const named = {aliases: "One"};
	assert.equal(writeFirstAlias(named, ""), false);
	assert.equal(named.aliases, "One");

	const missing: {aliases?: unknown} = {};
	assert.equal(writeFirstAlias(missing, "Won"), false);
	assert.equal(missing.aliases, undefined);

	const empty = {aliases: [] as unknown[]};
	assert.equal(writeFirstAlias(empty, "Won"), false);
	assert.deepEqual(empty.aliases, []);

	const numbered = {aliases: [1, "two"]};
	assert.equal(writeFirstAlias(numbered, "Won"), false);
	assert.deepEqual(numbered.aliases, [1, "two"]);
});
