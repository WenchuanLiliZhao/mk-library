import assert from "node:assert/strict";
import {test} from "node:test";
import {applyGroupOrder, commitGroupOrder, groupStored, readGroupOrder} from "./groups.ts";

const group = (stored: string, text = stored) => ({stored, text});

test("readGroupOrder keeps only strings and drops duplicates", () => {
	assert.deepEqual(readGroupOrder(["b", 1, "a", "b", ""]), ["b", "a", ""]);
	assert.deepEqual(readGroupOrder("nope"), []);
});

test("applyGroupOrder puts recorded groups first and keeps the rest in place", () => {
	const groups = [group("c"), group("a"), group("b"), group("d")];
	assert.deepEqual(
		applyGroupOrder(groups, ["b", "a"]).map((item) => item.stored),
		["b", "a", "c", "d"],
	);
});

test("applyGroupOrder matches a stored entry by the text of the value", () => {
	const groups = [group("true", "true"), group("false", "false")];
	assert.deepEqual(
		applyGroupOrder(groups, ["false"]).map((item) => item.stored),
		["false", "true"],
	);
});

test("applyGroupOrder ignores a stored entry that matches no group", () => {
	assert.deepEqual(
		applyGroupOrder([group("a"), group("b")], ["gone", "b"]).map((item) => item.stored),
		["b", "a"],
	);
});

test("commitGroupOrder keeps a hidden group in its slot", () => {
	assert.deepEqual(commitGroupOrder(["b", "hidden", "a"], ["a", "b"]), ["a", "hidden", "b"]);
});

test("commitGroupOrder appends a group the list has never stored", () => {
	assert.deepEqual(commitGroupOrder(["a"], ["b", "a"]), ["b", "a"]);
});

test("groupStored writes the form Bases stores", () => {
	assert.equal(groupStored(null), "");
	assert.equal(groupStored(undefined), "");
	assert.equal(groupStored("draft"), "draft");
	assert.equal(groupStored(true), "true");
	assert.equal(groupStored(3), "3");
	assert.equal(groupStored(["a", "b"]), "a, b");
	assert.equal(groupStored(Number.NaN), null);
	assert.equal(groupStored({a: 1}), null);
});
