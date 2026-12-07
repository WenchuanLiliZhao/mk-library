import assert from "node:assert/strict";
import test from "node:test";
import {applyGuard, carryEmptyClose, dollarPairKind, noteBlankLine, type LineStream, type MathStreamState, type TokenFn} from "./decide.ts";

function stream(line: string, pos: number, ahead: string[] = []): LineStream {
	return {
		string: line,
		pos,
		next() {
			if (this.pos < this.string.length) return this.string.charAt(this.pos++);
		},
		lookAhead(n: number) {
			return ahead[n - 1];
		},
	};
}

const prose: MathStreamState = {};

test("a mid-line $$ is plain text even when a later line contains $$", () => {
	const value = stream("Cost is $$5 or more.", "Cost is ".length, ["", "- item", "Later $$ in it."]);
	assert.equal(dollarPairKind(value), "plain");
});

test("$$ at the end of a line does not take the following paragraph", () => {
	const value = stream("hello $$", "hello ".length, ["world", "$$"]);
	assert.equal(dollarPairKind(value), "plain");
});

test("an unclosed $$ on its own line stays plain", () => {
	assert.equal(dollarPairKind(stream("$$", 0, ["E=mc^2", "", "prose"])), "plain");
});

test("an empty block $$ / $$ stays plain", () => {
	assert.equal(dollarPairKind(stream("$$", 0, ["$$"])), "plain");
	assert.equal(dollarPairKind(stream("$$  $$", 0)), "plain");
});

test("a closed display block with a body is display math", () => {
	assert.equal(dollarPairKind(stream("$$", 0, ["E=mc^2", "$$"])), "display");
	assert.equal(dollarPairKind(stream("$$", 0, ["", "E=mc^2", "$$"])), "display");
});

test("same-line $$formula$$ is display math", () => {
	assert.equal(dollarPairKind(stream("$$E=mc^2$$", 0)), "display");
	assert.equal(dollarPairKind(stream("see $$E=mc^2$$.", 4)), "display");
});

test("$$ at the start of a line closes before a blank line", () => {
	assert.equal(dollarPairKind(stream("$$ E=mc^2", 0, ["$$"])), "display");
	assert.equal(dollarPairKind(stream("$$ E=mc^2", 0, ["", "$$"])), "plain");
});

test("a single dollar is left to the original tokenizer", () => {
	assert.equal(dollarPairKind(stream("$x$", 0)), null);
});

test("applyGuard consumes an empty pair and does not call the original", () => {
	const value = stream("hello $$ world", "hello ".length);
	let called = false;
	const original: TokenFn = () => {
		called = true;
		return "math";
	};
	const style = applyGuard(original, value, prose);
	assert.equal(called, false);
	assert.equal(style, null);
	assert.equal(value.pos, "hello $$".length);
});

test("applyGuard leaves a real display region to the original tokenizer", () => {
	const value = stream("$$E=mc^2$$", 0);
	const original: TokenFn = (s) => {
		s.pos = s.string.length;
		return "math";
	};
	assert.equal(applyGuard(original, value, prose), "math");
	assert.equal(value.pos, value.string.length);
});

function openedLines(lines: string[]): number[] {
	const opened: number[] = [];
	const state: MathStreamState = {};
	for (let i = 0; i < lines.length; i++) {
		const line = lines[i] ?? "";
		if (line.trim() === "") {
			noteBlankLine(state);
			continue;
		}
		const original: TokenFn = (value, mode) => {
			if (!mode.inMathBlock && value.string.slice(value.pos, value.pos + 2) === "$$") {
				opened.push(i);
				mode.inMathBlock = true;
			}
			value.pos = value.string.length;
			return "math";
		};
		applyGuard(original, stream(line, 0, lines.slice(i + 1)), state);
	}
	return opened;
}

test("the closer of an empty pair does not typeset the text before the next formula", () => {
	assert.deepEqual(openedLines(["$$", "$$", "Afterward.", "$$", "E=mc^2", "$$"]), [3]);
	assert.deepEqual(openedLines(["$$", "", "$$", "Afterward.", "$$", "E=mc^2", "$$"]), [4]);
});

test("a copied parse state still keeps the empty closer as text", () => {
	const lines = ["$$", "", "$$", "Afterward.", "$$", "E=mc^2", "$$"];
	const opened: number[] = [];
	const state: MathStreamState = {};
	const openAt = (index: number): TokenFn => (value, mode) => {
		if (!mode.inMathBlock && value.string.slice(value.pos, value.pos + 2) === "$$") {
			opened.push(index);
			mode.inMathBlock = true;
		}
		value.pos = value.string.length;
		return "math";
	};
	applyGuard(openAt(0), stream(lines[0] ?? "", 0, lines.slice(1)), state);
	const resumed: MathStreamState = {};
	carryEmptyClose(state, resumed);
	noteBlankLine(resumed);
	for (let i = 2; i < lines.length; i++) {
		applyGuard(openAt(i), stream(lines[i] ?? "", 0, lines.slice(i + 1)), resumed);
	}
	assert.deepEqual(opened, [4]);
});

test("a closed display block still opens", () => {
	assert.deepEqual(openedLines(["$$", "E=mc^2", "$$"]), [0]);
});

test("applyGuard does not rewrite $$ inside code or an open math block", () => {
	const value = stream("$$", 0, ["later", "$$"]);
	let called = false;
	const original: TokenFn = () => {
		called = true;
		return "code";
	};
	assert.equal(applyGuard(original, value, {code: -1}), "code");
	assert.equal(applyGuard(original, stream("$$", 0), {inMathBlock: true}), "code");
	assert.equal(called, true);
	assert.equal(value.pos, 0);
});
