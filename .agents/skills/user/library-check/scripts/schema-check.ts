/**
 * Validates Phereclus documents with the editor's checkDoc.
 *
 * Invoked by check.py through the editor's vite-node, with cwd and --root
 * set to $PHERECLUS_EDITOR so the editor's Vite config can load its
 * dependencies (including scss). Paths of body.json / intro.json files are
 * taken from arguments after `--`, or from stdin when no path is given,
 * one path per line.
 *
 * Prints {"results": [{"file", "ok", "error"?}, ...]} on stdout.
 */

import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const editor = process.env.PHERECLUS_EDITOR;
if (!editor) {
  console.error("PHERECLUS_EDITOR is not set");
  process.exit(2);
}

const checkHref = pathToFileURL(`${editor}/src/document/check.ts`).href;
const { checkDoc } = await import(checkHref);

function filePaths(): string[] {
  const args = process.argv.slice(2).filter((arg) => arg !== "--" && !arg.startsWith("-"));
  if (args.length > 0) return args;
  return readFileSync(0, "utf8")
    .split("\n")
    .map((line) => line.trim())
    .filter((line) => line.length > 0);
}

const results: { file: string; ok: boolean; error?: string }[] = [];
for (const file of filePaths()) {
  try {
    const parsed = JSON.parse(readFileSync(file, "utf8")) as { doc?: unknown };
    const doc = parsed && typeof parsed === "object" && parsed.doc && typeof parsed.doc === "object"
      ? parsed.doc
      : parsed;
    const error = checkDoc(doc);
    if (error) results.push({ file, ok: false, error: error.message });
    else results.push({ file, ok: true });
  } catch (caught) {
    const message = caught instanceof Error ? caught.message : String(caught);
    results.push({ file, ok: false, error: message });
  }
}

console.log(JSON.stringify({ results }));
