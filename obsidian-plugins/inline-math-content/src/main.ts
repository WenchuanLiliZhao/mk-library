import {MarkdownView, Plugin} from "obsidian";
import {type EditorView} from "@codemirror/view";
import {inlineMathContentExtension, patchEditorView} from "./patch";

export default class InlineMathContentPlugin extends Plugin {
	onload(): void {
		this.registerEditorExtension(inlineMathContentExtension);
		this.app.workspace.onLayoutReady(() => this.patchOpenEditors());
		this.registerEvent(this.app.workspace.on("layout-change", () => this.patchOpenEditors()));
		this.registerEvent(this.app.workspace.on("active-leaf-change", () => this.patchOpenEditors()));
	}

	private patchOpenEditors(): void {
		this.app.workspace.iterateAllLeaves((leaf) => {
			const view = leaf.view;
			if (!(view instanceof MarkdownView)) return;
			const cm = (view.editor as unknown as {cm?: EditorView}).cm;
			if (cm) patchEditorView(cm);
		});
	}
}
