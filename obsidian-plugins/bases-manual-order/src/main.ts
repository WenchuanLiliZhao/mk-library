import {Plugin} from "obsidian";
import {ManualOrderView, VIEW_TYPE} from "./view";

export default class BasesManualOrderPlugin extends Plugin {
	onload(): void {
		this.registerBasesView(VIEW_TYPE, {
			name: "Manual order",
			icon: "lucide-grip-vertical",
			factory: (controller, containerEl) => new ManualOrderView(controller, containerEl),
			options: () => [
				{
					type: "dropdown",
					key: "rowHeight",
					displayName: "Row height",
					default: "",
					options: {
						"": "Short",
						medium: "Medium",
						tall: "Tall",
						extra: "Extra tall",
					},
				},
			],
		});
	}
}
