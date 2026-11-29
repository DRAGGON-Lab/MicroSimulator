// What the parts of a document's workspace share: the document's
// controller, what the stage shows and has had picked on it, and what the
// dock holds.

import { createContext, useContext, type RefObject } from "react";

import type { Controller } from "../app/controller.ts";
import type { Part } from "../model/parts.ts";
import type { Legends, StageHandle } from "../run/Stage.tsx";
import type { SceneCell } from "../viewer/scene.ts";
import type { PanelId } from "./dock.ts";

export interface Workspace {
  app: Controller;
  // The colors and ranges the stage last drew with, for the legends.
  legends: Legends | null;
  onLegends: (legends: Legends) => void;
  // The cell a person clicked on the stage.
  cell: SceneCell | null;
  select: (cell: SceneCell | null) => void;
  stage: RefObject<StageHandle | null>;
  // The part of the model that its page shows.
  part: Part;
  // Shows a part of the model, and brings its page forward.
  openPart: (part: Part) => void;
  // The panels that are open in the dock.
  shown: ReadonlySet<PanelId>;
  // The panels that are in front in their groups, and so are seen.
  front: ReadonlySet<PanelId>;
  // Brings a panel forward, opening it when it has been closed.
  showPanel: (panel: PanelId) => void;
  // Whether the panels at the dock's side are hidden, and the switch.
  sidesHidden: boolean;
  toggleSides: () => void;
  // Whether the sidebar is folded away, and the switch.
  sidebarFolded: boolean;
  toggleSidebar: () => void;
}

export const WorkspaceContext = createContext<Workspace | null>(null);

export function useWorkspace(): Workspace {
  const workspace = useContext(WorkspaceContext);
  if (workspace === null) {
    throw new Error("A part of the workspace is drawn outside one");
  }
  return workspace;
}
