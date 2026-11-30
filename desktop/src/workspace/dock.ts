// How a workspace's dock is arranged. The middle holds the run's stage, the
// model's page and the model as code, and is always there: when the last of them is closed a
// floor takes its place. The panels at its side can each be closed and
// opened again, and can be hidden and shown together.

import type { DockviewApi, IDockviewPanel } from "dockview-react";

export type MiddleId = "stage" | "page" | "code";
export type SideId = "display" | "engine" | "cell";
export type PanelId = MiddleId | SideId | "floor";

export const middleIds: readonly MiddleId[] = ["stage", "page", "code"];
export const sideIds: readonly SideId[] = ["display", "engine", "cell"];

// What each panel is called where it is listed. The model's page is named
// under its tab for the part it shows.
export const panelTitles: Record<PanelId, string> = {
  stage: "Run",
  page: "About",
  code: "Code",
  floor: "MicroSimulator",
  display: "Display",
  engine: "Engine",
  cell: "Cell",
};

const isMiddle = (id: string): boolean =>
  id === "floor" || (middleIds as readonly string[]).includes(id);

// Whether a group of panels is the dock's middle.
export function holdsMiddle(panels: readonly IDockviewPanel[]): boolean {
  return panels.some((panel) => isMiddle(panel.id));
}

// The floor stands only while nothing else is in the middle, and then with
// no tab bar over it.
function settle(api: DockviewApi) {
  const floor = api.getPanel("floor");
  if (floor === undefined) {
    return;
  }
  if (middleIds.some((id) => api.getPanel(id) !== undefined)) {
    floor.group.header.hidden = false;
    floor.api.close();
    return;
  }
  floor.group.header.hidden = floor.group.panels.length === 1;
}

// Brings a panel forward, opening it where its kind belongs when it has
// been closed: beside its own kind as a tab, or at its side of the middle.
export function show(api: DockviewApi, id: PanelId, inactive = false) {
  const held = api.getPanel(id);
  if (held !== undefined) {
    if (!inactive) {
      held.api.setActive();
    }
    return;
  }
  const open = (among: readonly PanelId[]) =>
    among.find((other) => other !== id && api.getPanel(other) !== undefined);
  const middle = open([...middleIds, "floor"]);
  const beside = isMiddle(id) ? middle : open(sideIds);
  const anchor = beside ?? middle;
  const direction = beside !== undefined ? "within" : "right";
  api.addPanel({
    id,
    component: id,
    title: panelTitles[id],
    inactive,
    // The stage keeps its renderer and its camera while another tab is open.
    ...(id === "stage" ? { renderer: "always" as const } : {}),
    ...(anchor === undefined
      ? {}
      : { position: { referencePanel: anchor, direction } }),
    ...(isMiddle(id)
      ? {}
      : {
          minimumWidth: 260,
          ...(direction === "within" ? {} : { initialWidth: 320 }),
        }),
  });
  settle(api);
}

// Closes a panel. The last panel of the middle leaves the floor behind it,
// so that the middle keeps its place.
export function close(api: DockviewApi, id: PanelId) {
  const panel = api.getPanel(id);
  if (panel === undefined || id === "floor") {
    return;
  }
  const last =
    isMiddle(id) &&
    !middleIds.some((other) => other !== id && api.getPanel(other));
  if (last) {
    api.addPanel({
      id: "floor",
      component: "floor",
      title: panelTitles.floor,
      position: { referencePanel: panel, direction: "within" },
    });
  }
  panel.api.close();
  settle(api);
}

// The dock as a person first finds it: the stage alone in the middle, and
// the run's panels at its side. The model's page and its code open when
// they are asked for.
export function arrange(api: DockviewApi) {
  show(api, "stage");
  show(api, "display", true);
  show(api, "engine", true);
  show(api, "cell", true);
  api.getPanel("stage")?.api.setActive();
}

// Hides the groups at the dock's side, and gives the groups it hid. A
// hidden group keeps its panels, its open tab and its size.
export function hideSides(api: DockviewApi): string[] {
  const sides = api.groups.filter(
    (group) =>
      group.api.isVisible &&
      group.panels.length > 0 &&
      !holdsMiddle(group.panels),
  );
  for (const group of sides) {
    group.api.setVisible(false);
  }
  return sides.map((group) => group.id);
}

export function showSides(api: DockviewApi, groups: readonly string[]) {
  for (const id of groups) {
    api.getGroup(id)?.api.setVisible(true);
  }
}
