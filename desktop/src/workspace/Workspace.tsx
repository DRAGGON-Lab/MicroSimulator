// A document's workspace: a sidebar of what is open, beside a dock in which
// the run, the model's page and the run's panels are set side by side,
// stacked as tabs, and sized against each other.

import {
  DockviewReact,
  type DockviewApi,
  type DockviewReadyEvent,
  type DockviewTheme,
  type IDockviewHeaderActionsProps,
  type IDockviewPanelHeaderProps,
} from "dockview-react";
import "dockview-react/dist/styles/dockview.css";
import {
  Check,
  LayoutGrid,
  PanelLeftOpen,
  PanelRightClose,
  PanelRightOpen,
  X,
} from "lucide-react";
import {
  useCallback,
  useEffect,
  useMemo,
  useRef,
  useState,
  type PointerEvent,
} from "react";

import type { Controller } from "../app/controller.ts";
import type { Part } from "../model/parts.ts";
import type { Legends, StageHandle } from "../run/Stage.tsx";
import { cx, IconButton, Menu } from "@microsimulator/ui";
import type { SceneCell } from "../viewer/scene.ts";
import {
  useWorkspace,
  WorkspaceContext,
  type Workspace as Shared,
} from "./context.ts";
import "./dock.css";
import {
  arrange,
  close,
  hideSides,
  holdsMiddle,
  panelTitles,
  show,
  showSides,
  sideIds,
  type PanelId,
} from "./dock.ts";
import { panelIcons, panels } from "./panels.tsx";
import { Sidebar } from "./Sidebar.tsx";

const theme: DockviewTheme = {
  name: "microsimulator",
  className: "dockview-theme-microsimulator",
};

// A panel's tab: its icon, its name, and a button that closes it.
function Tab({ api, containerApi }: IDockviewPanelHeaderProps) {
  const [title, setTitle] = useState(api.title);
  useEffect(() => {
    const watching = api.onDidTitleChange((event) => setTitle(event.title));
    return () => watching.dispose();
  }, [api]);
  const id = api.id as PanelId;
  return (
    <span className="dock-tab">
      {panelIcons[id]}
      {title}
      {id === "floor" ? null : (
        <button
          type="button"
          aria-label={`Close ${title}`}
          className="dock-tab-close"
          // The press closes the tab, and is no start of a drag.
          onPointerDown={(event) => event.stopPropagation()}
          onClick={(event) => {
            event.stopPropagation();
            close(containerApi, id);
          }}
        >
          <X />
        </button>
      )}
    </span>
  );
}

// The start of the middle's tab bar brings the sidebar back when it is
// folded away.
function PrefixActions({ panels: held }: IDockviewHeaderActionsProps) {
  const { sidebarFolded, toggleSidebar } = useWorkspace();
  return sidebarFolded && holdsMiddle(held) ? (
    <div className="flex h-full items-center pl-1.5">
      <IconButton
        label="Show the sidebar"
        size="sm"
        tooltipSide="bottom"
        onClick={toggleSidebar}
      >
        <PanelLeftOpen />
      </IconButton>
    </div>
  ) : null;
}

// The end of a group's tab bar. The middle's has the switch that hides and
// shows the side; a side's has the menu that opens the panels of the side,
// which the middle's has too when every one of them is closed.
function HeaderActions({ panels: held }: IDockviewHeaderActionsProps) {
  const { shown, showPanel, sidesHidden, toggleSides } = useWorkspace();
  const middle = holdsMiddle(held);
  const anySide = sideIds.some((id) => shown.has(id));
  return (
    <div className="flex h-full items-center gap-0.5 px-1.5">
      {middle && anySide ? null : (
        <Menu
          align="end"
          trigger={
            <IconButton label="Panels" size="sm" tooltipSide="bottom">
              <LayoutGrid />
            </IconButton>
          }
          items={sideIds.map((id) => ({
            label: panelTitles[id],
            icon: shown.has(id) ? <Check /> : <span />,
            onSelect: () => showPanel(id),
          }))}
        />
      )}
      {middle && anySide ? (
        <IconButton
          label={sidesHidden ? "Show the side panels" : "Hide the side panels"}
          size="sm"
          tooltipSide="bottom"
          onClick={toggleSides}
        >
          {sidesHidden ? <PanelRightOpen /> : <PanelRightClose />}
        </IconButton>
      ) : null}
    </div>
  );
}

export function Workspace({ app }: { app: Controller }) {
  const [cell, setCell] = useState<SceneCell | null>(null);
  const [legends, setLegends] = useState<Legends | null>(null);
  const stage = useRef<StageHandle | null>(null);
  const dock = useRef<DockviewApi | null>(null);
  const onLegends = useCallback((next: Legends) => setLegends(next), []);

  // The panels that are open, and those in front, for the menus that open
  // the rest and for the sidebar's marks.
  const [shown, setShown] = useState<ReadonlySet<PanelId>>(new Set());
  const [front, setFront] = useState<ReadonlySet<PanelId>>(new Set());
  // The groups at the side that are hidden, to be shown again as they were.
  const hidden = useRef<string[]>([]);
  const [sidesHidden, setSidesHidden] = useState(false);
  const revealSides = useCallback(() => {
    if (dock.current !== null) {
      showSides(dock.current, hidden.current);
    }
    hidden.current = [];
    setSidesHidden(false);
  }, []);
  const toggleSides = useCallback(() => {
    if (hidden.current.length > 0) {
      revealSides();
    } else if (dock.current !== null) {
      hidden.current = hideSides(dock.current);
      setSidesHidden(hidden.current.length > 0);
    }
  }, [revealSides]);
  const showPanel = useCallback(
    (id: PanelId) => {
      if (dock.current === null) {
        return;
      }
      // A panel of the side is not opened into a side that is hidden.
      if ((sideIds as readonly string[]).includes(id)) {
        revealSides();
      }
      show(dock.current, id);
    },
    [revealSides],
  );

  // A cell that is clicked is what a person wants to read.
  const select = useCallback(
    (next: SceneCell | null) => {
      setCell(next);
      if (next !== null) {
        showPanel("cell");
      }
    },
    [showPanel],
  );

  const [part, setPart] = useState<Part>({ kind: "about" });
  const openPart = useCallback(
    (next: Part) => {
      setPart(next);
      showPanel("page");
    },
    [showPanel],
  );

  // The sidebar folds away, and is sized by its edge.
  const [sidebarFolded, setSidebarFolded] = useState(false);
  const [sidebarWidth, setSidebarWidth] = useState(236);
  const [sizing, setSizing] = useState(false);
  const toggleSidebar = useCallback(
    () => setSidebarFolded((folded) => !folded),
    [],
  );
  const resizeSidebar = (event: PointerEvent<HTMLDivElement>) => {
    const from = event.clientX;
    const width = sidebarWidth;
    const move = (moved: globalThis.PointerEvent) =>
      setSidebarWidth(
        Math.min(Math.max(width + moved.clientX - from, 190), 420),
      );
    const stop = () => {
      setSizing(false);
      window.removeEventListener("pointermove", move);
      window.removeEventListener("pointerup", stop);
    };
    // The column follows the pointer at once while it is dragged.
    setSizing(true);
    window.addEventListener("pointermove", move);
    window.addEventListener("pointerup", stop);
    event.preventDefault();
  };

  const shared = useMemo<Shared>(
    () => ({
      app,
      legends,
      onLegends,
      cell,
      select,
      stage,
      part,
      openPart,
      shown,
      front,
      showPanel,
      sidesHidden,
      toggleSides,
      sidebarFolded,
      toggleSidebar,
    }),
    [
      app,
      legends,
      onLegends,
      cell,
      select,
      part,
      openPart,
      shown,
      front,
      showPanel,
      sidesHidden,
      toggleSides,
      sidebarFolded,
      toggleSidebar,
    ],
  );

  const onReady = useCallback((event: DockviewReadyEvent) => {
    const api = event.api;
    dock.current = api;
    const note = () => {
      setShown(new Set(api.panels.map((panel) => panel.id as PanelId)));
      setFront(
        new Set(
          api.groups.flatMap((group) =>
            group.activePanel === undefined
              ? []
              : [group.activePanel.id as PanelId],
          ),
        ),
      );
    };
    api.onDidAddPanel(note);
    api.onDidRemovePanel(note);
    api.onDidActivePanelChange(note);
    api.onDidLayoutChange(note);
    arrange(api);
  }, []);

  // ⌘B folds the sidebar away and ⌥⌘B hides the side panels, as they do in
  // an editor.
  useEffect(() => {
    const onKey = (event: KeyboardEvent) => {
      if ((event.metaKey || event.ctrlKey) && event.code === "KeyB") {
        event.preventDefault();
        if (event.altKey) {
          toggleSides();
        } else {
          toggleSidebar();
        }
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [toggleSidebar, toggleSides]);

  return (
    <WorkspaceContext.Provider value={shared}>
      {/* The sidebar folds away by its column closing, so that the dock
          takes the room as it goes. The workspace stacks its parts among
          themselves, so the separator lies over the dock and under whatever
          the window lays over the workspace. */}
      <div
        className={cx(
          "isolate grid size-full min-h-0",
          sizing
            ? ""
            : "transition-[grid-template-columns] duration-200 ease-out-strong motion-reduce:transition-none",
        )}
        style={{
          gridTemplateColumns: sidebarFolded
            ? "0px 0px minmax(0,1fr)"
            : `${sidebarWidth}px 1px minmax(0,1fr)`,
        }}
      >
        <div
          aria-hidden={sidebarFolded ? true : undefined}
          inert={sidebarFolded}
          className={cx(
            "min-h-0 min-w-0 transition-[opacity,translate] duration-200 ease-out-strong",
            sidebarFolded
              ? "pointer-events-none -translate-x-2 opacity-0"
              : "opacity-100",
          )}
        >
          <Sidebar app={app} />
        </div>
        <div
          role="separator"
          aria-orientation="vertical"
          aria-label="Size the sidebar"
          onPointerDown={sidebarFolded ? undefined : resizeSidebar}
          className={cx(
            "relative z-10 bg-line transition-colors duration-150 before:absolute before:inset-y-0 before:-left-1 before:w-2",
            sidebarFolded ? "opacity-0" : "cursor-col-resize hover:bg-accent",
          )}
        />
        {/* The dock stacks its panels among themselves, and under whatever
            the window lays over it: a dialog, a menu, a tooltip. */}
        <div className="isolate min-h-0 min-w-0">
          <DockviewReact
            className="size-full"
            theme={theme}
            components={panels}
            defaultTabComponent={Tab}
            prefixHeaderActionsComponent={PrefixActions}
            rightHeaderActionsComponent={HeaderActions}
            noPanelsOverlay="emptyGroup"
            disableFloatingGroups
            // Tabs are dragged by pointer events, which every webview
            // delivers alike; the browser's own drag and drop differs
            // between them.
            dndStrategy="pointer"
            onReady={onReady}
          />
        </div>
      </div>
    </WorkspaceContext.Provider>
  );
}
