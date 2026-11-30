// The workspace's sidebar: what is open and the file it is kept in, how its
// run stands, and everything of it that opens in the middle.

import {
  CircleAlert,
  CodeXml,
  PanelLeftClose,
  Play,
  Redo2,
  Undo2,
} from "lucide-react";

import type { Controller } from "../app/controller.ts";
import { fileName, formatCount, titleCase } from "../app/format.ts";
import { ModelOutline } from "../model/ModelOutline.tsx";
import { cx, IconButton } from "@microsimulator/ui";
import { useWorkspace } from "./context.ts";

// A backend as a person reads it, by the kind a frame names it with.
const backendNames: Record<string, string> = {
  cpu: "CPU",
  metal: "Metal",
  cuda: "CUDA",
};

// How the document stands: what stops it from running, or what its run is
// doing, with the backend the run is on at the strip's end.
function Status({ app }: { app: Controller }) {
  const issues = app.open?.issues.length ?? 0;
  const kind = app.session?.frame.scene.backend.kind;
  const backend = kind === undefined ? null : (backendNames[kind] ?? kind);
  const state =
    issues > 0
      ? "stopped"
      : app.playing
        ? "running"
        : app.session === null
          ? "idle"
          : "ready";
  return (
    <div className="flex h-8 shrink-0 items-center gap-2 border-b border-line px-3 text-[12px]">
      {state === "stopped" ? (
        <CircleAlert className="size-3.5 shrink-0 text-danger" />
      ) : (
        // A dot that is lit while there is a run, and beats while it plays.
        <span
          aria-hidden
          className={cx(
            "mx-1 size-1.5 shrink-0 rounded-pill",
            state === "idle" ? "bg-quiet" : "bg-live",
            state === "running" && "animate-pulse",
          )}
        />
      )}
      <span
        className={cx(
          "min-w-0 flex-1 truncate font-medium",
          state === "stopped"
            ? "text-danger"
            : state === "idle"
              ? "text-muted"
              : "text-ink",
        )}
      >
        {state === "stopped"
          ? formatCount(issues, "issue", "issues")
          : state === "running"
            ? "Running"
            : state === "ready"
              ? "Ready"
              : "Not started"}
      </span>
      {backend === null ? null : (
        <span className="shrink-0 rounded-[4px] border border-line px-1.5 font-mono text-[10.5px] leading-[1.5] text-muted">
          {backend}
        </span>
      )}
    </div>
  );
}

export function Sidebar({ app }: { app: Controller }) {
  const { part, openPart, showPanel, front, toggleSidebar } = useWorkspace();
  const open = app.open;
  if (open === null) {
    return null;
  }
  return (
    <aside
      aria-label="What is open"
      className="flex h-full min-h-0 min-w-0 flex-col overflow-hidden bg-surface"
    >
      <header className="shrink-0 border-b border-line px-3 pt-2.5 pb-2">
        <div className="flex items-center gap-1">
          <h2 className="min-w-0 flex-1 truncate font-display text-[13.5px] font-semibold tracking-[-0.01em]">
            {titleCase(open.effective.spec?.title ?? "Untitled")}
          </h2>
          <IconButton
            label="Undo"
            size="sm"
            tooltipSide="bottom"
            disabled={!app.canUndo}
            onClick={app.undo}
          >
            <Undo2 />
          </IconButton>
          <IconButton
            label="Redo"
            size="sm"
            tooltipSide="bottom"
            disabled={!app.canRedo}
            onClick={app.redo}
          >
            <Redo2 />
          </IconButton>
          <IconButton
            label="Fold the sidebar away"
            size="sm"
            tooltipSide="bottom"
            onClick={toggleSidebar}
          >
            <PanelLeftClose />
          </IconButton>
        </div>
        <div className="flex min-w-0 items-center gap-2 text-[11.5px] text-quiet">
          {open.path === null ? (
            <span className="truncate">Not saved to a file</span>
          ) : (
            <span className="truncate font-mono">{fileName(open.path)}</span>
          )}
          {open.dirty && open.path !== null ? (
            <span className="shrink-0 text-warning">Edited</span>
          ) : null}
        </div>
      </header>
      <Status app={app} />
      <div className="min-h-0 flex-1 overflow-y-auto">
        <div className="flex flex-col gap-0.5 border-b border-line px-2.5 py-2.5">
          {(
            [
              ["stage", "Run", <Play key="stage" />],
              ["code", "Code", <CodeXml key="code" />],
            ] as const
          ).map(([id, label, icon]) => (
            <button
              key={id}
              type="button"
              onClick={() => showPanel(id)}
              aria-current={front.has(id) ? "page" : undefined}
              className={cx(
                "flex h-8 w-full items-center gap-2.5 rounded-control px-2.5 text-left outline-none transition-colors duration-150 focus-visible:outline-2 focus-visible:outline-accent [&>svg]:size-4",
                front.has(id)
                  ? "bg-accent-soft font-medium [&>svg]:text-accent"
                  : "hover:bg-hover [&>svg]:text-quiet",
              )}
            >
              {icon}
              {label}
            </button>
          ))}
        </div>
        <ModelOutline
          app={app}
          // A part is marked while its page is in front.
          part={front.has("page") ? part : null}
          onPart={openPart}
        />
      </div>
    </aside>
  );
}
