// The Model view: the composer. An outline of the model's parts on the left,
// and the part that is open beside it.

import {
  ArrowDown,
  ArrowUp,
  Box,
  CircleAlert,
  FlaskConical,
  Info,
  Plus,
  Redo2,
  SlidersHorizontal,
  Tags,
  Undo2,
  Waves,
} from "lucide-react";
import { useCallback, useMemo, useState, type ReactNode } from "react";

import type { Controller } from "../app/controller.ts";
import { DocumentHeading } from "../app/shell/DocumentHeading.tsx";
import { deviceNames, formatCount, titleCase } from "../app/format.ts";
import {
  issuesAt,
  modelOf,
  type OpenDocument,
  type Path,
} from "../document/document.ts";
import { Banner, Button, cx, IconButton } from "../ui/index.ts";
import { EditorProvider, freshName, type Editor } from "./editor.tsx";
import { AboutPage } from "./sections/About.tsx";
import { ChannelsPage } from "./sections/Channels.tsx";
import { EnvironmentPage } from "./sections/Environment.tsx";
import { MechanicsPage, NumericsPage } from "./sections/Physics.tsx";
import { StrainPage } from "./sections/Strain.tsx";

type Part =
  | { kind: "about" | "channels" | "environment" | "mechanics" | "numerics" }
  | { kind: "strain"; index: number };

// The members of the model that each part of the outline holds.
function pathsOf(part: Part): Path[] {
  switch (part.kind) {
    case "about":
      return [
        ["metadata"],
        ["spec", "title"],
        ["spec", "description"],
        ["spec", "units"],
        ["spec", "about"],
        ["spec", "references"],
        ["spec", "extensionsRequired"],
      ];
    case "channels":
      return [];
    case "environment":
      return [["spec", "environment"]];
    case "mechanics":
      return [
        ["spec", "mechanics"],
        ["spec", "flowFeedback"],
        ["spec", "numerics", "flow", "resolveInterval"],
      ];
    case "numerics":
      return [
        ["spec", "numerics"],
        ["spec", "degradation"],
      ];
    case "strain":
      return [["spec", "strains", part.index]];
  }
}

function issuesOf(open: OpenDocument, part: Part) {
  return pathsOf(part).flatMap((path) => issuesAt(open, path));
}

function OutlineItem({
  icon,
  label,
  detail,
  issues,
  selected,
  onSelect,
  trailing,
}: {
  icon: ReactNode;
  label: string;
  detail?: string | undefined;
  issues: number;
  selected: boolean;
  onSelect: () => void;
  trailing?: ReactNode;
}) {
  return (
    <div
      className={cx(
        "group flex items-center rounded-control pr-1 transition-colors duration-150",
        selected ? "bg-accent-soft" : "hover:bg-hover",
      )}
    >
      <button
        type="button"
        onClick={onSelect}
        aria-current={selected ? "page" : undefined}
        className="flex min-w-0 flex-1 items-center gap-2.5 rounded-control px-2.5 py-1.5 text-left outline-none focus-visible:outline-2 focus-visible:outline-accent"
      >
        <span
          className={cx(
            "shrink-0 [&>svg]:size-4",
            selected ? "text-accent" : "text-quiet",
          )}
        >
          {icon}
        </span>
        <span className="min-w-0 flex-1">
          <span className={cx("block truncate", selected && "font-medium")}>
            {label}
          </span>
          {detail === undefined ? null : (
            <span className="block truncate text-[11.5px] text-quiet">
              {detail}
            </span>
          )}
        </span>
        {issues === 0 ? null : (
          <span
            className="flex items-center gap-1 text-[11.5px] text-danger"
            aria-label={formatCount(issues, "issue", "issues")}
          >
            <CircleAlert className="size-3.5" />
            {issues}
          </span>
        )}
      </button>
      {trailing}
    </div>
  );
}

export function ModelView({ app }: { app: Controller }) {
  const open = app.open as OpenDocument;
  const [part, setPart] = useState<Part>({ kind: "about" });
  // The issues that a field on the page shows beside itself.
  const [claimed, setClaimed] = useState<ReadonlySet<string>>(new Set());
  const claim = useCallback((at: string) => {
    setClaimed((held) => new Set(held).add(at));
    return () =>
      setClaimed((held) => {
        const next = new Set(held);
        next.delete(at);
        return next;
      });
  }, []);
  const editor = useMemo<Editor>(
    () => ({ open, set: app.set, update: app.update, claim }),
    [open, app.set, app.update, claim],
  );
  const strains = modelOf(open.document).spec?.strains ?? [];
  const spec = open.effective.spec ?? {};
  const shown: Part =
    part.kind === "strain" && part.index >= strains.length
      ? { kind: "about" }
      : part;
  const is = (other: Part) =>
    other.kind === shown.kind &&
    (other.kind !== "strain" ||
      (shown.kind === "strain" && other.index === shown.index));

  const addStrain = () => {
    const name = freshName(
      "strain",
      strains.map((strain) => strain.name),
    );
    app.update((model) => {
      model.spec ??= {};
      (model.spec.strains ??= []).push({ name, growth: 0.5, founders: [] });
    });
    setPart({ kind: "strain", index: strains.length });
  };
  const moveStrain = (index: number, by: -1 | 1) => {
    app.update((model) => {
      const held = model.spec?.strains;
      const to = index + by;
      if (held === undefined || to < 0 || to >= held.length) {
        return;
      }
      [held[index], held[to]] = [held[to]!, held[index]!];
    });
    setPart({ kind: "strain", index: index + by });
  };
  const removeStrain = (index: number) => {
    app.update((model) => {
      model.spec?.strains?.splice(index, 1);
    });
    setPart({ kind: "about" });
  };

  // What is wrong with the model as a whole is said on every page, and what
  // is wrong on this page is said at its top unless a field says it.
  const everywhere = open.issues.filter((issue) =>
    /^\$(\.spec\.model)?(\.spec)?$/.test(issue.path),
  );
  const unclaimed = [
    ...new Set([...everywhere, ...issuesOf(open, shown)]),
  ].filter((issue) => !claimed.has(issue.path));

  return (
    <EditorProvider value={editor}>
      <div className="grid h-full min-h-0 grid-cols-[15.5rem_minmax(0,1fr)]">
        <nav
          aria-label="The parts of the model"
          className="flex min-h-0 flex-col gap-5 overflow-y-auto border-r border-line bg-surface px-2.5 py-4"
        >
          <div className="-mx-2.5 -mt-4">
            <DocumentHeading app={app} />
          </div>
          <div>
            <h2 className="mb-1 px-2.5 text-[12px] font-medium text-quiet">
              Model
            </h2>
            <div className="flex flex-col gap-0.5">
              <OutlineItem
                icon={<Info />}
                label="About"
                detail={titleCase(spec.title ?? "Untitled")}
                issues={issuesOf(open, { kind: "about" }).length}
                selected={is({ kind: "about" })}
                onSelect={() => setPart({ kind: "about" })}
              />
            </div>
          </div>
          <div>
            <div className="mb-1 flex items-center justify-between pr-1 pl-2.5">
              <h2 className="text-[12px] font-medium text-quiet">Strains</h2>
              <IconButton label="Add a strain" size="sm" onClick={addStrain}>
                <Plus />
              </IconButton>
            </div>
            <div className="flex flex-col gap-0.5">
              {strains.length === 0 ? (
                <p className="px-2.5 py-1 text-quiet">None yet.</p>
              ) : null}
              {strains.map((strain, index) => (
                <OutlineItem
                  key={index}
                  icon={<FlaskConical />}
                  label={strain.name === "" ? "No name" : strain.name}
                  detail={formatCount(
                    strain.founders?.length ?? 0,
                    "founder",
                    "founders",
                  )}
                  issues={issuesOf(open, { kind: "strain", index }).length}
                  selected={is({ kind: "strain", index })}
                  onSelect={() => setPart({ kind: "strain", index })}
                  trailing={
                    strains.length < 2 ? null : (
                      <span className="flex opacity-0 transition-opacity group-focus-within:opacity-100 group-hover:opacity-100">
                        <IconButton
                          label={`Move ${strain.name} up`}
                          size="sm"
                          disabled={index === 0}
                          onClick={() => moveStrain(index, -1)}
                        >
                          <ArrowUp />
                        </IconButton>
                        <IconButton
                          label={`Move ${strain.name} down`}
                          size="sm"
                          disabled={index === strains.length - 1}
                          onClick={() => moveStrain(index, 1)}
                        >
                          <ArrowDown />
                        </IconButton>
                      </span>
                    )
                  }
                />
              ))}
            </div>
          </div>
          <div>
            <h2 className="mb-1 px-2.5 text-[12px] font-medium text-quiet">
              World
            </h2>
            <div className="flex flex-col gap-0.5">
              <OutlineItem
                icon={<Box />}
                label="Environment"
                detail={[
                  deviceNames[spec.environment?.device?.type ?? "Chamber"],
                  formatCount(
                    spec.environment?.media?.length ?? 0,
                    "signal",
                    "signals",
                  ),
                ].join(", ")}
                issues={issuesOf(open, { kind: "environment" }).length}
                selected={is({ kind: "environment" })}
                onSelect={() => setPart({ kind: "environment" })}
              />
              <OutlineItem
                icon={<Tags />}
                label="Names"
                detail={`${formatCount(open.symbols.signals.length, "signal", "signals")}, ${open.symbols.species.length} species`}
                issues={0}
                selected={is({ kind: "channels" })}
                onSelect={() => setPart({ kind: "channels" })}
              />
              <OutlineItem
                icon={<Waves />}
                label="Mechanics"
                detail={spec.mechanics?.enabled === false ? "Off" : "On"}
                issues={issuesOf(open, { kind: "mechanics" }).length}
                selected={is({ kind: "mechanics" })}
                onSelect={() => setPart({ kind: "mechanics" })}
              />
              <OutlineItem
                icon={<SlidersHorizontal />}
                label="Numerics"
                detail={
                  spec.numerics?.timeStep === undefined
                    ? "No time step"
                    : `Time step ${spec.numerics.timeStep}`
                }
                issues={issuesOf(open, { kind: "numerics" }).length}
                selected={is({ kind: "numerics" })}
                onSelect={() => setPart({ kind: "numerics" })}
              />
            </div>
          </div>
          <div className="sticky bottom-0 -mx-2.5 mt-auto -mb-4 flex gap-1 border-t border-line bg-surface px-2.5 py-2">
            <Button
              size="sm"
              variant="ghost"
              className="flex-1"
              disabled={!app.canUndo}
              onClick={app.undo}
            >
              <Undo2 /> Undo
            </Button>
            <Button
              size="sm"
              variant="ghost"
              className="flex-1"
              disabled={!app.canRedo}
              onClick={app.redo}
            >
              <Redo2 /> Redo
            </Button>
          </div>
        </nav>

        <div className="min-h-0 overflow-y-auto">
          {unclaimed.length === 0 ? null : (
            <div className="mx-auto flex max-w-[46rem] flex-col gap-2 px-10 pt-6">
              {unclaimed.map((issue) => (
                <Banner
                  key={`${issue.path} ${issue.message}`}
                  tone="danger"
                  title={issue.message}
                >
                  <span className="font-mono text-[12px]">{issue.path}</span>
                </Banner>
              ))}
            </div>
          )}
          {shown.kind === "about" ? <AboutPage /> : null}
          {shown.kind === "strain" ? (
            <StrainPage
              key={shown.index}
              index={shown.index}
              onRemove={() => removeStrain(shown.index)}
            />
          ) : null}
          {shown.kind === "channels" ? <ChannelsPage /> : null}
          {shown.kind === "environment" ? <EnvironmentPage /> : null}
          {shown.kind === "mechanics" ? <MechanicsPage /> : null}
          {shown.kind === "numerics" ? <NumericsPage /> : null}
        </div>
      </div>
    </EditorProvider>
  );
}
