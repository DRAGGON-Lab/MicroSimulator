// The outline of a model: its parts, of which one is open on the model's
// page, with the strains a person adds and orders.

import {
  ArrowDown,
  ArrowUp,
  Box,
  Calculator,
  CircleAlert,
  Cog,
  FlaskConical,
  Info,
  Plus,
  Tags,
} from "lucide-react";
import type { ReactNode } from "react";

import type { Controller } from "../app/controller.ts";
import { formatCount } from "../app/format.ts";
import { modelOf, type OpenDocument } from "../document/document.ts";
import { cx, IconButton } from "@microsimulator/ui";
import { freshName } from "./editor.tsx";
import { issuesOf, shownPart, type Part } from "./parts.ts";

function OutlineItem({
  icon,
  label,
  issues,
  selected,
  onSelect,
  trailing,
}: {
  // Left out for a row that stands under a group, which is set in instead.
  icon?: ReactNode;
  label: string;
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
        className={cx(
          "flex h-8 min-w-0 flex-1 items-center gap-2.5 rounded-control pr-2 text-left outline-none focus-visible:outline-2 focus-visible:outline-accent",
          icon === undefined ? "pl-3" : "pl-2.5",
        )}
      >
        {icon === undefined ? null : (
          <span
            className={cx(
              "shrink-0 [&>svg]:size-4",
              selected ? "text-accent" : "text-quiet",
            )}
          >
            {icon}
          </span>
        )}
        <span
          className={cx("min-w-0 flex-1 truncate", selected && "font-medium")}
        >
          {label}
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

// The name of a kind of thing the model states, over the parts of that
// kind.
function Subtitle({ children }: { children: string }) {
  return (
    <h3 className="mb-0.5 px-2.5 text-[11.5px] font-medium text-quiet">
      {children}
    </h3>
  );
}

export function ModelOutline({
  app,
  part,
  onPart,
}: {
  app: Controller;
  // The part the model's page shows, or null when the page is not seen.
  part: Part | null;
  // Opens a part on the model's page.
  onPart: (part: Part) => void;
}) {
  const open = app.open as OpenDocument;
  const strains = modelOf(open.document).spec?.strains ?? [];
  const shown = part === null ? null : shownPart(open, part);
  const is = (other: Part) =>
    shown !== null &&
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
    onPart({ kind: "strain", index: strains.length });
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
    onPart({ kind: "strain", index: index + by });
  };

  return (
    <nav
      aria-label="The parts of the model"
      className="flex flex-col gap-3.5 px-2.5 pt-4 pb-3 text-ink"
    >
      <h2 className="-mb-2 px-2.5 text-[12px] font-semibold text-muted">
        Model
      </h2>
      <div className="flex flex-col gap-px">
        <OutlineItem
          icon={<Info />}
          label="About"
          issues={issuesOf(open, { kind: "about" }).length}
          selected={is({ kind: "about" })}
          onSelect={() => onPart({ kind: "about" })}
        />
      </div>

      {/* The strains are a group: its name, and under it each strain along
          a line that ties them to it. */}
      <div>
        <Subtitle>Cells</Subtitle>
        <div className="flex h-8 items-center gap-2.5 pr-1 pl-2.5">
          <FlaskConical className="size-4 shrink-0 text-quiet" />
          <span className="min-w-0 flex-1 truncate">Strains</span>
          <IconButton label="Add a strain" size="sm" onClick={addStrain}>
            <Plus />
          </IconButton>
        </div>
        <div className="ml-[17px] flex flex-col gap-px border-l border-line pl-2">
          {strains.length === 0 ? (
            <p className="py-1.5 pr-2 pl-3 text-quiet">None yet.</p>
          ) : null}
          {strains.map((strain, index) => (
            <OutlineItem
              key={index}
              label={strain.name === "" ? "No name" : strain.name}
              issues={issuesOf(open, { kind: "strain", index }).length}
              selected={is({ kind: "strain", index })}
              onSelect={() => onPart({ kind: "strain", index })}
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
        <OutlineItem
          icon={<Tags />}
          label="Names"
          issues={0}
          selected={is({ kind: "channels" })}
          onSelect={() => onPart({ kind: "channels" })}
        />
      </div>

      <div className="flex flex-col gap-px">
        <Subtitle>World</Subtitle>
        <OutlineItem
          icon={<Box />}
          label="Environment"
          issues={issuesOf(open, { kind: "environment" }).length}
          selected={is({ kind: "environment" })}
          onSelect={() => onPart({ kind: "environment" })}
        />
        <OutlineItem
          icon={<Cog />}
          label="Mechanics"
          issues={issuesOf(open, { kind: "mechanics" }).length}
          selected={is({ kind: "mechanics" })}
          onSelect={() => onPart({ kind: "mechanics" })}
        />
      </div>

      <div className="flex flex-col gap-px">
        <Subtitle>Solver</Subtitle>
        <OutlineItem
          icon={<Calculator />}
          label="Numerics"
          issues={issuesOf(open, { kind: "numerics" }).length}
          selected={is({ kind: "numerics" })}
          onSelect={() => onPart({ kind: "numerics" })}
        />
      </div>
    </nav>
  );
}
