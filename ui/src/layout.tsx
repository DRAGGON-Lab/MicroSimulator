// What a screen is laid out with: panels and their sections, lists of
// properties, large numbers, rows, and a color ramp.

import { Collapsible as BaseCollapsible } from "@base-ui/react/collapsible";
import { ChevronRight } from "lucide-react";
import type { ReactNode } from "react";

import { cx } from "./cx.ts";

// A hairline between two things.
export function Separator({ vertical = false }: { vertical?: boolean }) {
  return (
    <div
      role="separator"
      aria-orientation={vertical ? "vertical" : "horizontal"}
      className={cx("shrink-0 bg-line", vertical ? "h-4 w-px" : "h-px w-full")}
    />
  );
}

// A part of a panel, under a heading, that folds away.
export function PanelSection({
  title,
  count,
  action,
  children,
  defaultOpen = true,
}: {
  title: string;
  // How many things the section holds, said beside its title.
  count?: number;
  // A control at the heading's end, such as one that adds to the section.
  action?: ReactNode;
  children: ReactNode;
  defaultOpen?: boolean;
}) {
  return (
    <BaseCollapsible.Root
      defaultOpen={defaultOpen}
      className="border-b border-line last:border-b-0"
    >
      <div className="flex h-10 items-center gap-1 pr-3 pl-2">
        <BaseCollapsible.Trigger className="group flex h-7 min-w-0 flex-1 items-center gap-1 rounded-control px-2 text-left outline-none hover:bg-hover focus-visible:outline-2 focus-visible:outline-accent">
          <ChevronRight className="size-3.5 shrink-0 text-quiet transition-transform duration-150 ease-out-strong group-data-[panel-open]:rotate-90" />
          <span className="truncate text-[13px] font-semibold">{title}</span>
          {count === undefined ? null : (
            <span className="text-quiet">{count}</span>
          )}
        </BaseCollapsible.Trigger>
        {action}
      </div>
      <BaseCollapsible.Panel className="h-[var(--collapsible-panel-height)] overflow-hidden transition-[height] duration-200 ease-out-strong data-[ending-style]:h-0 data-[starting-style]:h-0">
        <div className="flex flex-col gap-2.5 px-4 pt-0.5 pb-4">{children}</div>
      </BaseCollapsible.Panel>
    </BaseCollapsible.Root>
  );
}

// Names and their values, read down a column.
export function PropertyList({
  rows,
  mono = false,
}: {
  rows: ReadonlyArray<readonly [name: string, value: ReactNode]>;
  mono?: boolean;
}) {
  return (
    <dl className="grid grid-cols-[minmax(0,2fr)_minmax(0,3fr)] gap-x-3 gap-y-1.5">
      {rows.map(([name, value]) => (
        <div key={name} className="contents">
          <dt className="truncate text-muted">{name}</dt>
          <dd
            className={cx(
              "min-w-0 truncate",
              mono && "font-mono text-[12.5px]",
            )}
            data-selectable
          >
            {value}
          </dd>
        </div>
      ))}
    </dl>
  );
}

/**
 * One number a person watches, set large in the display face, with what it
 * counts beneath.
 */
export function Stat({
  label,
  value,
  onStage = false,
}: {
  label: string;
  value: string;
  onStage?: boolean;
}) {
  return (
    <div className="min-w-0">
      <div
        className={cx(
          "font-display text-[22px] leading-none font-semibold tracking-[-0.01em] tabular-nums",
          onStage ? "text-stage-ink" : "text-ink",
        )}
      >
        {value}
      </div>
      <div
        className={cx(
          "mt-1 text-[11.5px]",
          onStage ? "text-stage-muted" : "text-muted",
        )}
      >
        {label}
      </div>
    </div>
  );
}

// The colors a scalar is drawn in, and the values at their ends.
export function ColorRamp({
  label,
  minimum,
  maximum,
  ramp = "level",
}: {
  label: string;
  minimum: string;
  maximum: string;
  // The colors of a scalar's level, or of how far a flow has changed.
  ramp?: "level" | "change";
}) {
  return (
    <div>
      <div
        role="img"
        aria-label={`${label}: ${minimum} to ${maximum}`}
        className={
          ramp === "change"
            ? "h-1.5 rounded-pill bg-[image:var(--ms-ramp-change)]"
            : "h-1.5 rounded-pill bg-[image:var(--ms-ramp)]"
        }
      />
      <div className="mt-1 flex justify-between text-[11.5px] text-quiet">
        <span>{minimum}</span>
        <span>{maximum}</span>
      </div>
    </div>
  );
}

// One thing in a list that a person may open.
export function ListRow({
  title,
  description,
  leading,
  trailing,
  onClick,
  selected = false,
}: {
  title: string;
  description?: ReactNode;
  leading?: ReactNode;
  trailing?: ReactNode;
  onClick: () => void;
  selected?: boolean;
}) {
  return (
    <button
      type="button"
      onClick={onClick}
      aria-current={selected || undefined}
      className={cx(
        "group flex w-full items-center gap-3 rounded-panel px-3 py-2.5 text-left outline-none",
        "transition-colors duration-150 hover:bg-hover active:bg-pressed",
        "focus-visible:outline-2 focus-visible:outline-accent",
        selected && "bg-accent-soft",
      )}
    >
      {leading}
      <span className="min-w-0 flex-1">
        <span className="block truncate font-medium">{title}</span>
        {description === undefined ? null : (
          <span className="block truncate text-[12px] text-muted">
            {description}
          </span>
        )}
      </span>
      {trailing}
      <ChevronRight className="size-3.5 shrink-0 text-quiet opacity-0 transition-[opacity,transform] duration-150 group-hover:translate-x-0.5 group-hover:opacity-100" />
    </button>
  );
}
