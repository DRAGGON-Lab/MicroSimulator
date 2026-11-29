// The Model view: what the open document's model states.

import type { ModelSpec, Run } from "@microsimulator/model";
import type { ReactNode } from "react";

import type { OpenDocument } from "../app/controller.ts";
import { DeviceGlyph } from "../app/DeviceGlyph.tsx";
import {
  deviceNames,
  formatCount,
  formatReal,
  titleCase,
} from "../app/format.ts";
import { Banner, Chip, PropertyList } from "../ui/index.ts";

function specOf(run: Run): ModelSpec {
  return run.spec.model?.spec ?? {};
}

function Block({ title, children }: { title: string; children: ReactNode }) {
  return (
    <section className="rounded-panel border border-line bg-surface p-5">
      <h2 className="mb-3.5 font-display text-[15px] font-semibold">{title}</h2>
      {children}
    </section>
  );
}

export function ModelView({ open }: { open: OpenDocument }) {
  // The run holds its model with every default written out.
  const spec = specOf(open.run);
  const strains = spec.strains ?? [];
  const media = spec.environment?.media ?? [];
  const device = spec.environment?.device?.type ?? "Chamber";
  const unit = spec.units?.time;
  return (
    <div className="h-full overflow-y-auto">
      <div className="mx-auto max-w-[56rem] px-10 py-10">
        <div className="flex items-start gap-4">
          <DeviceGlyph device={device} />
          <div className="min-w-0">
            <h1 className="font-display text-[28px] leading-tight font-semibold tracking-[-0.02em]">
              {titleCase(spec.title ?? "Untitled")}
            </h1>
            <p
              className="mt-0.5 font-mono text-[12px] text-quiet"
              data-selectable
            >
              {open.run.spec.model?.metadata?.name}
            </p>
          </div>
        </div>
        {spec.description === undefined ? null : (
          <p
            className="mt-4 max-w-[68ch] text-[14px] text-muted"
            data-selectable
          >
            {spec.description}
          </p>
        )}
        <div className="mt-4 flex flex-wrap gap-1.5">
          <Chip tone="accent">{deviceNames[device]}</Chip>
          <Chip>{formatCount(strains.length, "strain", "strains")}</Chip>
          <Chip>{formatCount(media.length, "signal", "signals")}</Chip>
          {spec.mechanics?.enabled === false ? <Chip>No mechanics</Chip> : null}
        </div>

        {open.issues.length === 0 ? null : (
          <div className="mt-6 flex flex-col gap-2">
            {open.issues.map((issue) => (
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

        <div className="mt-7 grid grid-cols-2 gap-4">
          <Block title="Strains">
            {strains.length === 0 ? (
              <p className="text-muted">This model has no strains yet.</p>
            ) : (
              <PropertyList
                rows={strains.map((strain) => [
                  strain.name,
                  formatCount(
                    strain.founders?.length ?? 0,
                    "founder",
                    "founders",
                  ),
                ])}
              />
            )}
          </Block>
          <Block title="Environment">
            <PropertyList
              rows={[
                ["Device", deviceNames[device]],
                [
                  "Signals",
                  media.length === 0
                    ? "None"
                    : media.map((medium) => medium.signal).join(", "),
                ],
                ["Flow speed", formatReal(spec.environment?.flowSpeed ?? 0)],
              ]}
            />
          </Block>
          <Block title="Mechanics">
            <PropertyList
              rows={
                spec.mechanics?.enabled === false
                  ? [["Contact", "Off: cells grow without pushing"]]
                  : [
                      ["Contact", "On"],
                      ["Drag", formatReal(spec.mechanics?.drag ?? 1)],
                      ["Load response", spec.mechanics?.load?.type ?? "None"],
                    ]
              }
            />
          </Block>
          <Block title="Time">
            <PropertyList
              rows={[
                [
                  "Time step",
                  spec.numerics?.timeStep === undefined
                    ? "None stated; the run gives one"
                    : formatReal(spec.numerics.timeStep),
                ],
                ["Unit", unit ?? "No physical duration stated"],
              ]}
            />
          </Block>
        </div>
      </div>
    </div>
  );
}
