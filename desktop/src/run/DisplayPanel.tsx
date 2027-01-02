// What the stage shows: how cells are colored, the slice of a signal, the
// flow over it, and the device's walls.

import { matrixColors, selectedMatrix } from "../viewer/matrix.ts";
import type { ColorMode } from "../viewer/color.ts";
import { sliceDimension, type SliceAxis } from "../viewer/grid.ts";
import { channelLabel, type SceneFrame } from "../viewer/scene.ts";

import type {
  ResolvedScalarRange,
  ScalarRangeConfig,
} from "../viewer/scalar-range.ts";

import {
  channelDisplay,
  rangeOf,
  type ChannelDisplay,
  type ChannelGroup,
  type Controller,
  type Display,
} from "../app/controller.ts";
import { formatNumber } from "../app/format.ts";

import {
  Checkbox,
  ColorRamp,
  Field,
  NumberField,
  PanelSection,
  Popover,
  Segmented,
  Select,
  Slider,
  Switch,
} from "@microsimulator/ui";
import arrowUrl from "../viewer/flow-arrow.svg?url";
import referenceTipUrl from "../viewer/flow-reference-tip.svg?url";
import { shownSlice, type FlowLegend, type Legends } from "./Stage.tsx";

const colorModes: ReadonlyArray<{ value: ColorMode; label: string }> = [
  { value: "cell-type", label: "Strain" },
  { value: "growth-rate", label: "Nominal growth rate" },
  { value: "loaded-growth", label: "Growth under load" },
  { value: "axial-load", label: "Axial load (pN)" },
  { value: "species", label: "Species level" },
  { value: "composite", label: "Several species, blended" },
  { value: "fixed", label: "Fixed or free" },
];

const tints = [
  "#ff0000",
  "#00ff00",
  "#0080ff",
  "#ff00ff",
  "#00ffff",
  "#ff8000",
];

// The range of values a channel's colors span: the values on show, or a
// range a person fixes so that colors mean the same from frame to frame.
function RangeControl({
  app,
  group,
  index,
  resolved,
}: {
  app: Controller;
  group: ChannelGroup;
  index: number;
  resolved: ResolvedScalarRange | null;
}) {
  const { display, changeDisplay } = app;
  const range = rangeOf(display, group, index);
  const set = (next: ScalarRangeConfig) =>
    changeDisplay({
      ranges: { ...display.ranges, [`${group}:${index}`]: next },
    });
  const low = resolved?.minimum ?? 0;
  const high = resolved?.maximum ?? 1;
  return (
    <>
      <Field label="Color range">
        <Select<ScalarRangeConfig["mode"]>
          value={range.mode}
          options={[
            {
              value: "automatic",
              label: "The values on show",
              description: "Colors span each frame's own values",
            },
            {
              value: "fixed",
              label: "Fixed",
              description: "Colors mean the same in every frame",
            },
          ]}
          onChange={(mode) =>
            set(
              mode === "automatic"
                ? { mode }
                : {
                    mode,
                    minimum: low,
                    maximum: high > low ? high : low + 1,
                  },
            )
          }
        />
      </Field>
      {range.mode === "fixed" ? (
        <Field label="From and to">
          <div className="flex gap-1.5">
            <NumberField
              aria-label="Lowest value colored"
              value={range.minimum}
              maximum={range.maximum}
              onCommit={(minimum) =>
                minimum !== undefined &&
                minimum < range.maximum &&
                set({ ...range, minimum })
              }
            />
            <NumberField
              aria-label="Highest value colored"
              value={range.maximum}
              minimum={range.minimum}
              onCommit={(maximum) =>
                maximum !== undefined &&
                maximum > range.minimum &&
                set({ ...range, maximum })
              }
            />
          </div>
        </Field>
      ) : null}
      {resolved === null ? null : (
        <ColorRamp
          label="Level"
          minimum={
            resolved.minimum === null ? "–" : formatNumber(resolved.minimum)
          }
          maximum={
            resolved.maximum === null ? "–" : formatNumber(resolved.maximum)
          }
        />
      )}
    </>
  );
}

// The channels a composite blends: which are on, and the tint of each.
function ChannelList({
  app,
  group,
  count,
  labelOf,
}: {
  app: Controller;
  group: ChannelGroup;
  count: number;
  labelOf: (index: number) => string;
}) {
  const { display, changeDisplay } = app;
  const set = (index: number, change: Partial<ChannelDisplay>) =>
    changeDisplay({
      composite: {
        ...display.composite,
        [group]: {
          ...display.composite[group],
          [index]: { ...channelDisplay(display, group, index), ...change },
        },
      },
    });
  return (
    <div className="flex flex-col gap-1.5">
      {Array.from({ length: count }, (_, index) => {
        const channel = channelDisplay(display, group, index);
        return (
          <div key={index} className="flex items-center justify-between gap-2">
            <Checkbox
              label={labelOf(index)}
              checked={channel.enabled}
              onChange={(enabled) => set(index, { enabled })}
            />
            <Popover
              align="end"
              trigger={
                <button
                  type="button"
                  aria-label={`The tint of ${labelOf(index)}`}
                  className="size-5 shrink-0 rounded-[5px] border border-line-strong outline-none focus-visible:outline-2 focus-visible:outline-accent"
                  style={{ background: channel.tint }}
                />
              }
            >
              <div className="flex gap-1.5">
                {tints.map((tint) => (
                  <button
                    key={tint}
                    type="button"
                    aria-label={`Tint ${tint}`}
                    aria-pressed={tint === channel.tint}
                    onClick={() => set(index, { tint })}
                    className="size-6 rounded-control border border-line-strong outline-none focus-visible:outline-2 focus-visible:outline-accent aria-pressed:ring-2 aria-pressed:ring-accent"
                    style={{ background: tint }}
                  />
                ))}
              </div>
            </Popover>
          </div>
        );
      })}
    </div>
  );
}

// A speed, to the three figures a legend has room for.
function speed(value: number): string {
  return `${Number(value.toPrecision(3))} length/time`;
}

// A measure of the flow, whose name moves above its value where the panel is
// too narrow for both.
function FlowReadout({ label, value }: { label: string; value: string }) {
  return (
    <div className="flex flex-wrap justify-between gap-x-3 gap-y-0.5">
      <span className="text-muted">{label}</span>
      <span className="tabular-nums text-text">{value}</span>
    </div>
  );
}

// What the flow drawn over the slice stands for.
function FlowLegendView({
  app,
  display,
  flow,
}: {
  app: Controller;
  display: Display;
  flow: FlowLegend;
}) {
  const since = `t = ${formatNumber(flow.since)}`;
  if (display.flowMode === "change") {
    return (
      <>
        <ColorRamp
          ramp="change"
          label="Flow disturbance"
          minimum="0"
          maximum={speed(flow.changeScale)}
        />
        <FlowReadout
          label={`Peak change since ${since}`}
          value={speed(flow.peakChange)}
        />
      </>
    );
  }
  return (
    <>
      {display.flowMode === "vector" ? (
        <>
          <Field label="Arrow gain">
            <Segmented
              aria-label="Arrow gain"
              size="sm"
              value={String(display.vectorGain)}
              options={["1", "2", "4", "8"].map((gain) => ({
                value: gain,
                label: `${gain}×`,
              }))}
              onChange={(gain) =>
                app.changeDisplay({ vectorGain: Number(gain) })
              }
            />
          </Field>
          <div className="flex flex-wrap items-center gap-x-4 gap-y-1 text-[11.5px] text-muted">
            <span className="flex items-center gap-1.5">
              <img src={arrowUrl} width={24} alt="" />
              Current
            </span>
            <span className="flex items-center gap-1.5">
              <img src={referenceTipUrl} width={8} alt="" />
              Tip at {since}
            </span>
          </div>
        </>
      ) : null}
      <FlowReadout label="Peak in-plane speed" value={speed(flow.peakSpeed)} />
    </>
  );
}

function MatrixPanel({ app, scene }: { app: Controller; scene: SceneFrame }) {
  const { display, changeDisplay } = app;
  const options = display.matrix;
  const layer = selectedMatrix(scene, options);
  if (!layer) return null;
  const dissolved =
    display.signalVisible &&
    display.signalMode === "single" &&
    display.signalChannel === layer.signal;
  const coating = layer.coatings.reduce((sum, c) => sum + c.amount, 0);
  const film = layer.film.reduce((sum, f) => sum + f.amount, 0);
  let free = 0,
    attached = 0;
  for (const fragment of layer.fragments) {
    if (fragment.wallLinks > 0) attached += fragment.amount;
    else free += fragment.amount;
  }
  const rows = [
    ["coating", "Cell coating", coating],
    ["film", "Wall film", film],
    ["free", "Free fragments", free],
    ["attached", "Wall-bound fragments", attached],
  ] as const;
  return (
    <PanelSection title="Extracellular matrix">
      {(scene.matrix?.length ?? 0) > 1 && (
        <Field label="Material">
          <Select
            value={String(layer.signal)}
            options={scene.matrix!.map((m) => ({
              label: channelLabel(scene, "signals", m.signal),
              value: String(m.signal),
            }))}
            onChange={(value) =>
              changeDisplay({
                matrix: { ...options, signal: Number(value) },
                ...(dissolved ? { signalChannel: Number(value) } : {}),
              })
            }
          />
        </Field>
      )}
      <div className="flex items-center justify-between gap-2">
        <span>{channelLabel(scene, "signals", layer.signal)} total</span>
        <span className="font-mono">
          {formatNumber(coating + film + free + attached + layer.mobileAmount)}
        </span>
      </div>
      <div className="flex items-center justify-between gap-2">
        <Checkbox
          label="Dissolved EPS"
          checked={dissolved}
          onChange={(signalVisible) =>
            changeDisplay({
              signalVisible,
              signalChannel: layer.signal,
              signalMode: "single",
            })
          }
        />
        <span className="font-mono">{formatNumber(layer.mobileAmount)}</span>
      </div>
      {rows.map(([key, label, amount]) => (
        <div key={key} className="flex items-center justify-between gap-2">
          <Checkbox
            label={label}
            checked={options[key]}
            onChange={(enabled) =>
              changeDisplay({ matrix: { ...options, [key]: enabled } })
            }
          />
          <span className="flex items-center gap-1 font-mono">
            <span
              className="size-2 rounded-full"
              style={{ backgroundColor: matrixColors[key] }}
            />
            {formatNumber(amount)}
          </span>
        </div>
      ))}
    </PanelSection>
  );
}

export function DisplayPanel({
  app,
  scene,
  legends,
  flows,
}: {
  app: Controller;
  scene: SceneFrame;
  legends: Legends | null;
  // Whether what is on the stage has a flow to draw.
  flows: boolean;
}) {
  const { display, changeDisplay } = app;
  const grid = scene.signalGrid;
  const hasDevice = Object.values(scene.constraints).some(
    (walls) => walls.length > 0,
  );
  const species = Math.min(
    display.speciesChannel,
    Math.max(scene.speciesCount - 1, 0),
  );
  const signal =
    grid === null ? 0 : Math.min(display.signalChannel, grid.signalCount - 1);
  return (
    <>
      <PanelSection title="Cells">
        <Field label="Color by">
          <Select<ColorMode>
            value={display.colorMode}
            options={colorModes.map((mode) => ({
              ...mode,
              disabled:
                ((mode.value === "species" || mode.value === "composite") &&
                  scene.speciesCount === 0) ||
                ((mode.value === "loaded-growth" ||
                  mode.value === "axial-load") &&
                  !scene.growth),
            }))}
            onChange={(colorMode) => changeDisplay({ colorMode })}
          />
        </Field>
        {display.colorMode === "species" && scene.speciesCount > 0 ? (
          <>
            <Field label="Species">
              <Select
                value={String(species)}
                options={Array.from(
                  { length: scene.speciesCount },
                  (_, index) => ({
                    value: String(index),
                    label: channelLabel(scene, "species", index),
                  }),
                )}
                onChange={(channel) =>
                  changeDisplay({ speciesChannel: Number(channel) })
                }
              />
            </Field>
            <RangeControl
              app={app}
              group="species"
              index={species}
              resolved={legends?.cells.range ?? null}
            />
          </>
        ) : null}
        {display.colorMode === "composite" && scene.speciesCount > 0 ? (
          <ChannelList
            app={app}
            group="species"
            count={scene.speciesCount}
            labelOf={(index) => channelLabel(scene, "species", index)}
          />
        ) : null}
        {["growth-rate", "loaded-growth", "axial-load"].includes(
          display.colorMode,
        ) && legends?.cells.range ? (
          <ColorRamp
            label={legends.cells.title}
            minimum={
              legends.cells.minimum === null
                ? "–"
                : formatNumber(legends.cells.minimum)
            }
            maximum={
              legends.cells.maximum === null
                ? "–"
                : formatNumber(legends.cells.maximum)
            }
          />
        ) : null}
      </PanelSection>
      <MatrixPanel app={app} scene={scene} />
      {grid === null ? null : (
        <PanelSection title="Signal">
          <Switch
            label="Show a slice"
            checked={display.signalVisible}
            onChange={(signalVisible) => changeDisplay({ signalVisible })}
          />
          {grid.signalCount < 2 ? null : (
            <Field label="Show">
              <Segmented<Display["signalMode"]>
                aria-label="How many signals the slice shows"
                size="sm"
                value={display.signalMode}
                options={[
                  { value: "single", label: "One" },
                  { value: "composite", label: "Several" },
                ]}
                onChange={(signalMode) => changeDisplay({ signalMode })}
              />
            </Field>
          )}
          {display.signalMode === "composite" && grid.signalCount > 1 ? (
            <ChannelList
              app={app}
              group="signals"
              count={grid.signalCount}
              labelOf={(index) => channelLabel(scene, "signals", index)}
            />
          ) : (
            <>
              <Field label="Signal">
                <Select
                  value={String(signal)}
                  options={Array.from(
                    { length: grid.signalCount },
                    (_, index) => ({
                      value: String(index),
                      label: channelLabel(scene, "signals", index),
                    }),
                  )}
                  onChange={(channel) =>
                    changeDisplay({ signalChannel: Number(channel) })
                  }
                />
              </Field>
              <RangeControl
                app={app}
                group="signals"
                index={signal}
                resolved={legends?.signal ?? null}
              />
            </>
          )}
          <Field label="Slice across">
            <Segmented<SliceAxis>
              aria-label="Slice across"
              size="sm"
              value={display.signalAxis}
              options={[
                { value: "x", label: "x" },
                { value: "y", label: "y" },
                { value: "z", label: "z" },
              ]}
              onChange={(signalAxis) =>
                changeDisplay({ signalAxis, signalSlice: null })
              }
            />
          </Field>
          <Field label="Position">
            <div className="flex items-center gap-2.5">
              <Slider
                value={shownSlice(scene, display)}
                onChange={(signalSlice) => changeDisplay({ signalSlice })}
                minimum={0}
                maximum={Math.max(
                  sliceDimension(grid, display.signalAxis) - 1,
                  1,
                )}
                disabled={sliceDimension(grid, display.signalAxis) < 2}
              />
              <output className="w-6 text-right text-muted">
                {shownSlice(scene, display)}
              </output>
            </div>
          </Field>
        </PanelSection>
      )}
      {grid === null || !flows ? null : (
        <PanelSection title="Fluid flow">
          <Field label="Draw">
            <Select<Display["flowMode"]>
              value={display.flowMode}
              options={[
                {
                  value: "change",
                  label: "Flow disturbance",
                  description:
                    "How far the flow has changed since the run began",
                },
                {
                  value: "velocity",
                  label: "Streamlines",
                  description: "The paths the flow takes now",
                },
                {
                  value: "vector",
                  label: "Vector field",
                  description:
                    "An arrow at each site, longer where it is faster",
                },
                { value: "off", label: "Off" },
              ]}
              onChange={(flowMode) => changeDisplay({ flowMode })}
            />
          </Field>
          {display.flowMode === "off" || !legends?.flow ? null : (
            <FlowLegendView display={display} flow={legends.flow} app={app} />
          )}
        </PanelSection>
      )}
      <PanelSection title="Device">
        <Switch
          label="Show its walls"
          checked={display.deviceVisible}
          disabled={!hasDevice}
          onChange={(deviceVisible) => changeDisplay({ deviceVisible })}
        />
      </PanelSection>
    </>
  );
}
