// The Run view: the stage a run plays on, the transport that drives it, and
// a panel for the run's settings, what the stage shows, and a cell's values.

import type { ColorMode } from "../viewer/color.ts";
import { sliceDimension, type SliceAxis } from "../viewer/grid.ts";
import {
  channelLabel,
  type SceneCell,
  type SceneFrame,
} from "../viewer/scene.ts";
import {
  Maximize2,
  Pause,
  Play,
  RotateCcw,
  Save,
  StepForward,
} from "lucide-react";
import { useCallback, useEffect, useRef, useState } from "react";

import type {
  ResolvedScalarRange,
  ScalarRangeConfig,
} from "../viewer/scalar-range.ts";

import {
  channelDisplay,
  rangeOf,
  settingsProblems,
  type ChannelDisplay,
  type ChannelGroup,
  type Controller,
  type Display,
} from "../app/controller.ts";
import { formatNumber } from "../app/format.ts";
import type { BackendKind } from "../engine/index.ts";
import {
  Button,
  Checkbox,
  Chip,
  ColorRamp,
  cx,
  EmptyState,
  Field,
  IconButton,
  LogoMark,
  NumberField,
  PanelSection,
  Popover,
  PropertyList,
  Segmented,
  Select,
  Slider,
  Stat,
  Switch,
  Tabs,
  TextField,
} from "../ui/index.ts";
import arrowUrl from "../viewer/flow-arrow.svg?url";
import referenceTipUrl from "../viewer/flow-reference-tip.svg?url";
import {
  shownSlice,
  Stage,
  type FlowLegend,
  type Legends,
  type StageHandle,
} from "./Stage.tsx";

type PanelTab = "run" | "display" | "cell";

const colorModes: ReadonlyArray<{ value: ColorMode; label: string }> = [
  { value: "cell-type", label: "Strain" },
  { value: "growth-rate", label: "Growth rate" },
  { value: "species", label: "Species level" },
  { value: "composite", label: "Several species, blended" },
  { value: "fixed", label: "Fixed or free" },
];

function RunPanel({ app }: { app: Controller }) {
  const settings = app.settings;
  if (settings === null) {
    return null;
  }
  const problems = settingsProblems(settings);
  const unit = app.open?.effective.spec?.units?.time;
  const backends = (app.info?.backends ?? []).map((backend) => ({
    value: backend.kind,
    label: backend.kind,
    disabled: !backend.available,
    ...(backend.available ? {} : { description: "Not on this machine" }),
  }));
  return (
    <>
      <PanelSection title="Time">
        <Field label="Time step" error={problems.timeStep}>
          <NumberField
            value={settings.timeStep}
            onCommit={(timeStep) => app.changeSettings({ timeStep })}
            minimum={0}
            suffix={unit}
            placeholder="None"
          />
        </Field>
        <Field label="Stop after steps">
          <NumberField
            value={settings.stopSteps}
            onCommit={(stopSteps) => app.changeSettings({ stopSteps })}
            integer
            minimum={0}
            placeholder="Never"
          />
        </Field>
        <Field label="Stop at cells">
          <NumberField
            value={settings.stopCells}
            onCommit={(stopCells) => app.changeSettings({ stopCells })}
            integer
            minimum={1}
            placeholder="Never"
          />
        </Field>
      </PanelSection>
      <PanelSection title="Engine">
        <Field label="Seed" error={problems.seed}>
          <TextField
            value={settings.seed}
            inputMode="numeric"
            onCommit={(seed) => app.changeSettings({ seed })}
          />
        </Field>
        <Field label="Backend">
          <Select<BackendKind>
            value={settings.backend}
            options={backends}
            onChange={(backend) => app.changeSettings({ backend })}
          />
        </Field>
        <Field
          label="Steps per frame"
          hint="Steps the model takes between one drawing and the next."
        >
          <NumberField
            value={settings.stepsPerFrame}
            onCommit={(stepsPerFrame) =>
              app.changeSettings({ stepsPerFrame: stepsPerFrame ?? 1 })
            }
            integer
            minimum={1}
            maximum={1000}
            step={1}
          />
        </Field>
      </PanelSection>
      <div className="p-4">
        <Button
          variant={app.session === null ? "primary" : "subtle"}
          className="w-full"
          loading={app.busy && app.session === null}
          onClick={() => void app.start()}
        >
          {app.session === null ? (
            <>
              <Play /> Start run
            </>
          ) : (
            <>
              <RotateCcw /> Restart with these settings
            </>
          )}
        </Button>
      </div>
    </>
  );
}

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
                (mode.value === "species" || mode.value === "composite") &&
                scene.speciesCount === 0,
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
        {display.colorMode === "growth-rate" && legends?.cells.range ? (
          <ColorRamp
            label="Growth rate"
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

export function CellPanel({
  cell,
  scene,
  onClear,
}: {
  cell: SceneCell | null;
  scene: SceneFrame | null;
  onClear: () => void;
}) {
  if (cell === null || scene === null) {
    return (
      <p className="px-4 py-5 text-muted">
        Click a cell on the stage to read its values here.
      </p>
    );
  }
  return (
    <>
      <div className="flex items-center justify-between px-4 pt-4">
        <span className="font-display text-[15px] font-semibold">
          Cell {cell.id}
        </span>
        <Button size="sm" variant="ghost" onClick={onClear}>
          Clear
        </Button>
      </div>
      <div className="px-4 pt-3 pb-4">
        <PropertyList
          rows={[
            ["Parent", cell.parentId ?? "A founder"],
            ["Strain", String(cell.cellType)],
            ["Position", cell.position.map(formatNumber).join(", ")],
            ["Direction", cell.direction.map(formatNumber).join(", ")],
            ["Length", formatNumber(cell.length)],
            ["Radius", formatNumber(cell.radius)],
            ["Growth rate", formatNumber(cell.growthRate)],
            ["Fixed", cell.fixed ? "Yes" : "No"],
          ]}
        />
      </div>
      {cell.species.length === 0 ? null : (
        <PanelSection title="Species" count={cell.species.length}>
          <PropertyList
            rows={cell.species.map((level, index) => [
              channelLabel(scene, "species", index),
              formatNumber(level),
            ])}
          />
        </PanelSection>
      )}
    </>
  );
}

// The run's progress toward its stop rule, or a line that runs while it
// plays with no rule to run toward.
function Progress({ app }: { app: Controller }) {
  const steps = app.settings?.stopSteps;
  const done = app.session?.state.completedSteps ?? 0;
  const fraction =
    steps === undefined || steps === 0 ? null : Math.min(done / steps, 1);
  return (
    <div className="h-0.5 overflow-hidden rounded-pill bg-white/10">
      <div
        className={cx(
          "h-full rounded-pill bg-[image:var(--ms-gradient)] bg-[length:200%_100%] transition-[width,opacity] duration-200",
          app.playing ? "animate-progress opacity-100" : "opacity-50",
        )}
        style={{
          width: fraction === null ? "100%" : `${fraction * 100}%`,
        }}
      />
    </div>
  );
}

function Transport({ app, onFit }: { app: Controller; onFit: () => void }) {
  return (
    <div className="pointer-events-auto w-[22rem] rounded-[14px] bg-stage-raised p-1.5 shadow-float backdrop-blur-xl">
      <div className="px-2 pt-1 pb-1.5">
        <Progress app={app} />
      </div>
      <div
        className="flex items-center justify-between text-stage-ink [&_button[aria-label]]:text-stage-ink"
        data-theme="dark"
      >
        <div className="flex gap-0.5">
          <IconButton
            label="Return to step zero"
            onClick={() => void app.reset()}
            disabled={app.busy}
          >
            <RotateCcw />
          </IconButton>
          <IconButton
            label="Take one step"
            onClick={() => void app.step()}
            disabled={app.playing || app.busy}
          >
            <StepForward />
          </IconButton>
        </div>
        {app.playing ? (
          <Button variant="subtle" className="w-28" onClick={app.pause}>
            <Pause /> Pause
          </Button>
        ) : (
          <Button variant="primary" className="w-28" onClick={app.play}>
            <Play /> Play
          </Button>
        )}
        <div className="flex gap-0.5">
          <IconButton label="Frame the colony" onClick={onFit}>
            <Maximize2 />
          </IconButton>
          <IconButton
            label="Save a checkpoint to continue later"
            onClick={() => void app.saveCheckpoint()}
            disabled={app.playing || app.busy}
          >
            <Save />
          </IconButton>
        </div>
      </div>
    </div>
  );
}

export function RunView({ app }: { app: Controller }) {
  const [cell, setCell] = useState<SceneCell | null>(null);
  const [legends, setLegends] = useState<Legends | null>(null);
  const [tab, setTab] = useState<PanelTab>("run");
  const stage = useRef<StageHandle | null>(null);
  const onLegends = useCallback((next: Legends) => setLegends(next), []);
  const session = app.session;
  const scene = session?.frame.scene ?? null;
  const { playing, play, pause } = app;

  // A cell that is clicked is what a person wants to read.
  const select = useCallback((next: SceneCell | null) => {
    setCell(next);
    if (next !== null) {
      setTab("cell");
    }
  }, []);

  useEffect(() => {
    const onKey = (event: KeyboardEvent) => {
      const typing = (event.target as HTMLElement).closest(
        "input, textarea, [role=listbox], [role=menu]",
      );
      if (event.code === "Space" && typing === null && session !== null) {
        event.preventDefault();
        if (playing) {
          pause();
        } else {
          play();
        }
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [session, playing, play, pause]);

  return (
    <div className="grid h-full min-h-0 grid-cols-[minmax(0,1fr)_20rem]">
      <div className="relative min-h-0 min-w-0 bg-stage">
        {session === null ? (
          app.open?.run === null ? (
            <EmptyState
              onStage
              art={<LogoMark size={44} />}
              title="The model cannot run yet"
            >
              Something in it stops it from running. The Model view says what
              and where.
            </EmptyState>
          ) : (
            <EmptyState
              onStage
              art={<LogoMark size={44} />}
              title="The stage is empty"
              actions={
                <Button
                  variant="primary"
                  loading={app.busy}
                  onClick={() => void app.start()}
                >
                  <Play /> Start run
                </Button>
              }
            >
              Start the run to see the model's founders at step zero.
            </EmptyState>
          )
        ) : (
          <>
            <Stage
              sessionId={session.id}
              scene={session.frame.scene}
              display={app.display}
              onSelect={select}
              onLegends={onLegends}
              handle={stage}
            />
            <div className="pointer-events-none absolute top-4 left-4 flex items-start gap-7 rounded-panel bg-stage-raised px-4 py-3 shadow-float backdrop-blur-xl">
              <Stat
                onStage
                label="Step"
                value={session.state.completedSteps.toLocaleString("en-US")}
              />
              <Stat
                onStage
                label="Time"
                value={formatNumber(session.state.time)}
              />
              <Stat
                onStage
                label={session.state.cellCount === 1 ? "Cell" : "Cells"}
                value={session.state.cellCount.toLocaleString("en-US")}
              />
            </div>
            <div className="pointer-events-none absolute inset-x-0 bottom-5 flex flex-col items-center gap-2.5">
              <div
                data-theme="dark"
                className="rounded-pill bg-stage-raised backdrop-blur-xl empty:hidden"
              >
                {app.stale ? (
                  <Chip tone="warning">
                    The model has changed since this run began
                  </Chip>
                ) : session.state.stopReached ? (
                  <Chip tone="accent">The run's stop rule holds</Chip>
                ) : app.playing ? (
                  <Chip tone="live" dot>
                    Running
                  </Chip>
                ) : null}
              </div>
              <Transport app={app} onFit={() => stage.current?.fit()} />
            </div>
          </>
        )}
      </div>

      <aside className="flex min-h-0 flex-col border-l border-line bg-surface">
        <Tabs<PanelTab>
          aria-label="What the panel shows"
          value={tab}
          onChange={setTab}
          tabs={[
            { value: "run", label: "Settings" },
            { value: "display", label: "Display" },
            { value: "cell", label: "Cell" },
          ]}
        />
        <div className="min-h-0 flex-1 overflow-y-auto">
          {tab === "run" ? <RunPanel app={app} /> : null}
          {tab === "display" ? (
            scene === null ? (
              <p className="px-4 py-5 text-muted">
                Start the run to choose what the stage shows.
              </p>
            ) : (
              <DisplayPanel
                app={app}
                scene={scene}
                legends={legends}
                flows={session?.flows ?? false}
              />
            )
          ) : null}
          {tab === "cell" ? (
            <CellPanel
              cell={cell}
              scene={scene}
              onClear={() => stage.current?.clearSelection()}
            />
          ) : null}
        </div>
      </aside>
    </div>
  );
}
