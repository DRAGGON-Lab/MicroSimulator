// The Run view: the stage a run plays on, the transport that drives it, and
// a panel for the run's settings, what the stage shows, and a cell's values.

import type { ColorMode } from "@microsimulator/viewer/color";
import { sliceDimension, type SliceAxis } from "@microsimulator/viewer/grid";
import {
  channelLabel,
  type SceneCell,
  type SceneFrame,
} from "@microsimulator/viewer/scene";
import {
  Maximize2,
  Pause,
  Play,
  RotateCcw,
  Save,
  StepForward,
} from "lucide-react";
import { useCallback, useEffect, useRef, useState } from "react";

import { settingsProblems, type Controller } from "../app/controller.ts";
import { formatNumber } from "../app/format.ts";
import type { BackendKind } from "../engine/index.ts";
import {
  Button,
  Chip,
  ColorRamp,
  cx,
  EmptyState,
  Field,
  IconButton,
  LogoMark,
  NumberField,
  PanelSection,
  PropertyList,
  Segmented,
  Select,
  Slider,
  Stat,
  Switch,
  Tabs,
  TextField,
} from "../ui/index.ts";
import { shownSlice, Stage, type Legends, type StageHandle } from "./Stage.tsx";

type PanelTab = "run" | "display" | "cell";

const colorModes: ReadonlyArray<{ value: ColorMode; label: string }> = [
  { value: "cell-type", label: "Strain" },
  { value: "growth-rate", label: "Growth rate" },
  { value: "species", label: "Species level" },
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

function DisplayPanel({
  app,
  scene,
  legends,
}: {
  app: Controller;
  scene: SceneFrame;
  legends: Legends | null;
}) {
  const { display, changeDisplay } = app;
  const grid = scene.signalGrid;
  const hasDevice = Object.values(scene.constraints).some(
    (walls) => walls.length > 0,
  );
  const ramp = (label: string) =>
    legends?.cells.range ? (
      <ColorRamp
        label={label}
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
    ) : null;
  return (
    <>
      <PanelSection title="Cells">
        <Field label="Color by">
          <Select<ColorMode>
            value={display.colorMode}
            options={colorModes.map((mode) => ({
              ...mode,
              disabled: mode.value === "species" && scene.speciesCount === 0,
            }))}
            onChange={(colorMode) => changeDisplay({ colorMode })}
          />
        </Field>
        {display.colorMode === "species" && scene.speciesCount > 0 ? (
          <>
            <Field label="Species">
              <Select
                value={String(
                  Math.min(display.speciesChannel, scene.speciesCount - 1),
                )}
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
            {ramp("Species level")}
          </>
        ) : null}
        {display.colorMode === "growth-rate" ? ramp("Growth rate") : null}
      </PanelSection>
      {grid === null ? null : (
        <PanelSection title="Signal">
          <Switch
            label="Show a slice"
            checked={display.signalVisible}
            onChange={(signalVisible) => changeDisplay({ signalVisible })}
          />
          <Field label="Signal">
            <Select
              value={String(
                Math.min(display.signalChannel, grid.signalCount - 1),
              )}
              options={Array.from({ length: grid.signalCount }, (_, index) => ({
                value: String(index),
                label: channelLabel(scene, "signals", index),
              }))}
              onChange={(channel) =>
                changeDisplay({ signalChannel: Number(channel) })
              }
            />
          </Field>
          {legends?.signal ? (
            <ColorRamp
              label="Signal level"
              minimum={
                legends.signal.minimum === null
                  ? "–"
                  : formatNumber(legends.signal.minimum)
              }
              maximum={
                legends.signal.maximum === null
                  ? "–"
                  : formatNumber(legends.signal.maximum)
              }
            />
          ) : null}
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

function CellPanel({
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
              <DisplayPanel app={app} scene={scene} legends={legends} />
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
