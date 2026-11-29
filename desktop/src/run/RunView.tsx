// The Run view: a run's settings, the stage it plays on, and what the stage
// shows.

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
import { useCallback, useRef, useState } from "react";

import type { Controller } from "../app/controller.ts";
import type { BackendKind } from "../engine/index.ts";
import {
  Button,
  Field,
  Section,
  Select,
  TextInput,
  Toggle,
} from "../ui/controls.tsx";
import { formatCount, formatNumber } from "./format.ts";
import { shownSlice, Stage, type Legends, type StageHandle } from "./Stage.tsx";

const colorModes: ReadonlyArray<{ value: ColorMode; label: string }> = [
  { value: "cell-type", label: "Strain" },
  { value: "growth-rate", label: "Growth rate" },
  { value: "species", label: "Species level" },
  { value: "fixed", label: "Fixed or free" },
];

const axes: ReadonlyArray<{ value: SliceAxis; label: string }> = [
  { value: "z", label: "Across z" },
  { value: "y", label: "Across y" },
  { value: "x", label: "Across x" },
];

function RunSettingsPanel({ app }: { app: Controller }) {
  const settings = app.settings;
  if (settings === null) {
    return null;
  }
  const backends = (app.info?.backends ?? []).map((backend) => ({
    value: backend.kind,
    label: backend.available
      ? backend.kind
      : `${backend.kind} (not on this machine)`,
    disabled: !backend.available,
  }));
  const started = app.session !== null;
  return (
    <Section title="Run">
      <Field label="Seed">
        {(id) => (
          <TextInput
            id={id}
            value={settings.seed}
            inputMode="numeric"
            onCommit={(seed) => app.changeSettings({ seed })}
          />
        )}
      </Field>
      <Field label="Time step">
        {(id) => (
          <TextInput
            id={id}
            value={settings.timeStep}
            inputMode="decimal"
            placeholder="The model states none"
            invalid={settings.timeStep.trim() === ""}
            onCommit={(timeStep) => app.changeSettings({ timeStep })}
          />
        )}
      </Field>
      <Field label="Stop after steps">
        {(id) => (
          <TextInput
            id={id}
            value={settings.stopSteps}
            inputMode="numeric"
            placeholder="Never"
            onCommit={(stopSteps) => app.changeSettings({ stopSteps })}
          />
        )}
      </Field>
      <Field label="Stop at cells">
        {(id) => (
          <TextInput
            id={id}
            value={settings.stopCells}
            inputMode="numeric"
            placeholder="Never"
            onCommit={(stopCells) => app.changeSettings({ stopCells })}
          />
        )}
      </Field>
      <Field label="Backend">
        {(id) => (
          <Select<BackendKind>
            id={id}
            value={settings.backend}
            options={backends}
            onChange={(backend) => app.changeSettings({ backend })}
          />
        )}
      </Field>
      <Field
        label="Steps per frame"
        hint="How many steps the model takes between one drawing and the next."
      >
        {(id) => (
          <TextInput
            id={id}
            value={settings.stepsPerFrame}
            inputMode="numeric"
            onCommit={(stepsPerFrame) => app.changeSettings({ stepsPerFrame })}
          />
        )}
      </Field>
      <div>
        <Button
          kind="primary"
          disabled={app.busy}
          onClick={() => void app.start()}
        >
          {started ? "Restart with these settings" : "Start run"}
        </Button>
      </div>
    </Section>
  );
}

function Ramp({
  title,
  minimum,
  maximum,
}: {
  title: string;
  minimum: number | null;
  maximum: number | null;
}) {
  return (
    <div className="col-start-2">
      <div
        className="h-2 rounded-sm"
        style={{
          background:
            "linear-gradient(90deg,#440154,#3b528b,#21918c,#5ec962,#fde725)",
        }}
        role="img"
        aria-label={`${title}, from low to high`}
      />
      <div className="mt-1 flex justify-between text-[12px] text-mute">
        <span>{minimum === null ? "–" : formatNumber(minimum)}</span>
        <span>{maximum === null ? "–" : formatNumber(maximum)}</span>
      </div>
    </div>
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
  const species = Array.from({ length: scene.speciesCount }, (_, index) => ({
    value: String(index),
    label: channelLabel(scene, "species", index),
  }));
  const hasDevice = Object.values(scene.constraints).some(
    (walls) => walls.length > 0,
  );
  return (
    <Section title="Display">
      <Field label="Color cells by">
        {(id) => (
          <Select<ColorMode>
            id={id}
            value={display.colorMode}
            options={colorModes.map((mode) => ({
              ...mode,
              disabled: mode.value === "species" && scene.speciesCount === 0,
            }))}
            onChange={(colorMode) => changeDisplay({ colorMode })}
          />
        )}
      </Field>
      {display.colorMode === "species" && scene.speciesCount > 0 ? (
        <Field label="Species">
          {(id) => (
            <>
              <Select
                id={id}
                value={String(display.speciesChannel)}
                options={species}
                onChange={(channel) =>
                  changeDisplay({ speciesChannel: Number(channel) })
                }
              />
              {legends?.cells.range ? (
                <Ramp
                  title={legends.cells.title}
                  minimum={legends.cells.minimum}
                  maximum={legends.cells.maximum}
                />
              ) : null}
            </>
          )}
        </Field>
      ) : null}
      {display.colorMode === "growth-rate" && legends?.cells.range ? (
        <div className="grid grid-cols-[7.5rem_1fr] gap-x-3">
          <Ramp
            title="Growth rate"
            minimum={legends.cells.minimum}
            maximum={legends.cells.maximum}
          />
        </div>
      ) : null}
      <Toggle
        label="Show the device's walls"
        checked={display.deviceVisible}
        disabled={!hasDevice}
        onChange={(deviceVisible) => changeDisplay({ deviceVisible })}
      />
      {grid === null ? null : (
        <>
          <Toggle
            label="Show a slice of a signal"
            checked={display.signalVisible}
            onChange={(signalVisible) => changeDisplay({ signalVisible })}
          />
          <Field label="Signal">
            {(id) => (
              <>
                <Select
                  id={id}
                  value={String(
                    Math.min(display.signalChannel, grid.signalCount - 1),
                  )}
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
                {legends?.signal ? (
                  <Ramp
                    title="Signal level"
                    minimum={legends.signal.minimum}
                    maximum={legends.signal.maximum}
                  />
                ) : null}
              </>
            )}
          </Field>
          <Field label="Slice">
            {(id) => (
              <Select<SliceAxis>
                id={id}
                value={display.signalAxis}
                options={axes}
                onChange={(signalAxis) =>
                  changeDisplay({ signalAxis, signalSlice: null })
                }
              />
            )}
          </Field>
          <Field label="Position">
            {(id) => (
              <div className="flex items-center gap-2">
                <input
                  id={id}
                  type="range"
                  className="w-full accent-violet"
                  min={0}
                  max={sliceDimension(grid, display.signalAxis) - 1}
                  value={shownSlice(scene, display)}
                  onChange={(event) =>
                    changeDisplay({ signalSlice: Number(event.target.value) })
                  }
                />
                <output className="w-8 text-right text-mute">
                  {shownSlice(scene, display)}
                </output>
              </div>
            )}
          </Field>
        </>
      )}
    </Section>
  );
}

function CellPanel({
  cell,
  scene,
  onClear,
}: {
  cell: SceneCell | null;
  scene: SceneFrame;
  onClear: () => void;
}) {
  if (cell === null) {
    return (
      <Section title="Cell">
        <p className="text-mute">Click a cell on the stage to read it.</p>
      </Section>
    );
  }
  const rows: Array<[string, string]> = [
    ["Parent", cell.parentId ?? "A founder"],
    ["Strain", String(cell.cellType)],
    ["Position", cell.position.map(formatNumber).join(", ")],
    ["Direction", cell.direction.map(formatNumber).join(", ")],
    ["Length", formatNumber(cell.length)],
    ["Radius", formatNumber(cell.radius)],
    ["Growth rate", formatNumber(cell.growthRate)],
    ["Fixed", cell.fixed ? "Yes" : "No"],
    ...cell.species.map((level, index): [string, string] => [
      channelLabel(scene, "species", index),
      formatNumber(level),
    ]),
  ];
  return (
    <Section
      title={`Cell ${cell.id}`}
      action={<Button onClick={onClear}>Clear</Button>}
    >
      <dl
        className="grid grid-cols-[7.5rem_1fr] gap-x-3 gap-y-1"
        data-selectable
      >
        {rows.map(([label, value]) => (
          <div key={label} className="contents">
            <dt className="text-mute">{label}</dt>
            <dd className="truncate">{value}</dd>
          </div>
        ))}
      </dl>
    </Section>
  );
}

function Transport({ app, onFit }: { app: Controller; onFit: () => void }) {
  const session = app.session;
  if (session === null) {
    return null;
  }
  const { state } = session;
  const icon = "size-3.5";
  return (
    <div className="flex items-center gap-2 border-t border-stage-line bg-stage px-3 py-2 text-stage-ink">
      {app.playing ? (
        <Button onClick={app.pause} title="Pause">
          <Pause className={icon} /> Pause
        </Button>
      ) : (
        <Button kind="primary" onClick={app.play} title="Play">
          <Play className={icon} /> Play
        </Button>
      )}
      <Button
        onClick={() => void app.step()}
        disabled={app.playing || app.busy}
        title="Take one step"
      >
        <StepForward className={icon} /> Step
      </Button>
      <Button
        onClick={() => void app.reset()}
        disabled={app.busy}
        title="Return to step zero"
      >
        <RotateCcw className={icon} /> Reset
      </Button>
      <div className="mx-2 flex items-center gap-4" aria-live="off">
        <span
          className={`size-2 rounded-full ${app.playing ? "bg-gfp" : "bg-stage-line"}`}
          aria-hidden
        />
        <span>Step {state.completedSteps.toLocaleString("en-US")}</span>
        <span>Time {formatNumber(state.time)}</span>
        <span>{formatCount(state.cellCount, "cell", "cells")}</span>
        {state.stopReached ? <span>The run's stop rule holds</span> : null}
      </div>
      <div className="ml-auto flex gap-2">
        <Button onClick={onFit} title="Frame the colony">
          <Maximize2 className={icon} /> Fit
        </Button>
        <Button
          onClick={() => void app.saveCheckpoint()}
          disabled={app.playing || app.busy}
          title="Save the run as a checkpoint to continue later"
        >
          <Save className={icon} /> Save checkpoint
        </Button>
      </div>
    </div>
  );
}

export function RunView({ app }: { app: Controller }) {
  const [cell, setCell] = useState<SceneCell | null>(null);
  const [legends, setLegends] = useState<Legends | null>(null);
  const stage = useRef<StageHandle | null>(null);
  const onLegends = useCallback((next: Legends) => setLegends(next), []);
  const session = app.session;

  return (
    <div className="grid h-full min-h-0 grid-cols-[minmax(0,1fr)_20rem]">
      <div className="flex min-h-0 min-w-0 flex-col">
        <div className="relative min-h-0 flex-1 bg-stage">
          {session === null ? (
            <div className="flex h-full items-center justify-center text-stage-ink">
              <div className="max-w-sm text-center">
                <p className="text-[15px] font-medium text-white">
                  The stage is empty
                </p>
                <p className="mt-1.5">
                  Set the run on the right and choose Start run. The model's
                  founders appear here at step zero.
                </p>
              </div>
            </div>
          ) : (
            <Stage
              sessionId={session.id}
              scene={session.frame.scene}
              display={app.display}
              onSelect={setCell}
              onLegends={onLegends}
              handle={stage}
            />
          )}
        </div>
        <Transport app={app} onFit={() => stage.current?.fit()} />
      </div>
      <aside className="min-h-0 overflow-y-auto border-l border-line bg-pane">
        <RunSettingsPanel app={app} />
        {session === null ? null : (
          <>
            <DisplayPanel
              app={app}
              scene={session.frame.scene}
              legends={legends}
            />
            <CellPanel
              cell={cell}
              scene={session.frame.scene}
              onClear={() => stage.current?.clearSelection()}
            />
          </>
        )}
      </aside>
    </div>
  );
}
