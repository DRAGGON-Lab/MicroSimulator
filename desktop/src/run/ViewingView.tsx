// Looking at a saved scene or a recording: the stage, what it shows, and for
// a recording the frames to move through.

import type { SceneCell } from "../viewer/scene.ts";
import { Maximize2, Pause, Play, SkipBack, SkipForward } from "lucide-react";
import { useCallback, useRef, useState } from "react";

import type { Controller } from "../app/controller.ts";
import { formatNumber } from "../app/format.ts";
import type { Recording, Viewing } from "../app/viewing.ts";
import {
  Banner,
  Button,
  EmptyState,
  IconButton,
  Select,
  Slider,
  Spinner,
  Stat,
  Tabs,
} from "../ui/index.ts";
import { DocumentHeading } from "../app/shell/DocumentHeading.tsx";
import { CellPanel } from "./CellPanel.tsx";
import { DisplayPanel } from "./DisplayPanel.tsx";
import { Stage, type Legends, type StageHandle } from "./Stage.tsx";

function ReplayBar({
  recording,
  onFit,
}: {
  recording: Recording;
  onFit: () => void;
}) {
  const { state, frameCount } = recording;
  const shown = state.index ?? state.requestedIndex;
  return (
    <div
      data-theme="dark"
      className="pointer-events-auto w-[30rem] rounded-[14px] bg-stage-raised p-1.5 text-stage-ink shadow-float backdrop-blur-xl [&_button[aria-label]]:text-stage-ink"
    >
      <div className="flex items-center gap-3 px-2 pt-0.5">
        <Slider
          aria-label="Frame"
          value={shown}
          onChange={recording.seek}
          minimum={0}
          maximum={Math.max(frameCount - 1, 1)}
          disabled={frameCount < 2}
        />
        <span className="w-20 shrink-0 text-right text-[12px] text-stage-muted">
          {shown + 1} of {frameCount}
        </span>
      </div>
      <div className="flex items-center justify-between">
        <div className="flex gap-0.5">
          <IconButton
            label="The frame before"
            disabled={shown === 0}
            onClick={() => recording.seek(shown - 1)}
          >
            <SkipBack />
          </IconButton>
          <IconButton
            label="The frame after"
            disabled={shown >= frameCount - 1}
            onClick={() => recording.seek(shown + 1)}
          >
            <SkipForward />
          </IconButton>
        </div>
        {state.playing ? (
          <Button variant="subtle" className="w-28" onClick={recording.pause}>
            <Pause /> Pause
          </Button>
        ) : (
          <Button
            variant="primary"
            className="w-28"
            disabled={frameCount < 2}
            onClick={recording.play}
          >
            <Play /> Play
          </Button>
        )}
        <div className="flex items-center gap-1">
          <div className="w-24">
            <Select
              aria-label="Frames each second"
              value={String(state.fps)}
              options={[2, 5, 10, 20, 30].map((fps) => ({
                value: String(fps),
                label: `${fps} a second`,
              }))}
              onChange={(fps) => recording.setFps(Number(fps))}
            />
          </div>
          <IconButton label="Frame the colony" onClick={onFit}>
            <Maximize2 />
          </IconButton>
        </div>
      </div>
    </div>
  );
}

export function ViewingView({
  app,
  viewing,
}: {
  app: Controller;
  viewing: Viewing;
}) {
  const [cell, setCell] = useState<SceneCell | null>(null);
  const [legends, setLegends] = useState<Legends | null>(null);
  const [tab, setTab] = useState<"display" | "cell">("display");
  const stage = useRef<StageHandle | null>(null);
  const onLegends = useCallback((next: Legends) => setLegends(next), []);
  const select = useCallback((next: SceneCell | null) => {
    setCell(next);
    if (next !== null) {
      setTab("cell");
    }
  }, []);
  const { scene, recording } = viewing;
  const problem = recording?.state.error ?? null;

  return (
    <div className="grid h-full min-h-0 grid-cols-[minmax(0,1fr)_20rem]">
      <div className="relative min-h-0 min-w-0 bg-stage">
        {scene === null ? (
          <EmptyState onStage art={<Spinner />} title="Reading the recording" />
        ) : (
          <>
            <Stage
              sessionId={viewing.id}
              scene={scene}
              display={app.display}
              onSelect={select}
              onLegends={onLegends}
              handle={stage}
            />
            <div className="pointer-events-none absolute top-4 left-4 flex items-start gap-7 rounded-panel bg-stage-raised px-4 py-3 shadow-float backdrop-blur-xl">
              <Stat onStage label="Time" value={formatNumber(scene.time)} />
              <Stat
                onStage
                label={scene.cells.length === 1 ? "Cell" : "Cells"}
                value={scene.cells.length.toLocaleString("en-US")}
              />
            </div>
          </>
        )}
        <div className="pointer-events-none absolute inset-x-0 bottom-5 flex flex-col items-center gap-2.5 px-4">
          {problem === null ? null : (
            <div className="pointer-events-auto w-full max-w-xl rounded-panel bg-raised shadow-popover">
              <Banner tone="danger" title="A frame could not be read">
                {problem}
              </Banner>
            </div>
          )}
          {recording === undefined ? (
            scene === null ? null : (
              <div
                data-theme="dark"
                className="pointer-events-auto rounded-[14px] bg-stage-raised p-1.5 shadow-float backdrop-blur-xl [&_button]:text-stage-ink"
              >
                <IconButton
                  label="Frame the colony"
                  onClick={() => stage.current?.fit()}
                >
                  <Maximize2 />
                </IconButton>
              </div>
            )
          ) : (
            <ReplayBar
              recording={recording}
              onFit={() => stage.current?.fit()}
            />
          )}
        </div>
      </div>

      <aside className="flex min-h-0 flex-col border-l border-line bg-surface">
        <DocumentHeading app={app} />
        <Tabs
          aria-label="What the panel shows"
          value={tab}
          onChange={setTab}
          tabs={[
            { value: "display", label: "Display" },
            { value: "cell", label: "Cell" },
          ]}
        />
        <div className="min-h-0 flex-1 overflow-y-auto">
          {tab === "display" && scene !== null ? (
            <DisplayPanel
              app={app}
              scene={scene}
              legends={legends}
              flows={scene.signalGrid?.velocityFaces !== undefined}
            />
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
