// The Run view: the stage a run plays on, the transport that drives it, and
// a panel for the run's settings, what the stage shows, and a cell's values.

import { type SceneCell } from "../viewer/scene.ts";
import { Play, RotateCcw } from "lucide-react";
import { useCallback, useEffect, useRef, useState } from "react";

import type { Controller } from "../app/controller.ts";
import { DocumentHeading } from "../app/shell/DocumentHeading.tsx";

import { Button, Chip, EmptyState, LogoMark, Tabs } from "../ui/index.ts";

import { Stage, type Legends, type StageHandle } from "./Stage.tsx";

import { SettingsPanel } from "./SettingsPanel.tsx";
import { DisplayPanel } from "./DisplayPanel.tsx";
import { CellPanel } from "./CellPanel.tsx";
import { Transport } from "./Transport.tsx";
import { Counters } from "./Counters.tsx";

type PanelTab = "run" | "display" | "cell";
export function RunView({ app }: { app: Controller }) {
  const [cell, setCell] = useState<SceneCell | null>(null);
  const [legends, setLegends] = useState<Legends | null>(null);
  const [tab, setTab] = useState<PanelTab>("run");
  const stage = useRef<StageHandle | null>(null);
  const onLegends = useCallback((next: Legends) => setLegends(next), []);
  const session = app.session;
  const scene = session?.frame.scene ?? null;
  const { playing, play, pause, prepare } = app;

  // The founders stand on the stage before a person asks for a step.
  useEffect(prepare, [prepare]);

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
                <Button variant="primary" loading={app.busy} onClick={play}>
                  <Play /> Run
                </Button>
              }
            >
              {app.busy
                ? "Setting the model's founders on the stage."
                : "Run the model to watch its founders grow."}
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
            <Counters
              state={session.state}
              playing={playing}
              timeStep={app.settings?.timeStep}
            />
            <div className="pointer-events-none absolute inset-x-0 bottom-5 flex flex-col items-center gap-2.5">
              <div
                data-theme="dark"
                className="rounded-pill bg-stage-raised backdrop-blur-xl empty:hidden"
              >
                {app.stale ? (
                  <span className="pointer-events-auto flex items-center gap-1 pr-1">
                    <Chip tone="warning">
                      The model has changed since this run began
                    </Chip>
                    <Button
                      size="sm"
                      variant="ghost"
                      onClick={() => void app.start()}
                    >
                      <RotateCcw /> Restart
                    </Button>
                  </span>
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
        <DocumentHeading app={app} />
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
          {tab === "run" ? <SettingsPanel app={app} /> : null}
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
