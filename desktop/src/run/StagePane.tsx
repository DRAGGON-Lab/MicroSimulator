// The stage a run plays on, with its counters and the transport that
// drives it.

import { Play, RotateCcw } from "lucide-react";
import { useEffect, type RefObject } from "react";

import type { Controller } from "../app/controller.ts";
import { Button, Chip, EmptyState, LogoMark } from "../ui/index.ts";
import type { SceneCell } from "../viewer/scene.ts";
import { Counters } from "./Counters.tsx";
import { Stage, type Legends, type StageHandle } from "./Stage.tsx";
import { Transport } from "./Transport.tsx";

export function StagePane({
  app,
  onSelect,
  onLegends,
  handle,
}: {
  app: Controller;
  onSelect: (cell: SceneCell | null) => void;
  onLegends: (legends: Legends) => void;
  handle: RefObject<StageHandle | null>;
}) {
  const session = app.session;
  const { playing, play, pause, prepare } = app;

  // The founders stand on the stage before a person asks for a step.
  useEffect(prepare, [prepare]);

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
    <div className="relative size-full min-h-0 min-w-0 bg-stage">
      {session === null ? (
        app.open?.run === null ? (
          <EmptyState
            onStage
            art={<LogoMark size={44} />}
            title="The model cannot run yet"
          >
            Something in it stops it from running. The Model view says what and
            where.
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
            onSelect={onSelect}
            onLegends={onLegends}
            handle={handle}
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
            <Transport app={app} onFit={() => handle.current?.fit()} />
          </div>
        </>
      )}
    </div>
  );
}
