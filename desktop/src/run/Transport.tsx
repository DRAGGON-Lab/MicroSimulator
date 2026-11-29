// The bar that drives a run: back to step zero, one step, play and pause.

import {
  Maximize2,
  Pause,
  Play,
  RotateCcw,
  Save,
  StepForward,
} from "lucide-react";

import { type Controller } from "../app/controller.ts";

import { Button, cx, IconButton } from "../ui/index.ts";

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

export function Transport({
  app,
  onFit,
}: {
  app: Controller;
  onFit: () => void;
}) {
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
