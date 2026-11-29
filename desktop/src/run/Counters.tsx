// How far the run has come, over the stage's corner.

import { useEffect, useRef, useState } from "react";

import { formatNumber } from "../app/format.ts";
import type { SessionState } from "../engine/index.ts";
import { Stat } from "@microsimulator/ui";

// A value that, while it is held, changes a few times a second at most, so
// that a number can be read as it runs.
function useSteady<T>(value: T, held: boolean): T {
  const [shown, setShown] = useState(value);
  const latest = useRef(value);
  latest.current = value;
  useEffect(() => {
    if (!held) {
      return;
    }
    setShown(latest.current);
    const timer = setInterval(() => setShown(latest.current), 250);
    return () => clearInterval(timer);
  }, [held]);
  return held ? shown : value;
}

// The digits after the point that a time needs so that every step of the
// run changes it, and none makes it longer or shorter.
function timeDigits(timeStep: number | undefined): number | null {
  if (timeStep === undefined || !(timeStep > 0)) {
    return null;
  }
  const fraction = /\.(\d+)$/.exec(timeStep.toString())?.[1];
  return timeStep.toString().includes("e")
    ? null
    : Math.min(fraction?.length ?? 0, 6);
}

// How far the run has come, over the stage's corner.
export function Counters({
  state,
  playing,
  timeStep,
}: {
  state: SessionState;
  playing: boolean;
  timeStep: number | undefined;
}) {
  const shown = useSteady(state, playing);
  const digits = timeDigits(timeStep);
  return (
    <div className="pointer-events-none absolute top-4 left-4 flex items-start gap-7 rounded-panel bg-stage-raised px-4 py-3 shadow-float backdrop-blur-xl">
      <Stat
        onStage
        label="Step"
        value={shown.completedSteps.toLocaleString("en-US")}
      />
      <Stat
        onStage
        label="Time"
        value={
          digits === null
            ? formatNumber(shown.time)
            : shown.time.toLocaleString("en-US", {
                minimumFractionDigits: digits,
                maximumFractionDigits: digits,
              })
        }
      />
      <Stat
        onStage
        label={shown.cellCount === 1 ? "Cell" : "Cells"}
        value={shown.cellCount.toLocaleString("en-US")}
      />
    </div>
  );
}
