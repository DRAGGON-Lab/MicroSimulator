// How far the run has come, over the stage's corner.

import { useEffect, useMemo, useRef, useState } from "react";

import { formatNumber } from "../app/format.ts";
import type { Frame } from "../engine/index.ts";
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
  frame,
  playing,
  timeStep,
}: {
  frame: Frame;
  playing: boolean;
  timeStep: number | undefined;
}) {
  // Keep one small snapshot of the counters together, even during playback.
  const sample = useMemo(() => {
    const { cells, time } = frame.scene;
    // The engine's biomass volume is additive across division.
    const biomass = cells.reduce(
      (total, { length, radius }) =>
        total + Math.PI * radius ** 2 * (length + 2 * radius),
      0,
    );
    return {
      completedSteps: frame.completedSteps,
      count: cells.length,
      time,
      biomass,
    };
  }, [frame]);
  const { completedSteps, count, time, biomass } = useSteady(sample, playing);
  const digits = timeDigits(timeStep);
  return (
    <div className="pointer-events-none absolute top-4 left-4 flex flex-wrap items-start gap-x-5 gap-y-2 rounded-panel bg-stage-raised px-4 py-3 shadow-float backdrop-blur-xl">
      <Stat
        onStage
        label="Step"
        value={completedSteps.toLocaleString("en-US")}
      />
      <Stat
        onStage
        label="Time"
        value={
          digits === null
            ? formatNumber(time)
            : time.toLocaleString("en-US", {
                minimumFractionDigits: digits,
                maximumFractionDigits: digits,
              })
        }
      />
      <Stat
        onStage
        label={count === 1 ? "Cell" : "Cells"}
        value={count.toLocaleString("en-US")}
      />
      <Stat onStage label="Biomass (µm³)" value={formatNumber(biomass)} />
    </div>
  );
}
