// The home page's stage: a recorded run of the microfluidic trap example,
// seen from above as the app shows a run. Cells are colored by growth rate,
// and the flow by how far it is from the flow when the run began.

import { ColorRamp, Stat, useTheme } from "@microsimulator/ui";
import { useEffect, useRef, useState } from "react";

import {
  changeColor,
  levelColor,
  Recording,
  type Box,
  type Ground,
} from "./recording.ts";

// How many frames of the recording are played in a second, and how long the
// last one is held before the run begins again. The colony then fades from
// the device, and the new run's founder fades into it.
const framesPerSecond = 30;
const holdSeconds = 1.5;
const fadeOutSeconds = 1.2;
const fadeInSeconds = 0.8;
// How far along the channel the view reaches from the trap, which is where
// the device washes cells out.
const reach = 50;

// What the device is drawn in on each ground. The cells and the scale of
// their colors are the same on both.
interface StageInk {
  ground: Ground;
  walls: string;
  wallEdge: string;
  fluid: string;
  tracer: string;
  // A line around each cell, where the ground is too pale to set off the
  // bright end of the cells' colors.
  outline: string | null;
}

const inks: Record<Ground, StageInk> = {
  dark: {
    ground: "dark",
    walls: "#040812",
    wallEdge: "rgb(154 219 200 / 0.6)",
    fluid: "rgb(207 220 234 / 0.06)",
    tracer: "rgb(120 225 235 / 0.45)",
    outline: null,
  },
  light: {
    ground: "light",
    walls: "#e7ecf6",
    wallEdge: "rgb(70 96 150 / 0.55)",
    fluid: "#fbfcfe",
    tracer: "rgb(22 112 150 / 0.5)",
    outline: "rgb(7 23 53 / 0.7)",
  },
};

interface Tracer {
  x: number;
  y: number;
}

function rect(context: CanvasRenderingContext2D, box: Box, sense: number) {
  const [along, across, halfAlong, halfAcross] = box;
  context.rect(
    sense * along - halfAlong,
    across - halfAcross,
    2 * halfAlong,
    2 * halfAcross,
  );
}

class Player {
  private readonly wash = document.createElement("canvas");
  private readonly velocity: Float32Array;
  private readonly change: Float32Array;
  private readonly tracers: Tracer[] = [];
  private scale = 1;
  private ink = inks.dark;

  /** Draws the device on a ground from the next frame on. */
  setGround(ground: Ground): void {
    this.ink = inks[ground];
    this.wallLayer = null;
  }

  constructor(
    private readonly canvas: HTMLCanvasElement,
    private readonly recording: Recording,
  ) {
    const { flow } = recording.header;
    this.wash.width = flow.along;
    this.wash.height = flow.across;
    this.velocity = new Float32Array(flow.along * flow.across * 2);
    this.change = new Float32Array(flow.along * flow.across);
    const [, across, , halfAcross] = recording.header.fluid;
    for (let i = 0; i < 80; i += 1) {
      this.tracers.push({
        x: (Math.random() * 2 - 1) * reach,
        y: across - halfAcross + Math.random() * 20,
      });
    }
  }

  private wallLayer: HTMLCanvasElement | null = null;

  /**
   * The walls, as a picture the size of the stage that is drawn over the
   * run: their own surface, and one edge where they meet the fluid. The edge is
   * what is left of the walls' shape when the same shape, drawn a little
   * way off in every direction, is taken from it, so walls that overlap
   * share one outline.
   */
  private walls(device: DOMMatrix): HTMLCanvasElement {
    const { width, height } = this.canvas;
    if (this.wallLayer?.width === width && this.wallLayer.height === height) {
      return this.wallLayer;
    }
    const { header, sense } = this.recording;
    const [, across, , halfAcross] = header.fluid;
    const top = across - halfAcross;
    const edge = 1.5;
    const shape = (context: CanvasRenderingContext2D, dx = 0, dy = 0) => {
      context.setTransform(device);
      context.beginPath();
      for (const wall of header.walls) {
        rect(context, wall, sense);
      }
      // What lies beyond the channel's far wall and the trap's back wall,
      // which no box stands for.
      context.rect(-2 * reach, top - 2 * reach, 4 * reach, 2 * reach);
      context.rect(-2 * reach, across + halfAcross, 4 * reach, 2 * reach);
      context.setTransform(1, 0, 0, 1, dx, dy);
      context.fill();
    };
    const layer = (): [HTMLCanvasElement, CanvasRenderingContext2D] => {
      const canvas = document.createElement("canvas");
      canvas.width = width;
      canvas.height = height;
      return [canvas, canvas.getContext("2d") as CanvasRenderingContext2D];
    };

    const [inner, innerContext] = layer();
    shape(innerContext);
    innerContext.globalCompositeOperation = "destination-in";
    for (let turn = 0; turn < 8; turn += 1) {
      const angle = (turn * Math.PI) / 4;
      shape(innerContext, Math.cos(angle) * edge, Math.sin(angle) * edge);
    }

    const [outline, outlineContext] = layer();
    shape(outlineContext);
    outlineContext.setTransform(1, 0, 0, 1, 0, 0);
    outlineContext.globalCompositeOperation = "destination-out";
    outlineContext.drawImage(inner, 0, 0);
    outlineContext.globalCompositeOperation = "source-in";
    outlineContext.fillStyle = this.ink.wallEdge;
    outlineContext.fillRect(0, 0, width, height);

    const [walls, wallsContext] = layer();
    wallsContext.fillStyle = this.ink.walls;
    shape(wallsContext);
    wallsContext.setTransform(1, 0, 0, 1, 0, 0);
    wallsContext.drawImage(outline, 0, 0);
    this.wallLayer = walls;
    return walls;
  }

  // The flow at a place in the view, between the sites around it.
  private flowAt(x: number, y: number): readonly [number, number] {
    const { along, across } = this.recording.header.flow;
    const [column, row] = this.recording.site(x, y);
    const c = Math.min(along - 2, Math.max(0, Math.floor(column)));
    const r = Math.min(across - 2, Math.max(0, Math.floor(row)));
    const tx = Math.min(1, Math.max(0, column - c));
    const ty = Math.min(1, Math.max(0, row - r));
    const blend = (component: number) => {
      const at = (rr: number, cc: number) =>
        this.velocity[(rr * along + cc) * 2 + component] ?? 0;
      return (
        (at(r, c) * (1 - tx) + at(r, c + 1) * tx) * (1 - ty) +
        (at(r + 1, c) * (1 - tx) + at(r + 1, c + 1) * tx) * ty
      );
    };
    return [blend(0), blend(1)];
  }

  // Draws the run at a place in the recording, having moved the specks of
  // the medium on by `elapsed` of the run's time.
  // `presence` is how much of the colony and its mark on the flow is shown,
  // from none of it to all.
  draw(position: number, elapsed: number, presence = 1): number {
    const { canvas, recording } = this;
    const context = canvas.getContext("2d");
    const washContext = this.wash.getContext("2d");
    if (context === null || washContext === null) {
      return 0;
    }
    const { header, sense } = recording;
    const [, across, , halfAcross] = header.fluid;
    const top = across - halfAcross;
    // The view ends just past the trap's back wall.
    const depth = 2 * halfAcross - 1;
    const { width, height } = canvas;
    this.scale = Math.min(width / (2 * reach), (height * 0.94) / depth);
    const scale = this.scale;
    context.setTransform(1, 0, 0, 1, 0, 0);
    context.fillStyle = this.ink.walls;
    context.fillRect(0, 0, width, height);
    context.translate(width / 2, (height - depth * scale) / 2 - top * scale);
    context.scale(scale, scale);
    const origin = context.getTransform();

    context.beginPath();
    rect(context, header.fluid, sense);
    context.fillStyle = this.ink.fluid;
    context.fill();

    // The disturbance: a site of the flow to a pixel, smoothed as it is
    // drawn, on the scale the app gives it.
    const peak = recording.flow(position, this.velocity, this.change);
    const most = Math.max(peak, recording.referencePeak);
    const { flow } = header;
    const image = washContext.createImageData(flow.along, flow.across);
    for (let row = 0; row < flow.across; row += 1) {
      for (let column = 0; column < flow.along; column += 1) {
        // The slice is stored across the view first, and a mirrored view
        // reads its sites from the other end.
        const from = sense === 1 ? column : flow.along - 1 - column;
        image.data.set(
          changeColor(
            (this.change[row * flow.along + from] ?? 0) / most,
            this.ink.ground,
          ),
          (row * flow.along + column) * 4,
        );
      }
    }
    washContext.putImageData(image, 0, 0);
    const [spacingAlong, spacingAcross] = flow.spacing;
    const left =
      sense === 1
        ? flow.origin[0] - spacingAlong / 2
        : -(flow.origin[0] + (flow.along - 0.5) * spacingAlong);
    context.imageSmoothingEnabled = true;
    context.imageSmoothingQuality = "high";
    context.globalAlpha = presence;
    context.drawImage(
      this.wash,
      left,
      flow.origin[1] - spacingAcross / 2,
      flow.along * spacingAlong,
      flow.across * spacingAcross,
    );

    context.globalAlpha = 1;

    // The medium, as specks drawn out along the way they are going.
    context.lineCap = "round";
    context.lineWidth = 0.22;
    context.strokeStyle = this.ink.tracer;
    context.beginPath();
    for (const tracer of this.tracers) {
      const [u, v] = this.flowAt(tracer.x, tracer.y);
      tracer.x += u * elapsed;
      tracer.y += v * elapsed;
      if (Math.abs(tracer.x) > reach || Math.hypot(u, v) < 0.02) {
        tracer.x = -reach;
        tracer.y = top + Math.random() * 20;
        continue;
      }
      context.moveTo(tracer.x, tracer.y);
      context.lineTo(tracer.x - u * 0.09, tracer.y - v * 0.09);
    }
    context.stroke();

    // A cell is a capsule: its length is its cylinder's, and a cap of its
    // radius closes each end, which a round-ended stroke of its width draws.
    const girth = 2 * header.radius;
    const { outline } = this.ink;
    context.globalAlpha = presence;
    const count = recording.cells(position, (cell) => {
      const half = cell.length / 2;
      const dx = Math.cos(cell.angle) * half;
      const dy = Math.sin(cell.angle) * half;
      context.beginPath();
      context.moveTo(cell.x - dx, cell.y - dy);
      context.lineTo(cell.x + dx, cell.y + dy);
      if (outline !== null) {
        // The outline lies inside the cell's own width, so cells that touch
        // stay as close as they are.
        context.lineWidth = girth;
        context.strokeStyle = outline;
        context.stroke();
        context.lineWidth = girth - 0.16;
      } else {
        context.lineWidth = girth;
      }
      context.strokeStyle = levelColor(cell.growth);
      context.stroke();
    });

    context.globalAlpha = 1;
    context.setTransform(1, 0, 0, 1, 0, 0);
    context.drawImage(this.walls(origin), 0, 0);
    return count;
  }
}

export function DeviceStage() {
  const canvas = useRef<HTMLCanvasElement>(null);
  const [shown, setShown] = useState<{ cells: number; time: number } | null>(
    null,
  );
  const [range, setRange] = useState<[string, string]>(["", ""]);
  const [failed, setFailed] = useState(false);
  const { theme } = useTheme();
  // The ground the run is drawn on, and how a run that is showing takes a
  // new one.
  const ground = useRef<Ground>(theme);
  const regrounded = useRef<(() => void) | null>(null);

  useEffect(() => {
    ground.current = theme;
    regrounded.current?.();
  }, [theme]);

  useEffect(() => {
    const element = canvas.current;
    if (element === null) {
      return;
    }
    let frame = 0;
    let stopped = false;
    let visible = true;
    const still = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
    const observers: { disconnect(): void }[] = [];

    void fetch("/recordings/trap.bin")
      .then((response) => {
        if (!response.ok) {
          throw new Error(`the recording answered ${response.status}`);
        }
        return response.arrayBuffer();
      })
      .then((buffer) => {
        if (stopped) {
          return;
        }
        const recording = new Recording(buffer);
        const player = new Player(element, recording);
        player.setGround(ground.current);
        setRange([
          recording.header.growthMin.toFixed(2),
          recording.header.growthMax.toFixed(2),
        ]);
        const last = recording.frameCount - 1;
        const stepTime =
          recording.header.timeStep * recording.header.cellInterval;
        // With motion turned down, the full trap is shown, and holds still.
        // An address may ask for one moment of the run, to look at it.
        const asked = Number(
          new URLSearchParams(window.location.search).get("frame") ?? NaN,
        );
        const heldAt = Number.isFinite(asked)
          ? Math.min(last, Math.max(0, asked))
          : null;
        let position = heldAt ?? (still ? last : 0);
        let before = performance.now();
        let held = 0;
        let presence = 1;
        // How far the run that is playing has faded in.
        let arrived = 1;

        const show = (elapsed: number) => {
          const cells = player.draw(position, elapsed, presence);
          const time = recording.time(position);
          setShown((was) =>
            was !== null &&
            was.cells === cells &&
            was.time.toFixed(1) === time.toFixed(1)
              ? was
              : { cells, time },
          );
        };
        const fit = () => {
          const ratio = Math.min(window.devicePixelRatio || 1, 2);
          element.width = Math.round(element.clientWidth * ratio);
          element.height = Math.round(element.clientHeight * ratio);
          show(0);
        };
        regrounded.current = () => {
          player.setGround(ground.current);
          show(0);
        };
        const resized = new ResizeObserver(fit);
        resized.observe(element);
        observers.push(resized);
        if (still || heldAt !== null) {
          return;
        }
        const seen = new IntersectionObserver(([entry]) => {
          visible = entry?.isIntersecting ?? true;
        });
        seen.observe(element);
        observers.push(seen);

        const tick = (now: number) => {
          frame = requestAnimationFrame(tick);
          // A tab that was away comes back to the moment it left.
          const seconds = Math.min(0.1, (now - before) / 1000);
          before = now;
          if (!visible || document.hidden) {
            return;
          }
          if (position >= last) {
            // The full trap is held, and then fades away. An ease at both
            // ends of the fade keeps it from starting or stopping abruptly.
            held += seconds;
            const gone = Math.min(
              1,
              Math.max(0, (held - holdSeconds) / fadeOutSeconds),
            );
            presence = 1 - gone * gone * (3 - 2 * gone);
            if (gone >= 1) {
              position = 0;
              held = 0;
              arrived = 0;
            }
          } else {
            position = Math.min(last, position + seconds * framesPerSecond);
            arrived = Math.min(1, arrived + seconds / fadeInSeconds);
            presence = arrived * arrived * (3 - 2 * arrived);
          }
          show(seconds * framesPerSecond * stepTime);
        };
        frame = requestAnimationFrame(tick);
      })
      .catch(() => setFailed(true));

    return () => {
      stopped = true;
      regrounded.current = null;
      cancelAnimationFrame(frame);
      for (const observer of observers) {
        observer.disconnect();
      }
    };
  }, []);

  return (
    <div className="relative overflow-hidden rounded-panel bg-stage shadow-float">
      <canvas
        ref={canvas}
        role="img"
        aria-label="A microfluidic trap seen from above. A colony of rod-shaped cells grows from one cell until it fills the trap and spills into the channel, where the flow carries cells to the outlet."
        className="block aspect-[4/3] w-full sm:aspect-[16/10]"
      />
      {shown === null ? (
        <p className="absolute inset-0 grid place-items-center text-[13px] text-stage-muted">
          {failed ? "The recording could not be loaded." : "Loading the run"}
        </p>
      ) : (
        <>
          <div className="pointer-events-none absolute bottom-[7%] left-[4.5%] flex gap-6">
            <Stat onStage label="Cells" value={String(shown.cells)} />
            <Stat onStage label="Time" value={shown.time.toFixed(1)} />
          </div>
          <div className="pointer-events-none absolute right-[4.5%] bottom-[7%] flex w-[27%] flex-col gap-2.5 text-[11.5px] text-stage-muted [&_span]:text-stage-muted">
            <div>
              <div className="mb-1">Growth rate</div>
              <ColorRamp
                label="Growth rate"
                minimum={range[0]}
                maximum={range[1]}
              />
            </div>
            <div>
              <div className="mb-1">Flow disturbance</div>
              <ColorRamp
                ramp="change"
                label="Flow disturbance"
                minimum="0"
                maximum="Most"
              />
            </div>
          </div>
        </>
      )}
      {/* The run is playing: its progress line, in the brand's gradient. */}
      <div
        aria-hidden
        className="absolute bottom-0 left-0 h-0.5 w-full animate-progress bg-[image:var(--ms-gradient)] bg-[length:200%_100%]"
      />
    </div>
  );
}
