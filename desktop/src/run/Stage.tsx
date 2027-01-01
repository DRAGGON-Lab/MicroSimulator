// The stage: the colony in three dimensions, drawn by the renderer the
// viewer package holds.

import { type Theme, useTheme } from "@microsimulator/ui";
import { mapCellColors, type ColorMapping } from "../viewer/color.ts";
import { ColonyViewer, type StagePalette } from "../viewer/colony-viewer.ts";
import {
  mapCompositeSignals,
  type CompositeChannelConfig,
  type CompositeChannelLegend,
} from "../viewer/composite-color.ts";
import {
  flowSlice,
  type FlowSlice,
  type VectorDisplay,
} from "../viewer/flow-field.ts";
import {
  signalSlice,
  sliceDimension,
  type SignalSlice,
} from "../viewer/grid.ts";
import {
  resolveScalarRange,
  type ResolvedScalarRange,
} from "../viewer/scalar-range.ts";
import type {
  SceneCell,
  SceneFrame,
  SceneSignalGrid,
} from "../viewer/scene.ts";
import { useEffect, useRef } from "react";

import {
  channelDisplay,
  rangeOf,
  type ChannelGroup,
  type Display,
} from "../app/controller.ts";

// The stage in each theme: in the navy of the brand and lit from the side in
// its blue, or on the paper of the light theme with the device in slate.
const palettes: Record<Theme, StagePalette> = {
  dark: {
    ground: "dark",
    background: 0x040812,
    gridCenter: 0x2b3b62,
    gridLines: 0x131d38,
    fillLight: 0x4aa8ff,
    wall: 0xd7e8e3,
    chamber: 0xcfdcea,
    wallEdge: 0x9adbc8,
    deviceOpacity: 1,
    signalOpacity: 0.74,
    highlight: 0xffffff,
    viewCube: {
      background: 0x0b1326,
      face: 0x16213f,
      corner: 0x2b3b62,
      hover: 0x1f5fd6,
      edge: 0x3ea2ff,
      label: 0xeaf0fb,
      axisLabel: 0x3ea2ff,
    },
  },
  light: {
    ground: "light",
    background: 0xf7f9fd,
    gridCenter: 0xc3cddf,
    gridLines: 0xe2e8f3,
    fillLight: 0x9cc4ff,
    wall: 0x9fb0d4,
    chamber: 0xb4c3e2,
    wallEdge: 0x8496bd,
    deviceOpacity: 0.7,
    signalOpacity: 0.5,
    highlight: 0x071735,
    viewCube: {
      background: 0xffffff,
      face: 0xedf1f8,
      corner: 0xc3cddf,
      hover: 0x9dbcff,
      edge: 0x0b45ff,
      label: 0x071735,
      axisLabel: 0x0b45ff,
    },
  },
};

// What the flow over the slice comes to, for the legend beside it.
export interface FlowLegend {
  // The greatest speed in the slice's plane.
  peakSpeed: number;
  // The greatest change since the run began, and when that was.
  peakChange: number;
  since: number;
  // The change the warmest color of the disturbance stands for.
  changeScale: number;
}

// The colors and ranges a display gives a frame, for the legends beside it.
export interface Legends {
  cells: ColorMapping;
  signal: ResolvedScalarRange | null;
  signals: readonly CompositeChannelLegend[];
  // Null when the frame carries no flow.
  flow: FlowLegend | null;
}

// The slice a display shows of a frame's signal grid: the one asked for, held
// inside the grid, or the middle one.
export function shownSlice(scene: SceneFrame, display: Display): number {
  if (scene.signalGrid === null) {
    return 0;
  }
  const last = sliceDimension(scene.signalGrid, display.signalAxis) - 1;
  return Math.min(display.signalSlice ?? Math.floor(last / 2), last);
}

// The channels a composite blends, as the renderer's color mapping takes them.
function compositeOf(
  display: Display,
  group: ChannelGroup,
  count: number,
): CompositeChannelConfig[] {
  return Array.from({ length: count }, (_, index) => ({
    index,
    ...channelDisplay(display, group, index),
    range: rangeOf(display, group, index),
  }));
}

// The flow as it was when a run took the stage, which a later flow is
// compared with.
interface FlowReference {
  time: number;
  grid: SceneSignalGrid;
  vectorSlice: { key: string; field: FlowSlice } | null;
  // A slice at rest at first takes its scale from the first flow it shows.
  vectorScales: Map<string, number>;
}

export interface StageHandle {
  fit(): void;
  clearSelection(): void;
}

export function Stage({
  sessionId,
  scene,
  display,
  onSelect,
  onLegends,
  handle,
}: {
  // Changes when another run takes the stage, which the camera then frames.
  sessionId: number;
  scene: SceneFrame;
  display: Display;
  onSelect: (cell: SceneCell | null) => void;
  onLegends: (legends: Legends) => void;
  handle: React.RefObject<StageHandle | null>;
}) {
  const host = useRef<HTMLDivElement>(null);
  const cube = useRef<HTMLDivElement>(null);
  const viewer = useRef<ColonyViewer | null>(null);
  const shown = useRef(0);
  const reference = useRef<FlowReference | null>(null);
  const select = useRef(onSelect);
  select.current = onSelect;
  const { theme } = useTheme();
  const worn = useRef(theme);
  worn.current = theme;

  useEffect(() => {
    if (host.current === null || cube.current === null) {
      return;
    }
    const made = new ColonyViewer(
      host.current,
      cube.current,
      (cell) => select.current(cell),
      palettes[worn.current],
    );
    viewer.current = made;
    handle.current = {
      fit: () => made.fitColony(),
      clearSelection: () => made.selectCell(null),
    };
    return () => {
      made.dispose();
      viewer.current = null;
      handle.current = null;
      shown.current = 0;
      reference.current = null;
    };
  }, [handle]);

  // A change of theme recolors the stage where it stands. What is drawn on
  // the ground is set again by the effect below, which also follows the theme.
  useEffect(() => {
    viewer.current?.setPalette(palettes[theme]);
  }, [theme]);

  useEffect(() => {
    const drawn = viewer.current;
    if (drawn === null) {
      return;
    }
    const fresh = shown.current !== sessionId;
    if (fresh) {
      drawn.beginDataset();
      shown.current = sessionId;
    }
    drawn.setFrame(scene, fresh, display.matrix);
    drawn.setDeviceVisible(display.deviceVisible);

    const speciesIndex = Math.min(
      display.speciesChannel,
      Math.max(scene.speciesCount - 1, 0),
    );
    const cells = mapCellColors(scene, {
      mode:
        scene.speciesCount === 0 &&
        (display.colorMode === "species" || display.colorMode === "composite")
          ? "cell-type"
          : display.colorMode,
      speciesIndex,
      range: rangeOf(display, "species", speciesIndex),
      compositeChannels: compositeOf(display, "species", scene.speciesCount),
    });
    drawn.setCellColors(cells.colors);

    const grid = scene.signalGrid;
    const index = shownSlice(scene, display);
    let signal: ResolvedScalarRange | null = null;
    let signals: readonly CompositeChannelLegend[] = [];
    if (grid === null) {
      drawn.setSignalSlice(null);
    } else if (display.signalMode === "composite") {
      const slices = new Map<number, SignalSlice>();
      const sliceOf = (channel: number): SignalSlice => {
        let held = slices.get(channel);
        if (held === undefined) {
          held = signalSlice(grid, channel, display.signalAxis, index);
          slices.set(channel, held);
        }
        return held;
      };
      const outline = sliceOf(0);
      const mapping = mapCompositeSignals(
        scene,
        outline.values.length,
        (channel) => sliceOf(channel).values,
        compositeOf(display, "signals", grid.signalCount),
        theme,
      );
      drawn.setSignalComposite(
        display.signalVisible ? outline : null,
        mapping.colors,
      );
      signals = mapping.channels;
    } else {
      const channel = Math.min(display.signalChannel, grid.signalCount - 1);
      const slice = signalSlice(grid, channel, display.signalAxis, index);
      const range = rangeOf(display, "signals", channel);
      signal = resolveScalarRange(slice.values, range);
      drawn.setSignalSlice(display.signalVisible ? slice : null, range);
    }

    // The flow is compared with the flow of the frame a run began with, on
    // the same lattice.
    let flow: FlowLegend | null = null;
    if (fresh) {
      reference.current = null;
    }
    const held = reference.current;
    if (!grid?.velocityFaces) {
      // A frame without the flow leaves what the run began with in place.
    } else if (
      held === null ||
      scene.time < held.time ||
      grid.shape.some(
        (size, axis) =>
          size !== held.grid.shape[axis] ||
          grid.origin[axis] !== held.grid.origin[axis] ||
          grid.spacing[axis] !== held.grid.spacing[axis],
      )
    ) {
      reference.current = {
        time: scene.time,
        grid,
        vectorSlice: null,
        vectorScales: new Map(),
      };
    }
    const began = reference.current;
    if (!grid?.velocityFaces || began === null || display.flowMode === "off") {
      drawn.setFlowSlice(null, 0);
    } else {
      const field = flowSlice(
        grid,
        display.signalAxis,
        index,
        display.flowMode === "change" ? began.grid.velocityFaces : undefined,
      );
      let vectors: VectorDisplay | null = null;
      if (display.flowMode === "vector") {
        const key = `${display.signalAxis}:${index}`;
        if (began.vectorSlice?.key !== key) {
          began.vectorSlice = {
            key,
            field: flowSlice(began.grid, display.signalAxis, index),
          };
        }
        const baseline = began.vectorSlice.field;
        const scaleSpeed =
          baseline.peakSpeed || began.vectorScales.get(key) || field.peakSpeed;
        if (!baseline.peakSpeed && scaleSpeed) {
          began.vectorScales.set(key, scaleSpeed);
        }
        vectors = {
          reference: baseline,
          scaleSpeed,
          gain: display.vectorGain,
        };
      }
      drawn.setFlowSlice(field, scene.time, vectors);
      flow = {
        peakSpeed: field.peakSpeed,
        peakChange: field.peakChange,
        since: began.time,
        changeScale: field.changeScale,
      };
    }
    if (grid?.velocityFaces && flow === null) {
      flow = {
        peakSpeed: 0,
        peakChange: 0,
        since: began?.time ?? 0,
        changeScale: 0,
      };
    }
    onLegends({ cells, signal, signals, flow });
  }, [sessionId, scene, display, onLegends, theme]);

  return (
    <div className="stage relative size-full bg-stage">
      <div ref={host} className="absolute inset-0" />
      <div
        ref={cube}
        className="view-cube"
        aria-label="Camera orientation: click a face to look from it, or drag to orbit"
      />
    </div>
  );
}
