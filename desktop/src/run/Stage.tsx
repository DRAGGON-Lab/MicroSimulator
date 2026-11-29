// The stage: the colony in three dimensions, drawn by the renderer the
// viewer package holds.

import { mapCellColors, type ColorMapping } from "@microsimulator/viewer/color";
import {
  ColonyViewer,
  type StagePalette,
} from "@microsimulator/viewer/colony-viewer";
import { signalSlice, sliceDimension } from "@microsimulator/viewer/grid";
import {
  resolveScalarRange,
  type ResolvedScalarRange,
} from "@microsimulator/viewer/scalar-range";
import type { SceneCell, SceneFrame } from "@microsimulator/viewer/scene";
import { useEffect, useRef } from "react";

import type { Display } from "../app/controller.ts";

// The stage in the navy of the brand, lit from the side in its blue.
const palette: StagePalette = {
  background: 0x040812,
  gridCenter: 0x2b3b62,
  gridLines: 0x131d38,
  fillLight: 0x4aa8ff,
  viewCube: {
    background: 0x0b1326,
    face: 0x16213f,
    corner: 0x2b3b62,
    hover: 0x1f5fd6,
    edge: 0x3ea2ff,
    label: 0xeaf0fb,
    axisLabel: 0x3ea2ff,
  },
};

// The colors and ranges a display gives a frame, for the legends beside it.
export interface Legends {
  cells: ColorMapping;
  signal: ResolvedScalarRange | null;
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
  const select = useRef(onSelect);
  select.current = onSelect;

  useEffect(() => {
    if (host.current === null || cube.current === null) {
      return;
    }
    const made = new ColonyViewer(
      host.current,
      cube.current,
      (cell) => select.current(cell),
      palette,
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
    };
  }, [handle]);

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
    drawn.setFrame(scene, fresh);
    drawn.setDeviceVisible(display.deviceVisible);

    const cells = mapCellColors(scene, {
      mode:
        display.colorMode === "species" && scene.speciesCount === 0
          ? "cell-type"
          : display.colorMode,
      speciesIndex: Math.min(
        display.speciesChannel,
        Math.max(scene.speciesCount - 1, 0),
      ),
    });
    drawn.setCellColors(cells.colors);

    let signal: ResolvedScalarRange | null = null;
    if (scene.signalGrid === null) {
      drawn.setSignalSlice(null);
    } else {
      const slice = signalSlice(
        scene.signalGrid,
        Math.min(display.signalChannel, scene.signalGrid.signalCount - 1),
        display.signalAxis,
        shownSlice(scene, display),
      );
      signal = resolveScalarRange(slice.values);
      drawn.setSignalSlice(display.signalVisible ? slice : null);
    }
    onLegends({ cells, signal });
  }, [sessionId, scene, display, onLegends]);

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
