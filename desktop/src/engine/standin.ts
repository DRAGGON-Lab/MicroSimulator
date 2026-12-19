// A stand-in for the engine, for a browser and for tests, where no engine is
// linked. It draws a colony that elongates and divides along a line by a
// fixed rule. It shows the interface at work and computes no model.

import {
  DocumentError,
  resolveDocument,
  type Run,
} from "@microsimulator/model";
import type { SceneCell, SceneFrame } from "../viewer/scene.ts";

import {
  EngineError,
  type Engine,
  type Files,
  type Frame,
  type Opened,
  type SessionState,
} from "./engine.ts";

interface Colony {
  run: Run;
  timeStep: number;
  completedSteps: number;
  revision: number;
  nextId: number;
  cells: SceneCell[];
}

const grid = { shape: [16, 8, 1] as const, spacing: 4 };

function founders(): SceneCell[] {
  return [
    {
      id: "1",
      parentId: null,
      slot: 0,
      position: [0, 0, 0],
      direction: [1, 0, 0],
      length: 2,
      radius: 0.5,
      growthRate: 1,
      cellType: 0,
      fixed: false,
      species: [0.25],
    },
  ];
}

function advance(colony: Colony): void {
  const grown = colony.cells.flatMap((cell): SceneCell[] => {
    const length = cell.length * (1 + cell.growthRate * colony.timeStep);
    if (length < 4) {
      return [{ ...cell, length }];
    }
    const half = length / 2 - cell.radius;
    return [-1, 1].map((side) => ({
      ...cell,
      id: String((colony.nextId += 1)),
      parentId: cell.id,
      length: half,
      species: [Math.min(1, (cell.species[0] ?? 0) + 0.05)],
      position: [cell.position[0] + (side * length) / 4, cell.position[1], 0],
    }));
  });
  // Cells lie end to end along x, in order.
  let edge = -grown.reduce((sum, cell) => sum + cell.length + 1, 0) / 2;
  colony.cells = grown.map((cell, slot) => {
    const center = edge + (cell.length + 1) / 2;
    edge += cell.length + 1;
    return { ...cell, slot, position: [center, 0, 0] };
  });
  colony.completedSteps += 1;
}

function sceneOf(colony: Colony, velocity: boolean): SceneFrame {
  const [width, height] = grid.shape;
  const levels = new Float32Array(width * height);
  for (let x = 0; x < width; x += 1) {
    for (let y = 0; y < height; y += 1) {
      const distance = Math.hypot(x - width / 2, (y - height / 2) * 2);
      levels[x * height + y] = Math.max(
        0,
        1 - distance / (2 + colony.cells.length),
      );
    }
  }
  const open = { kind: "no_flux", values: [] } as const;
  return {
    time: colony.completedSteps * colony.timeStep,
    backend: {
      kind: "cpu",
      name: "stand-in",
      device: "browser",
      deviceIndex: 0,
      native: false,
    },
    speciesCount: 1,
    channelMetadata: { species: ["reporter"], signals: ["signal"] },
    cells: colony.cells,
    // The stand-in rods elongate freely, without compression.
    biomass: colony.cells.reduce(
      (total, { length, radius }) =>
        total + Math.PI * radius ** 2 * (length + 2 * radius),
      0,
    ),
    constraints: { planes: [], spheres: [], boxes: [], cylinders: [] },
    signalGrid: {
      signalCount: 1,
      shape: [width, height, 1],
      origin: [
        (-width * grid.spacing) / 2,
        (-height * grid.spacing) / 2,
        -grid.spacing / 2,
      ],
      spacing: [grid.spacing, grid.spacing, grid.spacing],
      boundaries: {
        xLower: open,
        xUpper: open,
        yLower: open,
        yUpper: open,
        zLower: open,
        zUpper: open,
      },
      levels,
      // A flow along x that quickens as the colony grows.
      ...(velocity
        ? {
            velocityFaces: [
              new Float32Array((width + 1) * height).fill(
                1 + colony.cells.length / 10,
              ),
              new Float32Array(width * (height + 1)),
              new Float32Array(width * height * 2),
            ] as const,
          }
        : {}),
    },
  };
}

export function standInEngine(): Engine {
  let colony: Colony | null = null;

  const held = (): Colony => {
    if (colony === null) {
      throw new EngineError("noSession", "no run is open");
    }
    return colony;
  };
  const stateOf = (current: Colony): SessionState => {
    const stop = current.run.spec.stop ?? {};
    return {
      completedSteps: current.completedSteps,
      revision: current.revision,
      cellCount: current.cells.length,
      time: current.completedSteps * current.timeStep,
      timeStep: current.timeStep,
      stopReached:
        (stop.steps !== undefined && current.completedSteps >= stop.steps) ||
        (stop.cellCount !== undefined &&
          current.cells.length >= stop.cellCount),
    };
  };
  const start = (document: string): Opened => {
    let run: Run;
    try {
      run = resolveDocument(JSON.parse(document));
    } catch (thrown) {
      throw new EngineError("invalidDocument", String(thrown));
    }
    const timeStep =
      run.spec.timeStep ?? run.spec.model.spec?.numerics?.timeStep;
    if (timeStep === undefined) {
      throw new EngineError(
        "invalidDocument",
        "neither the run nor its model states a time step; give one",
      );
    }
    run.spec.timeStep = timeStep;
    colony = {
      run,
      timeStep,
      completedSteps: 0,
      revision: 0,
      nextId: 1,
      cells: founders(),
    };
    return { state: stateOf(colony), runDocument: JSON.stringify(run) };
  };

  return {
    info: async () => ({
      version: "stand-in",
      backends: [{ kind: "CPU", available: true, deviceCount: 1 }],
      simulates: false,
    }),
    // The form of the document alone. Only an engine knows whether the model
    // it states can be built.
    validate: async (document) => {
      try {
        resolveDocument(JSON.parse(document));
        return [];
      } catch (thrown) {
        if (thrown instanceof DocumentError) {
          return [{ path: thrown.path, message: thrown.reason }];
        }
        throw thrown;
      }
    },
    open: async (document) => start(document),
    load: async () => {
      throw new EngineError("io", "the stand-in engine reads no checkpoints");
    },
    close: async () => {
      colony = null;
    },
    step: async (steps) => {
      const current = held();
      for (let step = 0; step < steps; step += 1) {
        advance(current);
      }
      current.revision += steps > 0 ? 1 : 0;
      return stateOf(current);
    },
    reset: async () => {
      const current = held();
      current.cells = founders();
      current.completedSteps = 0;
      current.nextId = 1;
      current.revision += 1;
      return stateOf(current);
    },
    frame: async (velocity): Promise<Frame> => {
      const current = held();
      return {
        revision: current.revision,
        completedSteps: current.completedSteps,
        scene: sceneOf(current, velocity),
      };
    },
    save: async () => {
      throw new EngineError("io", "the stand-in engine writes no checkpoints");
    },
  };
}

// Files held in memory, with a fixed answer to every dialog.
export function standInFiles(initial: Record<string, string> = {}): Files & {
  held: Map<string, string>;
  next: string | null;
} {
  const held = new Map(Object.entries(initial));
  const files = {
    held,
    next: null as string | null,
    chooseToOpen: async () => files.next,
    chooseToSave: async () => files.next,
    chooseFolder: async () => files.next,
    list: async (folder: string) =>
      [...held.entries()]
        .filter(([path]) => path.startsWith(`${folder}/`))
        .map(([path, text]) => ({
          relativePath: path.slice(folder.length + 1),
          size: new TextEncoder().encode(text).length,
        })),
    readBytes: async (path: string) => {
      const text = held.get(path);
      if (text === undefined) {
        throw new EngineError("io", `${path}: no such file`);
      }
      return new TextEncoder().encode(text).buffer as ArrayBuffer;
    },
    readText: async (path: string) => {
      const text = held.get(path);
      if (text === undefined) {
        throw new EngineError("io", `${path}: no such file`);
      }
      return text;
    },
    writeText: async (path: string, text: string) => {
      held.set(path, text);
    },
  };
  return files;
}
