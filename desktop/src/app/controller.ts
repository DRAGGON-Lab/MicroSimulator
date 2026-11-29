// What the app holds and does: one open document, the run of it, and the
// frame on the stage.

import {
  normalizeDocument,
  parseDocument,
  resolveDocument,
  validateDocument,
  type DocumentIssue,
  type Model,
  type Run,
} from "@microsimulator/model";
import type { ColorMode } from "@microsimulator/viewer/color";
import type { SliceAxis } from "@microsimulator/viewer/grid";
import { useCallback, useEffect, useRef, useState } from "react";

import { formatReal } from "../run/format.ts";
import {
  EngineError,
  type BackendKind,
  type EngineInfo,
  type Frame,
  type Platform,
  type SessionState,
} from "../engine/index.ts";

// The document a person has open, as text and as what it holds.
export interface OpenDocument {
  // The file it was read from, or null for one that has no file yet.
  path: string | null;
  // The Model or Run as written, before any default is filled in.
  document: Model | Run;
  // The one run the document describes, with every default written out.
  run: Run;
  issues: DocumentIssue[];
}

// What a person sets for a run before it starts.
export interface RunSettings {
  seed: string;
  timeStep: string;
  stopSteps: string;
  stopCells: string;
  backend: BackendKind;
  stepsPerFrame: string;
}

// How the stage shows a frame.
export interface Display {
  colorMode: ColorMode;
  speciesChannel: number;
  deviceVisible: boolean;
  signalVisible: boolean;
  signalChannel: number;
  signalAxis: SliceAxis;
  // The slice along the axis, or null for the middle one.
  signalSlice: number | null;
}

export const defaultDisplay: Display = {
  colorMode: "cell-type",
  speciesChannel: 0,
  deviceVisible: true,
  signalVisible: true,
  signalChannel: 0,
  signalAxis: "z",
  signalSlice: null,
};

export interface Session {
  // Counts the runs started, so that the stage knows a new one from a frame
  // of the same.
  id: number;
  state: SessionState;
  frame: Frame;
}

function settingsOf(run: Run): RunSettings {
  const spec = run.spec;
  const step = spec.timeStep ?? spec.model?.spec?.numerics?.timeStep;
  return {
    seed: spec.seed ?? "0",
    timeStep: step === undefined ? "" : formatReal(step),
    stopSteps: spec.stop?.steps === undefined ? "" : String(spec.stop.steps),
    stopCells:
      spec.stop?.cellCount === undefined ? "" : String(spec.stop.cellCount),
    backend: spec.backend?.type ?? "CPU",
    stepsPerFrame: "1",
  };
}

// The run a person's settings make of a document's run, or what is wrong
// with the settings.
export function runWith(run: Run, settings: RunSettings): Run | string {
  const count = (text: string, name: string, least: number) => {
    if (text.trim() === "") {
      return undefined;
    }
    const value = Number(text);
    if (!Number.isSafeInteger(value) || value < least) {
      throw new Error(`${name} is a whole number of at least ${least}`);
    }
    return value;
  };
  try {
    if (!/^(0|[1-9][0-9]{0,19})$/.test(settings.seed.trim())) {
      throw new Error("A seed is a whole number that is not negative");
    }
    const timeStep = Number(settings.timeStep);
    if (settings.timeStep.trim() === "" || !(timeStep > 0)) {
      throw new Error(
        settings.timeStep.trim() === ""
          ? "Give the run a time step: this model states none"
          : "A time step is a number above zero",
      );
    }
    const steps = count(settings.stopSteps, "Stop after steps", 0);
    const cellCount = count(settings.stopCells, "Stop at cells", 1);
    const { stop: _, ...spec } = run.spec;
    return {
      ...run,
      spec: {
        ...spec,
        seed: settings.seed.trim(),
        timeStep,
        backend: { ...run.spec.backend, type: settings.backend },
        ...(steps === undefined && cellCount === undefined
          ? {}
          : {
              stop: {
                ...(steps === undefined ? {} : { steps }),
                ...(cellCount === undefined ? {} : { cellCount }),
              },
            }),
      },
    } as Run;
  } catch (thrown) {
    return (thrown as Error).message;
  }
}

function describe(thrown: unknown): string {
  return thrown instanceof Error ? thrown.message : String(thrown);
}

// Reads the text of a Model or Run document.
export function readDocument(text: string, path: string | null): OpenDocument {
  const document = parseDocument(text) as unknown as Model | Run;
  const kind = (document as { kind?: unknown }).kind;
  if (kind !== "Model" && kind !== "Run") {
    throw new Error("The file holds no Model and no Run");
  }
  normalizeDocument(document);
  return {
    path,
    document,
    run: resolveDocument(document),
    issues: validateDocument(document),
  };
}

export interface Controller {
  info: EngineInfo | null;
  open: OpenDocument | null;
  settings: RunSettings | null;
  session: Session | null;
  playing: boolean;
  busy: boolean;
  display: Display;
  // What last went wrong, until it is dismissed.
  problem: string | null;

  openText(text: string, path: string | null): void;
  openFile(): Promise<void>;
  openCheckpoint(): Promise<void>;
  closeDocument(): Promise<void>;
  changeSettings(change: Partial<RunSettings>): void;
  changeDisplay(change: Partial<Display>): void;
  start(): Promise<void>;
  play(): void;
  pause(): void;
  step(): Promise<void>;
  reset(): Promise<void>;
  saveCheckpoint(): Promise<void>;
  dismissProblem(): void;
}

export function useController({ engine, files }: Platform): Controller {
  const [info, setInfo] = useState<EngineInfo | null>(null);
  const [open, setOpen] = useState<OpenDocument | null>(null);
  const [settings, setSettings] = useState<RunSettings | null>(null);
  const [session, setSession] = useState<Session | null>(null);
  const [playing, setPlaying] = useState(false);
  const [busy, setBusy] = useState(false);
  const [display, setDisplay] = useState(defaultDisplay);
  const [problem, setProblem] = useState<string | null>(null);
  const sessions = useRef(0);
  const playingRef = useRef(false);
  const stepsPerFrame = useRef(1);

  useEffect(() => {
    engine.info().then(setInfo, (thrown) => setProblem(describe(thrown)));
  }, [engine]);

  // Runs one thing at a time against the engine, and reports what it throws.
  const attempt = useCallback(async (work: () => Promise<void>) => {
    setBusy(true);
    try {
      await work();
      setProblem(null);
    } catch (thrown) {
      playingRef.current = false;
      setPlaying(false);
      setProblem(describe(thrown));
    } finally {
      setBusy(false);
    }
  }, []);

  const stop = useCallback(() => {
    playingRef.current = false;
    setPlaying(false);
  }, []);

  const adopt = useCallback(
    async (state: SessionState) => {
      const frame = await engine.frame({ playing: playingRef.current });
      setSession((current) =>
        current === null ? current : { ...current, state, frame },
      );
    },
    [engine],
  );

  const begin = useCallback(
    async (state: SessionState) => {
      const frame = await engine.frame({ playing: false });
      sessions.current += 1;
      setSession({ id: sessions.current, state, frame });
      setDisplay(defaultDisplay);
    },
    [engine],
  );

  const show = useCallback(
    async (next: OpenDocument) => {
      stop();
      await engine.close();
      setSession(null);
      setOpen(next);
      setSettings(settingsOf(next.run));
    },
    [engine, stop],
  );

  const openText = useCallback(
    (text: string, path: string | null) => {
      void attempt(async () => show(readDocument(text, path)));
    },
    [attempt, show],
  );

  const openFile = useCallback(
    () =>
      attempt(async () => {
        const path = await files.chooseToOpen("document");
        if (path !== null) {
          await show(readDocument(await files.readText(path), path));
        }
      }),
    [attempt, files, show],
  );

  const openCheckpoint = useCallback(
    () =>
      attempt(async () => {
        const path = await files.chooseToOpen("checkpoint");
        if (path === null) {
          return;
        }
        stop();
        const opened = await engine.load(path, {});
        const next = readDocument(opened.runDocument, null);
        setOpen(next);
        setSettings(settingsOf(next.run));
        await begin(opened.state);
      }),
    [attempt, begin, engine, files, stop],
  );

  const closeDocument = useCallback(
    () =>
      attempt(async () => {
        stop();
        await engine.close();
        setSession(null);
        setOpen(null);
        setSettings(null);
      }),
    [attempt, engine, stop],
  );

  const start = useCallback(
    () =>
      attempt(async () => {
        if (open === null || settings === null) {
          return;
        }
        stop();
        const run = runWith(open.run, settings);
        if (typeof run === "string") {
          throw new Error(run);
        }
        const opened = await engine.open(JSON.stringify(run), {});
        await begin(opened.state);
      }),
    [attempt, begin, engine, open, settings, stop],
  );

  const step = useCallback(
    () => attempt(async () => adopt(await engine.step(1))),
    [adopt, attempt, engine],
  );

  const reset = useCallback(
    () =>
      attempt(async () => {
        stop();
        await adopt(await engine.reset());
      }),
    [adopt, attempt, engine, stop],
  );

  // While playing, each turn asks for a batch of steps and then a frame, so
  // that a slow model slows the frames and never queues work.
  const play = useCallback(() => {
    if (playingRef.current || session === null) {
      return;
    }
    playingRef.current = true;
    setPlaying(true);
    const turn = async () => {
      try {
        while (playingRef.current) {
          const state = await engine.step(stepsPerFrame.current);
          await adopt(state);
          if (state.stopReached) {
            stop();
          }
          await new Promise((resolve) => requestAnimationFrame(resolve));
        }
      } catch (thrown) {
        stop();
        // A run that was closed while a turn was under way is no problem.
        if (!(thrown instanceof EngineError && thrown.kind === "noSession")) {
          setProblem(describe(thrown));
        }
      }
    };
    void turn();
  }, [adopt, engine, session, stop]);

  const saveCheckpoint = useCallback(
    () =>
      attempt(async () => {
        const name = open?.run.metadata.name ?? "run";
        const path = await files.chooseToSave("checkpoint", `${name}.json`);
        if (path !== null) {
          // The dialog has already asked before replacing a file.
          await engine.save(path, true);
        }
      }),
    [attempt, engine, files, open],
  );

  const changeSettings = useCallback((change: Partial<RunSettings>) => {
    setSettings((current) => {
      const next = current === null ? current : { ...current, ...change };
      const batch = Number(next?.stepsPerFrame);
      stepsPerFrame.current =
        Number.isSafeInteger(batch) && batch >= 1 ? Math.min(batch, 1000) : 1;
      return next;
    });
  }, []);

  const changeDisplay = useCallback((change: Partial<Display>) => {
    setDisplay((current) => ({ ...current, ...change }));
  }, []);

  useEffect(() => stop, [stop]);

  return {
    info,
    open,
    settings,
    session,
    playing,
    busy,
    display,
    problem,
    openText,
    openFile,
    openCheckpoint,
    closeDocument,
    changeSettings,
    changeDisplay,
    start,
    play,
    pause: stop,
    step,
    reset,
    saveCheckpoint,
    dismissProblem: () => setProblem(null),
  };
}
