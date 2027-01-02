// What the app holds and does: one open document, the run of it, and the
// frame on the stage.

import type { JsonValue, Model, Run } from "@microsimulator/model";
import { defaultMatrixDisplay, type MatrixDisplay } from "../viewer/matrix.ts";
import type { ColorMode } from "../viewer/color.ts";
import { initialFlowSlice, type SliceAxis } from "../viewer/grid.ts";
import type { ScalarRangeConfig } from "../viewer/scalar-range.ts";
import { useCallback, useEffect, useRef, useState } from "react";

import { fileName } from "./format.ts";
import { openRecording, readScene, type Viewing } from "./viewing.ts";

import {
  describe,
  documentText,
  modelOf,
  newModel,
  readDocument,
  setAt,
  type ModelResource,
  type OpenDocument,
  type Path,
} from "../document/document.ts";
import {
  EngineError,
  type BackendKind,
  type EngineInfo,
  type Frame,
  type Platform,
  type SessionState,
} from "../engine/index.ts";

// What a person sets for a run before it starts. A number that is left out
// is not stated.
export interface RunSettings {
  seed: string;
  timeStep: number | undefined;
  stopSteps: number | undefined;
  stopCells: number | undefined;
  backend: BackendKind;
  stepsPerFrame: number;
}

// How one channel of a composite is shown.
export interface ChannelDisplay {
  enabled: boolean;
  // A six-digit hexadecimal color.
  tint: string;
}

export type ChannelGroup = "species" | "signals";

// How the stage shows a frame.
export interface Display {
  matrix: MatrixDisplay;
  colorMode: ColorMode;
  speciesChannel: number;
  deviceVisible: boolean;
  signalVisible: boolean;
  // Whether the slice shows one signal or several blended.
  signalMode: "single" | "composite";
  signalChannel: number;
  signalAxis: SliceAxis;
  // The slice along the axis, or null for the middle one.
  signalSlice: number | null;
  // How the flow over the slice is drawn: how it has changed since the run
  // began, its path as streamlines, an arrow at each site, or not at all.
  flowMode: "off" | "velocity" | "vector" | "change";
  vectorGain: number;
  // The range of values a channel's colors span, by "species:0" and the
  // like. A channel that is not here spans the values on show.
  ranges: Readonly<Record<string, ScalarRangeConfig>>;
  // The channels a composite blends, where a person has changed them.
  composite: Readonly<
    Record<ChannelGroup, Readonly<Record<number, ChannelDisplay>>>
  >;
}

export const defaultDisplay: Display = {
  matrix: defaultMatrixDisplay,
  colorMode: "cell-type",
  speciesChannel: 0,
  deviceVisible: true,
  signalVisible: true,
  signalMode: "single",
  signalChannel: 0,
  signalAxis: "z",
  signalSlice: null,
  flowMode: "change",
  vectorGain: 1,
  ranges: {},
  composite: { species: {}, signals: {} },
};

const tints = [
  "#ff0000",
  "#00ff00",
  "#0080ff",
  "#ff00ff",
  "#00ffff",
  "#ff8000",
];

// How a channel of a composite is shown: as a person set it, or the first
// few on, each in a tint of its own.
export function channelDisplay(
  display: Display,
  group: ChannelGroup,
  index: number,
): ChannelDisplay {
  return (
    display.composite[group][index] ?? {
      enabled: index < (group === "species" ? 2 : 3),
      tint: tints[index % tints.length] as string,
    }
  );
}

// The range a channel's colors span.
export function rangeOf(
  display: Display,
  group: ChannelGroup,
  index: number,
): ScalarRangeConfig {
  return display.ranges[`${group}:${index}`] ?? { mode: "automatic" };
}

export interface Session {
  // Counts the runs started, so that the stage knows a new one from a frame
  // of the same.
  id: number;
  state: SessionState;
  frame: Frame;
  // Whether the model has a flow, which a frame carries only when asked.
  flows: boolean;
}

function settingsOf(run: Run): RunSettings {
  const spec = run.spec;
  return {
    seed: spec.seed ?? "0",
    timeStep: spec.timeStep ?? spec.model.spec?.numerics?.timeStep,
    stopSteps: spec.stop?.steps,
    stopCells: spec.stop?.cellCount,
    backend: spec.backend?.type ?? "CPU",
    stepsPerFrame: 1,
  };
}

// What is wrong with a run's settings, by the setting it is wrong with.
export function settingsProblems(
  settings: RunSettings,
): Partial<Record<keyof RunSettings, string>> {
  const problems: Partial<Record<keyof RunSettings, string>> = {};
  if (!/^(0|[1-9][0-9]{0,19})$/.test(settings.seed.trim())) {
    problems.seed = "A seed is a whole number that is not negative";
  } else if (BigInt(settings.seed.trim()) >= 2n ** 64n) {
    problems.seed = "A seed is below 2 to the 64th";
  }
  if (settings.timeStep === undefined) {
    problems.timeStep = "This model states none. Give the run one.";
  } else if (!(settings.timeStep > 0)) {
    problems.timeStep = "A time step is above zero";
  }
  return problems;
}

// The run a person's settings make of a document's run, or what is wrong
// with the settings.
export function runWith(run: Run, settings: RunSettings): Run | string {
  const problem = Object.values(settingsProblems(settings))[0];
  if (problem !== undefined) {
    return problem;
  }
  const { stop: _, ...spec } = run.spec;
  const { stopSteps: steps, stopCells: cellCount } = settings;
  return {
    ...run,
    spec: {
      ...spec,
      seed: settings.seed.trim(),
      timeStep: settings.timeStep,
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
}

function messageOf(thrown: unknown): string {
  return thrown instanceof Error ? thrown.message : String(thrown);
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
  // What was last done that a person should hear of.
  notice: string | null;

  // A saved scene or recording being looked at, with no document open.
  viewing: Viewing | null;
  openScene(): Promise<void>;
  openRecording(): Promise<void>;
  closeViewing(): void;
  // Whether the stage shows a run of the document as it was before an edit.
  stale: boolean;
  canUndo: boolean;
  canRedo: boolean;

  openText(text: string, path: string | null): void;
  // Opens a model that has no file, with a time step for a run of it when
  // the model states none.
  openModel(document: Model, timeStep?: number): void;
  newDocument(): void;
  save(): Promise<void>;
  saveAs(): Promise<void>;
  // Sets a member of the model, or removes it when the value is undefined.
  set(path: Path, value: JsonValue | undefined): void;
  // Changes the model in place: its metadata and its spec.
  update(change: (model: ModelResource) => void): void;
  undo(): void;
  redo(): void;
  openFile(): Promise<void>;
  openCheckpoint(): Promise<void>;
  closeDocument(): Promise<void>;
  changeSettings(change: Partial<RunSettings>): void;
  changeDisplay(change: Partial<Display>): void;
  // Begins a run of the document at step zero, with the run's settings.
  start(): Promise<void>;
  // Puts the document's founders on the stage when nothing stands in the
  // way, and again when the model or the settings change before a step is
  // taken.
  prepare(): void;
  // Plays the run, beginning one first when there is none.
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
  const [notice, setNotice] = useState<string | null>(null);
  const [stale, setStale] = useState(false);
  const [viewing, setViewing] = useState<Viewing | null>(null);
  const closeRecording = useRef<() => void>(() => undefined);
  const [history, setHistory] = useState<{
    past: Array<Model | Run>;
    future: Array<Model | Run>;
  }>({ past: [], future: [] });
  const sessions = useRef(0);
  // The run and the settings a run was last begun with, so that the same
  // are not begun twice.
  const begun = useRef<{ run: Run | null; settings: RunSettings } | null>(null);
  const playingRef = useRef(false);
  const stepsPerFrame = useRef(1);
  // Whether frames carry the flow, which a display that draws none does not
  // ask for.
  const wantsFlow = useRef(false);
  wantsFlow.current = display.flowMode !== "off";

  useEffect(() => {
    engine.info().then(setInfo, (thrown) => setProblem(messageOf(thrown)));
  }, [engine]);

  // The engine checks the document whenever it changes. An answer about a
  // document that has changed since is dropped.
  const stated = open?.document;
  useEffect(() => {
    if (stated === undefined) {
      return;
    }
    engine.validate(JSON.stringify(stated)).then(
      (issues) =>
        setOpen((current) =>
          current?.document === stated
            ? { ...current, issues, checked: true }
            : current,
        ),
      (thrown) => setProblem(messageOf(thrown)),
    );
  }, [engine, stated]);

  // Runs one thing at a time against the engine, and reports what it throws.
  // Whether the work was done.
  const carryOut = useCallback(async (work: () => Promise<void>) => {
    setBusy(true);
    try {
      await work();
      setProblem(null);
      return true;
    } catch (thrown) {
      playingRef.current = false;
      setPlaying(false);
      setProblem(messageOf(thrown));
      return false;
    } finally {
      setBusy(false);
    }
  }, []);
  const attempt = useCallback(
    async (work: () => Promise<void>) => void (await carryOut(work)),
    [carryOut],
  );

  const stop = useCallback(() => {
    playingRef.current = false;
    setPlaying(false);
  }, []);

  const adopt = useCallback(
    async (state: SessionState) => {
      const frame = await engine.frame(wantsFlow.current);
      setSession((current) =>
        current === null ? current : { ...current, state, frame },
      );
    },
    [engine],
  );

  const begin = useCallback(
    async (state: SessionState) => {
      // A run's first frame carries its flow, which later flow is compared
      // with.
      const frame = await engine.frame(true);
      sessions.current += 1;
      setSession({
        id: sessions.current,
        state,
        frame,
        flows: frame.scene.signalGrid?.velocityFaces !== undefined,
      });
      setStale(false);
      setDisplay({
        ...defaultDisplay,
        signalChannel: frame.scene.matrix?.[0]?.signal ?? 0,
        signalSlice: initialFlowSlice(frame.scene),
      });
    },
    [engine],
  );

  const closeViewing = useCallback(() => {
    closeRecording.current();
    closeRecording.current = () => undefined;
    setViewing(null);
  }, []);

  const show = useCallback(
    async (next: OpenDocument) => {
      closeViewing();
      stop();
      await engine.close();
      begun.current = null;
      setSession(null);
      setOpen(next);
      setSettings(next.run === null ? null : settingsOf(next.run));
      setHistory({ past: [], future: [] });
      setStale(false);
    },
    [closeViewing, engine, stop],
  );

  // Puts a saved scene or recording on the stage, in place of any document.
  const look = useCallback(
    async (opening: () => Promise<Viewing>) => {
      const next = await opening();
      stop();
      await engine.close();
      setSession(null);
      setOpen(null);
      setSettings(null);
      setDisplay({
        ...defaultDisplay,
        signalChannel: next.scene?.matrix?.[0]?.signal ?? 0,
      });
      setViewing(next);
    },
    [engine, stop],
  );

  const openScene = useCallback(
    () =>
      attempt(async () => {
        const path = await files.chooseToOpen("scene");
        if (path === null) {
          return;
        }
        closeViewing();
        await look(async () => {
          sessions.current += 1;
          return {
            id: sessions.current,
            name: fileName(path),
            scene: await readScene(files, path),
          };
        });
      }),
    [attempt, closeViewing, files, look],
  );

  const openRecordingFolder = useCallback(
    () =>
      attempt(async () => {
        const folder = await files.chooseFolder();
        if (folder === null) {
          return;
        }
        closeViewing();
        await look(async () => {
          const { recording, close } = await openRecording(
            files,
            folder,
            ({ scene, state }) =>
              setViewing((current) =>
                current?.recording === undefined
                  ? current
                  : {
                      ...current,
                      scene: scene ?? current.scene,
                      recording: { ...current.recording, state },
                    },
              ),
          );
          closeRecording.current = close;
          sessions.current += 1;
          return {
            id: sessions.current,
            name: fileName(folder),
            scene: null,
            recording,
          };
        });
        // The first frame is asked for once the recording is on the stage
        // to receive it.
        setViewing((current) => {
          current?.recording?.seek(0);
          return current;
        });
      }),
    [attempt, closeViewing, files, look],
  );

  useEffect(() => () => closeRecording.current(), []);

  const replace = useCallback((document: Model | Run) => {
    setOpen((current) =>
      current === null ? current : describe(document, current.path, current),
    );
    setStale(true);
  }, []);

  const update = useCallback(
    (change: (model: ModelResource) => void) => {
      if (open === null) {
        return;
      }
      const next = structuredClone(open.document);
      change(modelOf(next));
      if (JSON.stringify(next) === JSON.stringify(open.document)) {
        return;
      }
      setHistory(({ past }) => ({
        past: [...past.slice(-199), open.document],
        future: [],
      }));
      replace(next);
    },
    [open, replace],
  );

  const set = useCallback(
    (path: Path, value: JsonValue | undefined) =>
      update((model) => setAt(model, path, value)),
    [update],
  );

  const undo = useCallback(() => {
    const previous = history.past.at(-1);
    if (open === null || previous === undefined) {
      return;
    }
    setHistory({
      past: history.past.slice(0, -1),
      future: [open.document, ...history.future],
    });
    replace(previous);
  }, [history, open, replace]);

  const redo = useCallback(() => {
    const [next, ...future] = history.future;
    if (open === null || next === undefined) {
      return;
    }
    setHistory({ past: [...history.past, open.document], future });
    replace(next);
  }, [history, open, replace]);

  const saveTo = useCallback(
    async (path: string | null) => {
      if (open === null) {
        return;
      }
      const name = modelOf(open.document).metadata?.name ?? "untitled";
      const kind = open.document.kind === "Model" ? "model" : "run";
      const chosen =
        path ?? (await files.chooseToSave("document", `${name}.${kind}.json`));
      if (chosen === null) {
        return;
      }
      await files.writeText(chosen, documentText(open.document));
      setOpen((current) =>
        current === null ? current : { ...current, path: chosen, dirty: false },
      );
      setNotice(`Saved ${chosen}`);
    },
    [files, open],
  );

  const openText = useCallback(
    (text: string, path: string | null) => {
      void attempt(async () => show(readDocument(text, path)));
    },
    [attempt, show],
  );

  const openModel = useCallback(
    (document: Model, timeStep?: number) => {
      void attempt(async () => {
        await show(describe(structuredClone(document), null));
        setSettings((current) =>
          current === null || current.timeStep !== undefined
            ? current
            : { ...current, timeStep },
        );
      });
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
        const opened = await engine.load(path);
        const next = readDocument(opened.runDocument, null);
        const restored = next.run === null ? null : settingsOf(next.run);
        setOpen(next);
        setSettings(restored);
        begun.current =
          restored === null ? null : { run: next.run, settings: restored };
        setHistory({ past: [], future: [] });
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
      carryOut(async () => {
        if (open === null || settings === null) {
          return;
        }
        begun.current = { run: open.run, settings };
        if (open.run === null) {
          throw new Error(
            "The model has issues that stop it from running. The Model view lists them.",
          );
        }
        stop();
        const run = runWith(open.run, settings);
        if (typeof run === "string") {
          throw new Error(run);
        }
        const opened = await engine.open(JSON.stringify(run));
        await begin(opened.state);
      }),
    [begin, carryOut, engine, open, settings, stop],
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
  const loop = useCallback(() => {
    if (playingRef.current) {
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
          setProblem(messageOf(thrown));
        }
      }
    };
    void turn();
  }, [adopt, engine, stop]);

  // Whether the session runs the document and the settings as they stand, or
  // has taken steps that a new one would lose.
  const current = useCallback(
    () =>
      session !== null &&
      (session.state.completedSteps > 0 ||
        (begun.current?.run === open?.run &&
          begun.current?.settings === settings)),
    [open, session, settings],
  );

  const play = useCallback(() => {
    if (current()) {
      loop();
    } else {
      void start().then((started) => {
        if (started) {
          loop();
        }
      });
    }
  }, [current, loop, start]);

  const prepare = useCallback(() => {
    if (busy || playingRef.current || open === null || settings === null) {
      return;
    }
    if (open.run === null || typeof runWith(open.run, settings) === "string") {
      return;
    }
    if (!open.checked || open.issues.length > 0 || current()) {
      return;
    }
    const last = begun.current;
    if (last?.run === open.run && last.settings === settings) {
      return;
    }
    void start();
  }, [busy, current, open, settings, start]);

  const saveCheckpoint = useCallback(
    () =>
      attempt(async () => {
        const name = open?.run?.metadata.name ?? "run";
        const path = await files.chooseToSave("checkpoint", `${name}.json`);
        if (path !== null) {
          // The dialog has already asked before replacing a file.
          await engine.save(path, true);
          setNotice(`Saved the checkpoint to ${path}`);
        }
      }),
    [attempt, engine, files, open],
  );

  const changeSettings = useCallback((change: Partial<RunSettings>) => {
    setSettings((current) => {
      const next = current === null ? current : { ...current, ...change };
      stepsPerFrame.current = Math.min(
        Math.max(next?.stepsPerFrame ?? 1, 1),
        1000,
      );
      return next;
    });
  }, []);

  const changeDisplay = useCallback((change: Partial<Display>) => {
    setDisplay((current) => ({ ...current, ...change }));
  }, []);

  useEffect(() => stop, [stop]);

  // A display that begins to draw the flow needs a frame that carries it.
  const flowShown = display.flowMode !== "off";
  const hasSession = session !== null;
  useEffect(() => {
    if (flowShown && hasSession && !playingRef.current) {
      engine.frame(true).then(
        (frame) =>
          setSession((current) =>
            current === null ? current : { ...current, frame },
          ),
        (thrown) => setProblem(messageOf(thrown)),
      );
    }
  }, [engine, flowShown, hasSession]);

  return {
    info,
    open,
    settings,
    session,
    playing,
    busy,
    display,
    problem,
    notice,
    viewing,
    openScene,
    openRecording: openRecordingFolder,
    closeViewing,
    stale: stale && session !== null,
    canUndo: history.past.length > 0,
    canRedo: history.future.length > 0,
    openText,
    openModel,
    newDocument: () =>
      void attempt(async () => show(describe(newModel(), null))),
    save: () => attempt(() => saveTo(open?.path ?? null)),
    saveAs: () => attempt(() => saveTo(null)),
    set,
    update,
    undo,
    redo,
    openFile,
    openCheckpoint,
    closeDocument,
    changeSettings,
    changeDisplay,
    start: async () => void (await start()),
    prepare,
    play,
    pause: stop,
    step,
    reset,
    saveCheckpoint,
    dismissProblem: () => setProblem(null),
  };
}
