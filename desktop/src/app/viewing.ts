// Looking at what was saved: one scene, or a recording of many, with no
// model open and no run under way.

import {
  ReplayController,
  type ReplayState,
} from "@microsimulator/viewer/replay";
import {
  parseReplayManifest,
  ReplayBundle,
} from "@microsimulator/viewer/replay-bundle";
import { parseScene, type SceneFrame } from "@microsimulator/viewer/scene";

import type { Files } from "../engine/index.ts";
import { fileName } from "./format.ts";

export interface Recording {
  frameCount: number;
  state: ReplayState;
  // The model time of each frame, by its place in the recording.
  times: readonly number[];
  play(): void;
  pause(): void;
  seek(frame: number): void;
  setFps(fps: number): void;
}

export interface Viewing {
  // Counts what has been opened, so that the stage knows a new thing from a
  // frame of the same.
  id: number;
  name: string;
  scene: SceneFrame | null;
  // Present for a recording, absent for a single scene.
  recording?: Recording;
}

export async function readScene(
  files: Files,
  path: string,
): Promise<SceneFrame> {
  return parseScene(await files.readText(path));
}

/**
 * Opens the recording a folder holds: a manifest and the scene files it
 * lists. Frames are read as they are shown; `onChange` is told of each frame
 * and of each change in how the recording is playing.
 */
export async function openRecording(
  files: Files,
  folder: string,
  onChange: (change: { scene?: SceneFrame; state: ReplayState }) => void,
): Promise<{ recording: Recording; close: () => void }> {
  const listed = await files.list(folder);
  const manifests = listed.filter(
    (file) => fileName(file.relativePath) === "manifest.json",
  );
  const manifestFile = manifests[0];
  if (manifests.length !== 1 || manifestFile === undefined) {
    throw new Error(
      "Choose the folder of one recording: it holds exactly one manifest.json",
    );
  }
  const prefix = manifestFile.relativePath.slice(0, -"manifest.json".length);
  const manifest = await parseReplayManifest(
    await files.readText(`${folder}/${manifestFile.relativePath}`),
  );

  // The recording reads each scene from disk through the app's files, in
  // place of a browser's own file objects.
  const held = new Map<string, File>();
  for (const file of listed) {
    if (file.relativePath.startsWith(prefix)) {
      held.set(file.relativePath.slice(prefix.length), {
        name: `${folder}/${file.relativePath}`,
        size: file.size,
      } as File);
    }
  }
  const bundle = new ReplayBundle(
    manifest,
    held,
    async (file) => new Uint8Array(await files.readBytes(file.name)),
  );
  const controller = new ReplayController(
    manifest.frames.length,
    (ordinal, signal) => bundle.load(ordinal, signal),
    {
      frame: (scene) => onChange({ scene, state: controller.state }),
      state: (state) => onChange({ state }),
    },
  );
  return {
    recording: {
      frameCount: manifest.frames.length,
      state: controller.state,
      times: manifest.frames.map((frame) => frame.time),
      play: () => controller.play(),
      pause: () => controller.pause(),
      seek: (frame) => controller.seek(frame),
      setFps: (fps) => controller.setFps(fps),
    },
    close: () => controller.dispose(),
  };
}
