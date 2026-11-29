import type { Platform } from "./engine.ts";
import { standInEngine, standInFiles } from "./standin.ts";
import { tauriEngine, tauriFiles } from "./tauri.ts";

export * from "./engine.ts";

// The engine linked into the app's window, or the stand-in in a browser.
export function platform(): Platform {
  return "__TAURI_INTERNALS__" in window
    ? { engine: tauriEngine, files: tauriFiles, native: true }
    : { engine: standInEngine(), files: standInFiles(), native: false };
}
