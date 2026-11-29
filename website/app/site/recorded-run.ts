// What the recording on the home page says of itself, read when the site is
// built.

import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const backends: Record<string, string> = {
  cpu: "the CPU",
  metal: "Apple Metal",
  cuda: "NVIDIA CUDA",
};

export function recordedRun(): { source: string; backend: string } {
  const file = readFileSync(
    fileURLToPath(new URL("../../public/recordings/trap.bin", import.meta.url)),
  );
  const header = JSON.parse(
    file.subarray(4, 4 + file.readUInt32LE(0)).toString("utf8"),
  ) as { source: string; backend: string };
  return {
    source: header.source,
    backend: backends[header.backend] ?? header.backend,
  };
}
