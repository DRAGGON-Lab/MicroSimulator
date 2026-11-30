import { createReadStream, existsSync } from "node:fs";
import { extname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { reactRouter } from "@react-router/dev/vite";
import tailwindcss from "@tailwindcss/vite";
import type { Plugin } from "vite";
import { defineConfig } from "vitest/config";

import { isServedImage } from "./app/docs/links.ts";

const repositoryRoot = fileURLToPath(new URL("../", import.meta.url));

const imageTypes: Record<string, string> = {
  ".gif": "image/gif",
  ".jpeg": "image/jpeg",
  ".jpg": "image/jpeg",
  ".png": "image/png",
  ".svg": "image/svg+xml",
  ".webp": "image/webp",
};

// While the site is developed, the pictures under the repository's `docs/`
// are served from where they are. A built site holds copies of them, which
// `react-router.config.ts` makes.
function documentImages(): Plugin {
  return {
    name: "document-images",
    configureServer(server) {
      server.middlewares.use((request, response, next) => {
        const path = decodeURIComponent(
          (request.url ?? "").split("?")[0] ?? "",
        ).replace(/^\//, "");
        const file = join(repositoryRoot, path);
        if (!isServedImage(path) || !existsSync(file)) {
          next();
          return;
        }
        response.setHeader(
          "Content-Type",
          imageTypes[extname(file).toLowerCase()] ?? "application/octet-stream",
        );
        createReadStream(file).pipe(response);
      });
    },
  };
}

export default defineConfig({
  plugins: [
    tailwindcss(),
    documentImages(),
    ...(process.env["VITEST"] ? [] : [reactRouter()]),
  ],
  clearScreen: false,
  server: { host: "127.0.0.1", port: 1432, strictPort: true },
  test: { include: ["tests/**/*.test.ts"] },
});
