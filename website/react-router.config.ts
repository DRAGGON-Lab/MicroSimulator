import { copyFile, mkdir, readdir } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import type { Config } from "@react-router/dev/config";

import { isServedImage } from "./app/docs/links.ts";
import { publishedRoutes } from "./app/docs/pages.ts";

const repositoryRoot = fileURLToPath(new URL("../", import.meta.url));

// The site is static: every page is drawn to an HTML file when it is built,
// and no server runs behind it.
export default {
  ssr: false,
  prerender: ["/", "/download", "/404", ...publishedRoutes()],
  async buildEnd({ reactRouterConfig }) {
    const client = join(reactRouterConfig.buildDirectory, "client");
    // The host serves `404.html` for an address that no file answers.
    await copyFile(join(client, "404", "index.html"), join(client, "404.html"));
    // The pictures the documents show are served at their paths in the
    // repository.
    const entries = await readdir(join(repositoryRoot, "docs"), {
      recursive: true,
    });
    for (const entry of entries) {
      const path = `docs/${entry.split("\\").join("/")}`;
      if (isServedImage(path)) {
        await mkdir(dirname(join(client, path)), { recursive: true });
        await copyFile(join(repositoryRoot, path), join(client, path));
      }
    }
  },
} satisfies Config;
