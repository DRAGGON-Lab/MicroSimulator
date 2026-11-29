import { copyFile } from "node:fs/promises";
import { join } from "node:path";

import type { Config } from "@react-router/dev/config";

import { publishedRoutes } from "./app/docs/pages.ts";

// The site is static: every page is drawn to an HTML file when it is built,
// and no server runs behind it.
export default {
  ssr: false,
  prerender: ["/", "/download", "/404", ...publishedRoutes()],
  // The host serves `404.html` for an address that no file answers.
  async buildEnd({ reactRouterConfig }) {
    const client = join(reactRouterConfig.buildDirectory, "client");
    await copyFile(join(client, "404", "index.html"), join(client, "404.html"));
  },
} satisfies Config;
