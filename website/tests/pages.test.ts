import { describe, expect, test } from "vitest";

import { navigation } from "../app/docs/manifest.ts";
import { renderPage } from "../app/docs/markdown.ts";
import {
  publishedPaths,
  publishedRoutes,
  readDocument,
} from "../app/docs/pages.ts";

describe("the published documents", () => {
  test("hold every document the navigation names, once", () => {
    const named = navigation.flatMap((section) => section.pages);
    expect(new Set(named).size).toBe(named.length);
    for (const path of named) {
      expect(publishedPaths()).toContain(path);
    }
  });

  test("each have a title, and link only to pages that exist", async () => {
    const routes = new Set(publishedRoutes());
    for (const path of publishedPaths()) {
      const page = await renderPage(path, readDocument(path));
      expect(page.title, path).not.toBe("");
      const ids = new Set(
        [...page.html.matchAll(/ id="([^"]+)"/g)].map((m) => m[1]),
      );
      for (const [, href] of page.html.matchAll(/<a href="([^"]+)"/g)) {
        if (href === undefined) {
          continue;
        }
        if (href.startsWith("/")) {
          expect(routes, `${path} links to ${href}`).toContain(
            href.replace(/#.*$/, ""),
          );
        } else if (href.startsWith("#")) {
          expect(ids, `${path} links to ${href}`).toContain(href.slice(1));
        }
      }
    }
  }, 60_000);
});
