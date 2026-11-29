// The documents the site publishes, read from the repository's `docs/`.

import { readdirSync, readFileSync } from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import { isPublished, routeOf } from "./links.ts";

const root = fileURLToPath(new URL("../../../", import.meta.url));

// Every published document, as its path in the repository.
export function publishedPaths(): string[] {
  return readdirSync(join(root, "docs"), { recursive: true, encoding: "utf8" })
    .map((entry) => relative(root, join(root, "docs", entry)))
    .map((path) => path.split("\\").join("/"))
    .filter(isPublished)
    .sort();
}

export function publishedRoutes(): string[] {
  return publishedPaths().map(routeOf);
}

// The document that a page of the site shows, if there is one.
export function pathOfRoute(route: string): string | undefined {
  return publishedPaths().find((path) => routeOf(path) === route);
}

export function readDocument(path: string): string {
  return readFileSync(join(root, path), "utf8");
}
