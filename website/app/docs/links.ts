// Where a link in a document of the repository leads once the document is a
// page of the site.

import { posix } from "node:path";

import { repository } from "../site/repository.ts";

const branch = "master";

// Whether a path in the repository is a document the site publishes: every
// Markdown file under `docs/`, but for the notes kept for contributors.
export function isPublished(path: string): boolean {
  return (
    path.startsWith("docs/") &&
    path.endsWith(".md") &&
    !path.startsWith("docs/development/")
  );
}

// The page of the site that a published document is: a directory's README
// is the page of the directory.
export function routeOf(path: string): string {
  const stem = path.replace(/\.md$/, "").replace(/(^|\/)README$/, "");
  return `/${stem}`;
}

function isAbsolute(href: string): boolean {
  return /^([a-z][a-z0-9+.-]*:|\/\/)/i.test(href);
}

export interface Link {
  href: string;
  // Whether the link leaves the site.
  external: boolean;
}

/**
 * Rewrites a link written in the document at `from`, a path in the
 * repository. A link to a published document leads to its page, and a link
 * to anything else in the repository leads to it on GitHub.
 */
export function rewriteLink(from: string, href: string): Link {
  if (isAbsolute(href)) {
    return { href, external: true };
  }
  if (href.startsWith("#")) {
    return { href, external: false };
  }
  const mark = href.indexOf("#");
  const target = mark === -1 ? href : href.slice(0, mark);
  const fragment = mark === -1 ? "" : href.slice(mark);
  const path = posix.normalize(posix.join(posix.dirname(from), target));
  if (isPublished(path)) {
    return { href: routeOf(path) + fragment, external: false };
  }
  return {
    href: `${repository}/blob/${branch}/${path.replace(/\/$/, "")}${fragment}`,
    external: true,
  };
}

// Whether a path in the repository is an image the site serves itself: a
// picture kept under `docs/`.
export function isServedImage(path: string): boolean {
  return (
    path.startsWith("docs/") &&
    !path.includes("..") &&
    /\.(png|jpe?g|gif|webp|svg)$/i.test(path)
  );
}

// An image of the repository, as a file the site can show. The site serves
// the pictures under `docs/` at their own paths, so a page shows the picture
// that is in the working tree; any other image is read from GitHub.
export function rewriteImage(from: string, src: string): string {
  if (isAbsolute(src)) {
    return src;
  }
  const path = posix.normalize(posix.join(posix.dirname(from), src));
  if (isServedImage(path)) {
    return `/${path}`;
  }
  return `https://raw.githubusercontent.com/DRAGGON-Lab/MicroSimulator/${branch}/${path}`;
}
