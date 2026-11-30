import { describe, expect, test } from "vitest";

import {
  isPublished,
  rewriteImage,
  rewriteLink,
  routeOf,
} from "../app/docs/links.ts";

describe("a document's page", () => {
  test("is named for its path", () => {
    expect(routeOf("docs/guides/signaling.md")).toBe("/docs/guides/signaling");
  });

  test("is its directory's, for a README", () => {
    expect(routeOf("docs/README.md")).toBe("/docs");
    expect(routeOf("docs/guides/README.md")).toBe("/docs/guides");
  });

  test("is published for a document that is not a contributor's note", () => {
    expect(isPublished("docs/quickstart.md")).toBe(true);
    expect(isPublished("docs/development/validation.md")).toBe(false);
    expect(isPublished("docs/assets/devices/prindle.dxf")).toBe(false);
    expect(isPublished("README.md")).toBe(false);
  });
});

describe("a link in a document", () => {
  const from = "docs/guides/signaling.md";

  test("to a published document leads to its page", () => {
    expect(rewriteLink(from, "analysis.md#signals")).toEqual({
      href: "/docs/guides/analysis#signals",
      external: false,
    });
    expect(rewriteLink(from, "../quickstart.md")).toEqual({
      href: "/docs/quickstart",
      external: false,
    });
    expect(rewriteLink(from, "../README.md")).toEqual({
      href: "/docs",
      external: false,
    });
  });

  test("to anything else in the repository leads to GitHub", () => {
    expect(rewriteLink(from, "../../examples/microfluidic_trap.py").href).toBe(
      "https://github.com/DRAGGON-Lab/MicroSimulator/blob/master/examples/microfluidic_trap.py",
    );
    expect(rewriteLink(from, "../development/validation.md").href).toBe(
      "https://github.com/DRAGGON-Lab/MicroSimulator/blob/master/docs/development/validation.md",
    );
    expect(rewriteLink("docs/README.md", "../README.md#quick-start").href).toBe(
      "https://github.com/DRAGGON-Lab/MicroSimulator/blob/master/README.md#quick-start",
    );
  });

  test("within the page, or to another site, is kept", () => {
    expect(rewriteLink(from, "#resume")).toEqual({
      href: "#resume",
      external: false,
    });
    expect(rewriteLink(from, "https://docs.astral.sh/uv/")).toEqual({
      href: "https://docs.astral.sh/uv/",
      external: true,
    });
  });

  test("to a picture under docs leads to the site's copy of it", () => {
    expect(rewriteImage("docs/README.md", "assets/desktop-app.png")).toBe(
      "/docs/assets/desktop-app.png",
    );
    expect(rewriteImage("docs/guides/signaling.md", "../assets/a.svg")).toBe(
      "/docs/assets/a.svg",
    );
  });

  test("to any other image leads to the file on GitHub", () => {
    expect(rewriteImage("docs/README.md", "../ui/logo.png")).toBe(
      "https://raw.githubusercontent.com/DRAGGON-Lab/MicroSimulator/master/ui/logo.png",
    );
  });
});
