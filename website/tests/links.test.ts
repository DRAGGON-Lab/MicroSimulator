import { describe, expect, test } from "vitest";

import {
  isPublished,
  rewriteImage,
  rewriteLink,
  routeOf,
} from "../app/docs/links.ts";

describe("a document's page", () => {
  test("is named for its path", () => {
    expect(routeOf("docs/tutorials/getting-started.md")).toBe(
      "/docs/tutorials/getting-started",
    );
  });

  test("is its directory's, for a README", () => {
    expect(routeOf("docs/README.md")).toBe("/docs");
    expect(routeOf("docs/tutorials/README.md")).toBe("/docs/tutorials");
  });

  test("is published for a document that is not a contributor's note", () => {
    expect(isPublished("docs/microfluidics.md")).toBe(true);
    expect(isPublished("docs/development/validation.md")).toBe(false);
    expect(isPublished("docs/tutorials/devices/prindle.dxf")).toBe(false);
    expect(isPublished("README.md")).toBe(false);
  });
});

describe("a link in a document", () => {
  const from = "docs/tutorials/getting-started.md";

  test("to a published document leads to its page", () => {
    expect(rewriteLink(from, "commands.md#choose-a-shell")).toEqual({
      href: "/docs/tutorials/commands#choose-a-shell",
      external: false,
    });
    expect(rewriteLink(from, "../microfluidics.md")).toEqual({
      href: "/docs/microfluidics",
      external: false,
    });
    expect(rewriteLink(from, "README.md")).toEqual({
      href: "/docs/tutorials",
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

  test("to an image leads to the file itself", () => {
    expect(rewriteImage("docs/README.md", "assets/desktop-app.png")).toBe(
      "https://raw.githubusercontent.com/DRAGGON-Lab/MicroSimulator/master/docs/assets/desktop-app.png",
    );
  });
});
