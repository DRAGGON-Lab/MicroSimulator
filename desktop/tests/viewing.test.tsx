import { cleanup, render, screen, waitFor } from "@testing-library/react";
import userEvent from "@testing-library/user-event";
import { afterEach, describe, expect, it, vi } from "vitest";

import { App } from "../src/app/App.tsx";
import { standInEngine, standInFiles } from "../src/engine/standin.ts";
import { KitProvider } from "../src/ui/index.ts";
import sceneText from "./fixtures/channels-v3.scene.json?raw";

vi.mock("../src/run/Stage.tsx", () => ({
  shownSlice: () => 0,
  Stage: ({ scene }: { scene: { cells: unknown[]; time: number } }) => (
    <div data-testid="stage">
      {scene.cells.length} drawn at {scene.time}
    </div>
  ),
}));

// A recording of two frames that `microsimulator export-replay` wrote.
const recording = import.meta.glob<string>("./fixtures/recording/**/*", {
  query: "?raw",
  import: "default",
  eager: true,
});

function start(held: Record<string, string>, chosen: string) {
  const files = standInFiles(held);
  files.next = chosen;
  render(
    <KitProvider theme="dark">
      <App platform={{ engine: standInEngine(), files, native: false }} />
    </KitProvider>,
  );
  return userEvent.setup();
}

afterEach(cleanup);

describe("looking at what a run saved", () => {
  it("shows a scene, with what the stage can show of it", async () => {
    const user = start(
      { "/runs/channels.scene.json": sceneText },
      "/runs/channels.scene.json",
    );
    await user.click(screen.getByRole("button", { name: /^Open a scene/ }));
    expect((await screen.findByTestId("stage")).textContent).toBe(
      "1 drawn at 0",
    );
    expect(screen.getByText("channels.scene.json")).toBeTruthy();
    expect(screen.getByText("Scene")).toBeTruthy();
    expect(screen.getByText("Color by")).toBeTruthy();
    expect(screen.queryByRole("tab", { name: "Model" })).toBeNull();
  });

  it("moves through the frames of a recording", async () => {
    const held = Object.fromEntries(
      Object.entries(recording).map(([path, text]) => [
        path.replace("./fixtures/recording", "/runs/colony"),
        text,
      ]),
    );
    const user = start(held, "/runs/colony");
    await user.click(screen.getByRole("button", { name: /^Open a recording/ }));
    const stage = await screen.findByTestId("stage");
    const first = stage.textContent;
    expect(screen.getByText("Recording")).toBeTruthy();
    expect(screen.getByText("1 of 2")).toBeTruthy();

    await user.click(screen.getByRole("button", { name: "The frame after" }));
    await waitFor(() => expect(screen.getByText("2 of 2")).toBeTruthy());
    await waitFor(() =>
      expect(screen.getByTestId("stage").textContent).not.toBe(first),
    );
    expect(
      screen.getByRole<HTMLButtonElement>("button", { name: "The frame after" })
        .disabled,
    ).toBe(true);
  });

  it("says why a folder is no recording", async () => {
    const user = start({ "/runs/empty/notes.txt": "nothing" }, "/runs/empty");
    await user.click(screen.getByRole("button", { name: /^Open a recording/ }));
    expect((await screen.findByRole("alert")).textContent).toContain(
      "exactly one manifest.json",
    );
  });
});
