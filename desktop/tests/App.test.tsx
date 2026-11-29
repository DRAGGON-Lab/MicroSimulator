import { cleanup, render, screen, waitFor } from "@testing-library/react";
import userEvent from "@testing-library/user-event";
import { afterEach, describe, expect, it, vi } from "vitest";

import { App } from "../src/app/App.tsx";
import { standInEngine, standInFiles } from "../src/engine/standin.ts";

// The stage draws with WebGL, which a test has none of.
vi.mock("../src/run/Stage.tsx", () => ({
  shownSlice: () => 0,
  Stage: ({ scene }: { scene: { cells: unknown[] } }) => (
    <div data-testid="stage">{scene.cells.length} drawn</div>
  ),
}));

const colony = JSON.stringify({
  apiVersion: "microsimulator.org/v1alpha1",
  kind: "Model",
  metadata: { name: "colony" },
  spec: {
    title: "Colony",
    strains: [{ name: "cell", growth: 0.5, founders: [{}] }],
    numerics: { timeStep: 0.05 },
  },
});

function start() {
  const files = standInFiles({ "/models/colony.model.json": colony });
  files.next = "/models/colony.model.json";
  render(<App platform={{ engine: standInEngine(), files }} />);
  return userEvent.setup();
}

afterEach(cleanup);

describe("the app", () => {
  it("offers the models that come with it", () => {
    start();
    expect(
      screen.getByRole("heading", { name: "Open a model to run it" }),
    ).toBeTruthy();
    expect(
      screen.getByRole("button", { name: "Microfluidic trap" }),
    ).toBeTruthy();
  });

  it("opens a document and runs it", async () => {
    const user = start();
    await user.click(screen.getByRole("button", { name: /Open a document/ }));
    expect(await screen.findByText("/models/colony.model.json")).toBeTruthy();
    expect(screen.getByText("The stage is empty")).toBeTruthy();
    // The run's settings start as the document states them.
    expect(screen.getByLabelText<HTMLInputElement>("Time step").value).toBe(
      "0.05",
    );

    await user.click(screen.getByRole("button", { name: "Start run" }));
    expect(await screen.findByText("Step 0")).toBeTruthy();
    expect(screen.getByTestId("stage").textContent).toBe("1 drawn");

    await user.click(screen.getByRole("button", { name: /Step/ }));
    expect(await screen.findByText("Step 1")).toBeTruthy();

    await user.click(screen.getByRole("button", { name: /Play/ }));
    await waitFor(() => expect(screen.queryByText("Step 1")).toBeNull());
    await user.click(screen.getByRole("button", { name: /Pause/ }));
    expect(screen.getByRole("button", { name: /Play/ })).toBeTruthy();

    await user.click(screen.getByRole("button", { name: /Reset/ }));
    expect(await screen.findByText("Step 0")).toBeTruthy();
  });

  it("stops at the run's stop rule", async () => {
    const user = start();
    await user.click(screen.getByRole("button", { name: /Open a document/ }));
    await user.type(await screen.findByLabelText("Stop after steps"), "3");
    await user.click(screen.getByRole("button", { name: "Start run" }));
    await user.click(await screen.findByRole("button", { name: /Play/ }));
    expect(await screen.findByText("The run's stop rule holds")).toBeTruthy();
    expect(screen.getByText("Step 3")).toBeTruthy();
    expect(screen.getByRole("button", { name: /Play/ })).toBeTruthy();
  });

  it("says what is wrong with a run's settings", async () => {
    const user = start();
    await user.click(screen.getByRole("button", { name: /Open a document/ }));
    const step = await screen.findByLabelText("Time step");
    await user.clear(step);
    await user.click(screen.getByRole("button", { name: "Start run" }));
    expect((await screen.findByRole("alert")).textContent).toContain(
      "Give the run a time step",
    );
    await user.click(screen.getByRole("button", { name: "Dismiss" }));
    expect(screen.queryByRole("alert")).toBeNull();
  });

  it("shows what the model states", async () => {
    const user = start();
    await user.click(screen.getByRole("button", { name: /Open a document/ }));
    await user.click(await screen.findByRole("tab", { name: "Model" }));
    expect(screen.getByRole("heading", { name: "Colony" })).toBeTruthy();
    expect(screen.getByText("cell, 1 founder")).toBeTruthy();
    expect(screen.getByText("Chamber")).toBeTruthy();
  });

  it("reports a file that holds no document", async () => {
    const files = standInFiles({ "/notes.json": "[1, 2]" });
    files.next = "/notes.json";
    render(<App platform={{ engine: standInEngine(), files }} />);
    await userEvent
      .setup()
      .click(screen.getByRole("button", { name: /Open a document/ }));
    expect((await screen.findByRole("alert")).textContent).toContain(
      "no Model and no Run",
    );
  });
});
