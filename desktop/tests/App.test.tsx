import { cleanup, render, screen, waitFor } from "@testing-library/react";
import userEvent from "@testing-library/user-event";
import { afterEach, describe, expect, it, vi } from "vitest";

import { App } from "../src/app/App.tsx";
import { standInEngine, standInFiles } from "../src/engine/standin.ts";
import { KitProvider } from "../src/ui/index.ts";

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

function start(
  held: Record<string, string> = { "/models/colony.model.json": colony },
) {
  const files = standInFiles(held);
  files.next = Object.keys(held)[0] ?? null;
  render(
    <KitProvider theme="dark">
      <App platform={{ engine: standInEngine(), files, native: false }} />
    </KitProvider>,
  );
  return userEvent.setup();
}

// The number a stat on the stage shows, by what it counts.
function stat(label: string): string | null | undefined {
  return screen.getByText(label, { selector: "div" }).previousElementSibling
    ?.textContent;
}

async function openColony(user: ReturnType<typeof userEvent.setup>) {
  await user.click(screen.getByRole("button", { name: /Open a document/ }));
  await screen.findByText("colony.model.json");
}

const startRun = () => screen.getAllByRole("button", { name: /Start run/ })[0]!;

afterEach(cleanup);

describe("the app", () => {
  it("offers the models that come with it", () => {
    start();
    expect(screen.getByRole("img", { name: "MicroSimulator" })).toBeTruthy();
    const trap = screen.getByRole("button", { name: /Microfluidic trap/ });
    expect(trap.textContent).toContain("Trap and channel, 1 strain, nutrient");
  });

  it("opens a document and runs it", async () => {
    const user = start();
    await openColony(user);
    expect(screen.getByText("The stage is empty")).toBeTruthy();
    // The run's settings start as the document states them.
    expect(screen.getByLabelText<HTMLInputElement>("Time step").value).toBe(
      "0.05",
    );

    await user.click(startRun());
    expect((await screen.findByTestId("stage")).textContent).toBe("1 drawn");
    expect(stat("Step")).toBe("0");

    await user.click(screen.getByRole("button", { name: "Take one step" }));
    await waitFor(() => expect(stat("Step")).toBe("1"));

    await user.click(screen.getByRole("button", { name: /Play/ }));
    await waitFor(() => expect(Number(stat("Step"))).toBeGreaterThan(1));
    expect(screen.getByText("Running")).toBeTruthy();
    await user.click(screen.getByRole("button", { name: /Pause/ }));
    expect(screen.getByRole("button", { name: /Play/ })).toBeTruthy();

    await user.click(
      screen.getByRole("button", { name: "Return to step zero" }),
    );
    await waitFor(() => expect(stat("Step")).toBe("0"));
  });

  it("stops at the run's stop rule", async () => {
    const user = start();
    await openColony(user);
    await user.type(screen.getByLabelText("Stop after steps"), "3");
    await user.click(startRun());
    await user.click(await screen.findByRole("button", { name: /Play/ }));
    expect(await screen.findByText("The run's stop rule holds")).toBeTruthy();
    expect(stat("Step")).toBe("3");
    expect(screen.getByRole("button", { name: /Play/ })).toBeTruthy();
  });

  it("says what is wrong with a run's settings, at the setting", async () => {
    const user = start();
    await openColony(user);
    const step = screen.getByLabelText("Time step");
    await user.clear(step);
    await user.tab();
    expect(step.getAttribute("aria-invalid")).toBe("true");
    expect(
      screen.getByText("This model states none. Give the run one."),
    ).toBeTruthy();

    await user.click(startRun());
    expect((await screen.findByRole("alert")).textContent).toContain(
      "This model states none",
    );
    await user.click(screen.getByRole("button", { name: "Dismiss" }));
    expect(screen.queryByRole("alert")).toBeNull();
  });

  it("shows what the model states", async () => {
    const user = start();
    await openColony(user);
    await user.click(screen.getByRole("tab", { name: "Model" }));
    expect(screen.getByRole("heading", { name: "Colony" })).toBeTruthy();
    expect(screen.getByText("1 founder")).toBeTruthy();
    expect(screen.getAllByText("Chamber").length).toBeGreaterThan(0);
  });

  it("shows the panel a person asks for", async () => {
    const user = start();
    await openColony(user);
    await user.click(screen.getByRole("tab", { name: "Display" }));
    expect(
      screen.getByText("Start the run to choose what the stage shows."),
    ).toBeTruthy();
    await user.click(screen.getByRole("tab", { name: "Settings" }));
    await user.click(startRun());
    await screen.findByTestId("stage");
    await user.click(screen.getByRole("tab", { name: "Display" }));
    expect(screen.getByText("Color by")).toBeTruthy();
    expect(screen.getByRole("switch", { name: "Show a slice" })).toBeTruthy();
    await user.click(screen.getByRole("tab", { name: "Cell" }));
    expect(
      screen.getByText("Click a cell on the stage to read its values here."),
    ).toBeTruthy();
  });

  it("reports a file that holds no document", async () => {
    const user = start({ "/notes.json": "[1, 2]" });
    await user.click(screen.getByRole("button", { name: /Open a document/ }));
    expect((await screen.findByRole("alert")).textContent).toContain(
      "no Model and no Run",
    );
  });
});
