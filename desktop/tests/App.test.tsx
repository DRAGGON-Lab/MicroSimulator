import { cleanup, render, screen, waitFor } from "@testing-library/react";
import userEvent from "@testing-library/user-event";
import { afterEach, describe, expect, it, vi } from "vitest";

import { App } from "../src/app/App.tsx";
import { standInEngine, standInFiles } from "../src/engine/standin.ts";
import { KitProvider } from "@microsimulator/ui";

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
  engine = standInEngine(),
) {
  const files = standInFiles(held);
  files.next = Object.keys(held)[0] ?? null;
  render(
    <KitProvider theme="dark">
      <App platform={{ engine, files, native: false }} />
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
  // The dock sets its panels out after the workspace is drawn.
  await user.click(await screen.findByRole("tab", { name: "Engine" }));
  await screen.findByLabelText("Time step");
}

const restart = () =>
  screen.getByRole("button", { name: "Restart with these settings" });

afterEach(cleanup);

describe("the app", () => {
  it("offers the models that come with it", () => {
    start();
    // The name stands in the title bar and at the head of the page.
    expect(screen.getAllByRole("img", { name: "MicroSimulator" })).toHaveLength(
      2,
    );
    const trap = screen.getByRole("button", { name: /Microfluidic trap/ });
    expect(trap.textContent).toContain("Layout, 1 strain, nutrient");
  });

  it("introduces named channels and explains the stationary cell and square in About", async () => {
    const user = start();
    const channels = screen.getByRole("button", { name: /Named channels/ });
    expect(channels.textContent).toContain("Compare reporters and signals");
    await user.click(channels);
    await user.click(await screen.findByRole("button", { name: /About/ }));
    const description =
      await screen.findByLabelText<HTMLTextAreaElement>("Description");
    expect(description.value).toContain("does not grow");
    expect(description.value).toContain("slice of the surrounding medium");
  });

  it("opens a document and runs it", async () => {
    const user = start();
    await openColony(user);
    // The run's settings start as the document states them.
    expect(screen.getByLabelText<HTMLInputElement>("Time step").value).toBe(
      "0.05",
    );
    // Its founders stand on the stage without being asked for.
    expect((await screen.findByTestId("stage")).textContent).toBe("1 drawn");
    expect(stat("Step")).toBe("0");
    expect(stat("Cell")).toBe("1");
    expect(stat("Biomass (µm³)")).toBe("2.3562");

    await user.click(screen.getByRole("button", { name: "Take one step" }));
    await waitFor(() => expect(stat("Step")).toBe("1"));
    expect(stat("Cell")).toBe("1");
    expect(stat("Biomass (µm³)")).toBe("2.4347");

    await user.click(screen.getByRole("button", { name: /Play/ }));
    await waitFor(() => expect(Number(stat("Step"))).toBeGreaterThan(1));
    // Over the stage and in the sidebar.
    expect(screen.getAllByText("Running")).toHaveLength(2);
    await user.click(screen.getByRole("button", { name: /Pause/ }));
    expect(screen.getByRole("button", { name: /Play/ })).toBeTruthy();

    await user.click(
      screen.getByRole("button", { name: "Return to step zero" }),
    );
    await waitFor(() => expect(stat("Step")).toBe("0"));
  });

  it("puts no run on the stage while the engine finds an issue", async () => {
    const engine = standInEngine();
    const opened = vi.spyOn(engine, "open");
    engine.validate = async () => [
      { path: "$.spec.strains[0].name", message: "the strain is at fault" },
    ];
    const user = start(undefined, engine);
    await openColony(user);
    await screen.findAllByText("1 issue");
    expect(opened).not.toHaveBeenCalled();
    expect(screen.getByText("The model cannot run yet")).toBeTruthy();
    expect(screen.queryByText("That did not work")).toBeNull();
  });

  it("plays the document as edited, before the engine has checked it", async () => {
    const engine = standInEngine();
    const opened = vi.spyOn(engine, "open");
    const user = start(undefined, engine);
    await openColony(user);
    await screen.findByTestId("stage");
    engine.validate = () => new Promise(() => undefined);
    await user.click(await screen.findByRole("button", { name: /About/ }));
    await user.type(await screen.findByLabelText("Description"), "Edited");
    await user.tab();
    await user.click(screen.getByRole("tab", { name: "Run" }));
    await user.click(await screen.findByRole("button", { name: /Play/ }));
    await waitFor(() =>
      expect(opened.mock.lastCall?.[0]).toContain('"Edited"'),
    );
    await waitFor(() => expect(Number(stat("Step"))).toBeGreaterThan(0));
    await user.click(screen.getByRole("button", { name: /Pause/ }));
  });

  it("stops at the run's stop rule", async () => {
    const user = start();
    await openColony(user);
    await screen.findByTestId("stage");
    // A setting changed before a step is taken is the run's from the start.
    await user.type(screen.getByLabelText("Stop after steps"), "3");
    await user.tab();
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

    await user.click(restart());
    expect(await screen.findByText("That did not work")).toBeTruthy();
    await user.click(screen.getByRole("button", { name: "Dismiss" }));
    expect(screen.queryByText("That did not work")).toBeNull();
  });

  it("toggles EPS layers independently without changing the reported amount", async () => {
    const engine = standInEngine();
    const read = engine.frame;
    engine.frame = async (velocity) => {
      const frame = await read(velocity);
      return {
        ...frame,
        scene: {
          ...frame.scene,
          matrix: [
            {
              signal: 0,
              mobileAmount: 3,
              coatings: [{ slot: 0, amount: 1, thickness: 0.1 }],
              film: [{ face: 4, amount: 2 }],
              fragments: [],
            },
          ],
        },
      };
    };
    const user = start(undefined, engine);
    await openColony(user);
    await screen.findByTestId("stage");
    await user.click(screen.getByRole("tab", { name: "Display" }));
    const amount = await screen.findByText("signal total");
    const toggle = (name: string) => screen.getByRole("checkbox", { name });
    expect(amount.parentElement?.textContent).toContain("6");
    await user.click(toggle("Wall film"));
    expect(toggle("Wall film").getAttribute("aria-checked")).toBe("false");
    expect(toggle("Cell coating").getAttribute("aria-checked")).toBe("true");
    await user.click(toggle("Dissolved EPS"));
    expect(
      screen
        .getByRole("switch", { name: "Show a slice" })
        .getAttribute("aria-checked"),
    ).toBe("false");
    expect(amount.parentElement?.textContent).toContain("6");
  });

  it("shows the panel a person asks for", async () => {
    const user = start();
    await openColony(user);
    await screen.findByTestId("stage");
    await user.click(screen.getByRole("tab", { name: "Display" }));
    expect(await screen.findByText("Color by")).toBeTruthy();
    expect(screen.getByRole("switch", { name: "Show a slice" })).toBeTruthy();
    // The values a signal's colors span, and the flow over the slice.
    expect(screen.getByLabelText("Color range").textContent).toContain(
      "The values on show",
    );
    expect(screen.getByLabelText("Draw").textContent).toContain(
      "Flow disturbance",
    );
    await user.click(screen.getByRole("tab", { name: "Cell" }));
    expect(
      await screen.findByText(
        "Click a cell on the stage to read its values here.",
      ),
    ).toBeTruthy();
  });

  it("goes back to the library, and asks first when a run is under way", async () => {
    const user = start();
    await openColony(user);
    await screen.findByTestId("stage");
    await user.click(screen.getByRole("button", { name: /Library/ }));
    expect(
      await screen.findByRole("button", { name: /Microfluidic trap/ }),
    ).toBeTruthy();

    await openColony(user);
    await screen.findByTestId("stage");
    await user.click(screen.getByRole("button", { name: "Take one step" }));
    await waitFor(() => expect(stat("Step")).toBe("1"));
    await user.click(screen.getByRole("button", { name: "Go to the library" }));
    expect(await screen.findByText("Leave Colony?")).toBeTruthy();
    await user.click(screen.getByRole("button", { name: "Stay" }));
    expect(stat("Step")).toBe("1");
    await user.click(screen.getByRole("button", { name: /Library/ }));
    await user.click(await screen.findByRole("button", { name: "Leave" }));
    expect(
      await screen.findByRole("button", { name: /Microfluidic trap/ }),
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
