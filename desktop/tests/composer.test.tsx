import {
  cleanup,
  render,
  screen,
  waitFor,
  within,
} from "@testing-library/react";
import userEvent from "@testing-library/user-event";
import { afterEach, describe, expect, it, vi } from "vitest";

import { App } from "../src/app/App.tsx";
import { standInEngine, standInFiles } from "../src/engine/standin.ts";
import { KitProvider } from "@microsimulator/ui";

vi.mock("../src/run/Stage.tsx", () => ({
  shownSlice: () => 0,
  Stage: () => <div data-testid="stage" />,
}));

const path = "/models/colony.model.json";
const colony = {
  apiVersion: "microsimulator.org/v1alpha1",
  kind: "Model",
  metadata: { name: "colony" },
  spec: {
    title: "Colony",
    strains: [{ name: "cell", growth: 0.5, founders: [{}] }],
    environment: {
      device: { type: "Dish" },
      media: [{ signal: "nutrient", diffusion: 1 }],
    },
    numerics: { timeStep: 0.05 },
  },
};

async function compose() {
  const files = standInFiles({ [path]: JSON.stringify(colony) });
  files.next = path;
  render(
    <KitProvider theme="dark">
      <App platform={{ engine: standInEngine(), files, native: false }} />
    </KitProvider>,
  );
  const user = userEvent.setup();
  await user.click(screen.getByRole("button", { name: /Open a document/ }));
  await screen.findByText("colony.model.json");
  const outline = within(
    await screen.findByRole("navigation", { name: "The parts of the model" }),
  );
  // A part chosen in the outline opens on the model's page.
  await user.click(outline.getByRole("button", { name: /About/ }));
  await screen.findByLabelText("Title");
  return {
    user,
    files,
    outline,
    saved: () => JSON.parse(files.held.get(path)!),
  };
}

// Types into a field in place of what it holds, and leaves it.
async function retype(
  user: ReturnType<typeof userEvent.setup>,
  field: HTMLElement,
  text: string,
) {
  await user.clear(field);
  if (text !== "") {
    await user.type(field, text.replace(/[{[]/g, "$&$&"));
  }
  await user.tab();
}

async function save(user: ReturnType<typeof userEvent.setup>) {
  await user.keyboard("{Meta>}s{/Meta}");
}

afterEach(cleanup);

describe("the composer", () => {
  it("shows what a model states, and its defaults where it states nothing", async () => {
    const { user, outline } = await compose();
    expect(screen.getByLabelText<HTMLInputElement>("Title").value).toBe(
      "Colony",
    );

    await user.click(outline.getByRole("button", { name: /Mechanics/ }));
    const friction =
      screen.getByLabelText<HTMLInputElement>("Surface friction");
    expect(friction.value).toBe("");
    expect(friction.placeholder).toBe("0");
  });

  it("edits the division law separately from a strain override", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: /Mechanics/ }));
    await user.click(screen.getByLabelText("Daughter orientation"));
    await user.click(
      await screen.findByRole("option", { name: "Turn about an axis" }),
    );
    await user.click(outline.getByRole("button", { name: /cell/ }));
    await user.click(screen.getByLabelText("Divides"));
    await user.click(
      await screen.findByRole("option", { name: /At a length/ }),
    );
    await user.click(screen.getByLabelText("Daughter orientation"));
    await user.click(
      await screen.findByRole("option", {
        name: "XY component jitter (legacy)",
      }),
    );
    await user.click(screen.getByLabelText("Daughter orientation"));
    await user.click(
      await screen.findByRole("option", { name: "Copy parent axis" }),
    );
    await save(user);
    await waitFor(() =>
      expect(saved().spec.strains[0].divisionOrientation).toEqual({
        type: "Exact",
      }),
    );
    expect(saved().spec.strains[0]).not.toHaveProperty("jitter");
    expect(saved().spec.divisionOrientation).toEqual({
      type: "Planar",
      axis: [0, 0, 1],
      angle: { type: "Uniform", lower: -0.001, upper: 0.001 },
    });
  });

  it("writes an edit into the document, and nothing else", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: /Mechanics/ }));
    await retype(user, screen.getByLabelText("Contact stiffness"), "2.5");
    expect(screen.getByText("Edited")).toBeTruthy();
    await save(user);
    await waitFor(() =>
      expect(saved().spec.mechanics).toEqual({ contactStiffness: 2.5 }),
    );
    expect(saved().spec.strains).toEqual(colony.spec.strains);
    expect(screen.queryByText("Edited")).toBeNull();

    // Clearing the field states nothing again.
    await retype(user, screen.getByLabelText("Contact stiffness"), "");
    await save(user);
    await waitFor(() => expect(saved().spec).not.toHaveProperty("mechanics"));
  });

  it("undoes and redoes an edit", async () => {
    const { user, outline } = await compose();
    await user.click(outline.getByRole("button", { name: /cell/ }));
    await retype(user, screen.getByLabelText("Name"), "E. coli");
    expect(outline.getByText("E. coli")).toBeTruthy();

    await user.click(screen.getByRole("button", { name: "Undo" }));
    expect(outline.getByText("cell")).toBeTruthy();
    expect(screen.getByLabelText<HTMLInputElement>("Name").value).toBe("cell");
    await user.click(screen.getByRole("button", { name: "Redo" }));
    expect(outline.getByText("E. coli")).toBeTruthy();
  });

  it("reads a rule as a formula and writes one back", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: /cell/ }));
    const growth = screen.getByLabelText<HTMLTextAreaElement>("Growth");
    expect(growth.value).toBe("0.5");

    await retype(user, growth, "nutrient / (5 + nutrient)");
    expect(screen.getByText("Reads signal nutrient.")).toBeTruthy();
    await save(user);
    await waitFor(() =>
      expect(saved().spec.strains[0].growth).toEqual({
        op: "Divide",
        args: [
          { signal: "nutrient" },
          { op: "Add", args: [5, { signal: "nutrient" }] },
        ],
      }),
    );
  });

  it("says what is wrong with a formula, and keeps the rule it had", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: /cell/ }));
    const growth = screen.getByLabelText<HTMLTextAreaElement>("Growth");
    await retype(user, growth, "toxin * 2");
    expect(
      screen.getByText(/'toxin' is no signal, species, or property/),
    ).toBeTruthy();
    expect(growth.getAttribute("aria-invalid")).toBe("true");
    // What was typed stays, to be put right.
    expect(growth.value).toBe("toxin * 2");
    await save(user);
    await waitFor(() => expect(saved().spec.strains[0].growth).toBe(0.5));
  });

  it("adds a strain, and reports one that cannot run where it is", async () => {
    const { user, outline } = await compose();
    await user.click(outline.getByRole("button", { name: "Add a strain" }));
    expect(screen.getByRole("heading", { name: "strain" })).toBeTruthy();

    await retype(user, screen.getByLabelText("Name"), "cell");
    expect(screen.getByText("strain 'cell' is named twice")).toBeTruthy();
    expect(screen.getAllByText("1 issue").length).toBeGreaterThan(0);

    await user.click(screen.getByRole("button", { name: /Remove strain/ }));
    expect(screen.queryByText("strain 'cell' is named twice")).toBeNull();
    expect(outline.getAllByText("cell")).toHaveLength(1);
  });

  it("changes the device, with what the new one needs", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: /Environment/ }));
    expect(screen.getByLabelText<HTMLInputElement>("Radius").placeholder).toBe(
      "30",
    );
    await user.click(screen.getByLabelText("Kind"));
    await user.click(await screen.findByRole("option", { name: "Layout" }));
    await save(user);
    await waitFor(() =>
      expect(saved().spec.environment.device).toEqual({
        type: "Layout",
        boxes: [{ low: [0, 0, 0], high: [100, 40, 2] }],
        size: [100, 40],
      }),
    );
  });

  it("renames a signal everywhere the model names it", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: /cell/ }));
    await retype(user, screen.getByLabelText("Growth"), "nutrient / 2");
    await user.click(outline.getByRole("button", { name: /Names/ }));
    await retype(
      user,
      screen.getByLabelText("The name of signal nutrient"),
      "glucose",
    );
    await save(user);
    await waitFor(() =>
      expect(saved().spec.environment.media[0].signal).toBe("glucose"),
    );
    expect(saved().spec.strains[0].growth).toEqual({
      op: "Divide",
      args: [{ signal: "glucose" }, 2],
    });
    expect(screen.queryByText(/issue/)).toBeNull();
  });

  it("renames a strain where others become it", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: "Add a strain" }));
    await user.click(screen.getByRole("button", { name: /Add a change/ }));
    await user.click(outline.getByRole("button", { name: /^cell/ }));
    await retype(user, screen.getByLabelText("Name"), "E. coli");
    await save(user);
    await waitFor(() => expect(saved().spec.strains[0].name).toBe("E. coli"));
    expect(saved().spec.strains[1].transitions[0].target).toBe("E. coli");
  });

  it("gives a founder levels of its own", async () => {
    const { user, outline, saved } = await compose();
    await user.click(outline.getByRole("button", { name: /cell/ }));
    await retype(user, screen.getByLabelText("Growth"), "species(GFP) + 1");
    await user.click(
      screen.getAllByRole("button", { name: /Add a species$/ }).at(-1)!,
    );
    await retype(
      user,
      screen.getByLabelText("Starts with: the value for GFP"),
      "2.5",
    );
    await save(user);
    await waitFor(() =>
      expect(saved().spec.strains[0].founders[0].species).toEqual([
        { name: "GFP", value: 2.5 },
      ]),
    );
  });

  it("starts a new model that can run", async () => {
    const { user } = await compose();
    await user.keyboard("{Meta>}n{/Meta}");
    expect(await screen.findByText("Not saved to a file")).toBeTruthy();
    await user.click(
      within(
        screen.getByRole("navigation", { name: "The parts of the model" }),
      ).getByRole("button", { name: /About/ }),
    );
    await waitFor(() =>
      expect(screen.getByLabelText<HTMLInputElement>("Title").value).toBe(
        "Untitled model",
      ),
    );
    expect(screen.queryByText(/issue/)).toBeNull();
  });
});
