// The model as code: the open model is shown in each language of the model
// API, and code that is typed becomes the model when it reads as one.

import {
  cleanup,
  fireEvent,
  render,
  screen,
  within,
} from "@testing-library/react";
import userEvent from "@testing-library/user-event";
import { afterEach, describe, expect, it, vi } from "vitest";

import { App } from "../src/app/App.tsx";
import { standInEngine, standInFiles } from "../src/engine/standin.ts";
import { placeOf, readCode } from "../src/model/code.ts";
import { highlight, loadHighlighter } from "../src/model/highlight.ts";
import { codeInks, KitProvider } from "@microsimulator/ui";
import { sourceOf, type Model } from "@microsimulator/model";

vi.mock("../src/run/Stage.tsx", () => ({
  shownSlice: () => 0,
  Stage: () => <div data-testid="stage" />,
}));

const path = "/models/colony.model.json";
const colony: Model = {
  apiVersion: "microsimulator.org/v1alpha1",
  kind: "Model",
  metadata: { name: "colony" },
  spec: {
    title: "Colony",
    strains: [{ name: "cell", growth: 0.5, founders: [{}] }],
    numerics: { timeStep: 0.05 },
  },
};

afterEach(() => {
  cleanup();
  window.localStorage.clear();
});

async function openCode() {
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
  await user.click(screen.getByRole("button", { name: "Code" }));
  const code = (await screen.findByLabelText(
    "The model in Python",
  )) as HTMLTextAreaElement;
  return { user, code };
}

describe("reading code", () => {
  it("gives the document with the model the text states", () => {
    const text = sourceOf(colony, "python");
    expect(readCode(text, "python", colony)).toMatchObject({ changed: false });
    const edited = readCode(text.replace("0.5", "0.75"), "python", colony);
    expect(edited).toMatchObject({ changed: true });
    expect(
      "document" in edited && (edited.document as Model).spec?.strains?.[0],
    ).toMatchObject({ growth: 0.75 });
  });

  it("says what is wrong and where", () => {
    const text = sourceOf(colony, "rust").replace(".grows(", ".grow(");
    const reading = readCode(text, "rust", colony);
    expect(reading).toMatchObject({
      problem: { message: expect.stringContaining("no verb `grow`") },
    });
    const from = "problem" in reading ? (reading.problem.from ?? 0) : 0;
    expect(text.slice(from, from + 4)).toBe("grow");
    expect(placeOf("ab\ncd", 4)).toEqual({ line: 2, column: 2 });
    // A model no builder accepts is a problem with no place in the text.
    expect(
      readCode(
        text.replace(".grow(", ".grows(").replace('"cell"', '""'),
        "rust",
        colony,
      ),
    ).toEqual({ problem: { message: "a strain needs a name" } });
  });
});

describe("coloring code", () => {
  it("names each part of a program, and loses none of its text", async () => {
    await loadHighlighter();
    for (const language of ["python", "cpp", "rust", "typescript"] as const) {
      const text = sourceOf(colony, language);
      const lines = highlight(text, language);
      expect(
        lines
          .map((line) => line.map((token) => token.content).join(""))
          .join("\n"),
      ).toBe(text);
      const inkOf = (content: string) =>
        lines.flat().find((token) => token.content === content)?.color;
      expect(inkOf('"cell"')).toBe(codeInks.string);
      // C++ writes the number with the letter that says it is a float.
      expect(
        lines.flat().find((token) => token.content.startsWith("0.5"))?.color,
      ).toBe(codeInks.number);
      expect(inkOf("grows")).toBe(codeInks.function);
    }
    // A name that begins with a capital is a type, whatever a grammar
    // takes it for, and `ms` is the library's namespace.
    const python = highlight(sourceOf(colony, "python"), "python").flat();
    const inkOf = (content: string) =>
      python.find((token) => token.content === content)?.color;
    expect(inkOf("Strain")).toBe(codeInks.type);
    expect(inkOf("ms")).toBe(codeInks.namespace);
    expect(inkOf("def")).toBe(codeInks.keyword);
    expect(inkOf("return")).toBe(codeInks.keyword);
    const rust = highlight(sourceOf(colony, "rust"), "rust").flat();
    expect(rust.find((token) => token.content === "ModelBuilder")?.color).toBe(
      codeInks.type,
    );
  });
});

describe("the Code panel", () => {
  it("shows the model in each language", async () => {
    const { user, code } = await openCode();
    expect(code.value).toBe(sourceOf(colony, "python"));
    await user.click(screen.getByRole("tab", { name: "Rust" }));
    const rust = (await screen.findByLabelText(
      "The model in Rust",
    )) as HTMLTextAreaElement;
    expect(rust.value).toBe(sourceOf(colony, "rust"));
    expect(rust.value).toContain('strain("cell").grows(0.5)');
  });

  it("makes code that reads as a model the model, and can undo it", async () => {
    const { user, code } = await openCode();
    fireEvent.change(code, {
      target: { value: code.value.replace("grows(0.5)", "grows(0.75)") },
    });
    await screen.findByText(/Reads as a model/);
    fireEvent.keyDown(code, { key: "Enter", metaKey: true });
    await screen.findByText(/This is the model/);
    expect(code.value).toContain("grows(0.75)");

    // The model's page shows what the code states.
    const outline = within(
      screen.getByRole("navigation", { name: "The parts of the model" }),
    );
    await user.click(outline.getByRole("button", { name: /cell/ }));
    expect(
      ((await screen.findByLabelText("Growth")) as HTMLTextAreaElement).value,
    ).toBe("0.75");

    await user.click(screen.getByRole("button", { name: "Undo" }));
    await user.click(screen.getByRole("button", { name: "Code" }));
    expect(
      (screen.getByLabelText("The model in Python") as HTMLTextAreaElement)
        .value,
    ).toContain("grows(0.5)");
  });

  it("keeps code that is not a model, and says where it is wrong", async () => {
    const { user, code } = await openCode();
    const wrong = code.value.replace(".grows(", ".grow(");
    fireEvent.change(code, { target: { value: wrong } });
    const problem = await screen.findByText(/a strain has no verb `grow`/);
    expect(problem.textContent).toMatch(/^Line \d+, column \d+: /);
    // Leaving the text does not lose it, and another language waits for it.
    fireEvent.blur(code);
    expect(code.value).toBe(wrong);
    await user.click(screen.getByRole("tab", { name: "C++" }));
    expect(screen.getByLabelText("The model in Python")).toBe(code);

    await user.click(screen.getByRole("button", { name: /Revert/ }));
    expect(code.value).toBe(sourceOf(colony, "python"));
  });
});
