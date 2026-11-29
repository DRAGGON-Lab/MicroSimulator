import { describe, expect, it } from "vitest";

import { JsonSyntaxError, parseDocument } from "../src/json.ts";
import { validateDocument } from "../src/validate.ts";
import {
  fixture,
  fixtureNames,
  fixtureText,
  validDocuments,
} from "./fixtures.ts";

interface IndexEntry {
  file: string;
  reason: string;
  path: string | null;
  schema: string | null;
  schemaRejects: boolean;
}

const index = fixture("invalid", "index.json") as unknown as IndexEntry[];

describe("validating", () => {
  it.each(validDocuments())("%s raises no issue", (name) => {
    expect(validateDocument(fixture("examples", name))).toEqual([]);
  });

  it.each(index.map((entry) => [entry.file, entry] as const))(
    "%s is rejected where the index says",
    (file, entry) => {
      const text = fixtureText("invalid", file);
      if (entry.path === null) {
        expect(() => parseDocument(text)).toThrowError(JsonSyntaxError);
        return;
      }
      const issues = validateDocument(parseDocument(text));
      expect(issues[0]?.path, issues[0]?.message).toBe(entry.path);
    },
  );

  it("is held to every invalid document of the specification", () => {
    expect(index.map((entry) => entry.file)).toEqual(
      fixtureNames("invalid").filter((name) => name !== "index.json"),
    );
  });
});
