import { describe, expect, it } from "vitest";

import { canonicalJson, JsonSyntaxError, parseDocument } from "../src/json.ts";

describe("reading JSON", () => {
  it("reads what JSON.parse reads", () => {
    const text =
      '{"a": [1, -2.5e3, true, false, null, "x\\n\\u00e9\\ud83d\\ude00"], "b": {}}';
    expect(parseDocument(text)).toEqual(JSON.parse(text));
  });

  it("keeps a member named __proto__ as a member", () => {
    const value = parseDocument('{"__proto__": 1}') as Record<string, unknown>;
    expect(Object.keys(value)).toEqual(["__proto__"]);
    expect(Object.getPrototypeOf(value)).toBe(Object.prototype);
  });

  it.each([
    ['{"a": 1, "a": 2}', "a key twice"],
    ['{"a": NaN}', "NaN"],
    ['{"a": Infinity}', "Infinity"],
    ['{"a": 01}', "a leading zero"],
    ['{"a": 1,}', "a trailing comma"],
    ["{'a': 1}", "single quotes"],
    ['{"a": 1} x', "text after the document"],
    ['"a\tb"', "a control character in a string"],
    ["", "nothing"],
  ])("rejects %s (%s)", (text) => {
    expect(() => parseDocument(text)).toThrowError(JsonSyntaxError);
  });
});

describe("canonical JSON", () => {
  it("orders members by key and writes numbers as ECMAScript does", () => {
    expect(canonicalJson({ b: [1.0, 1e21, 1e-7, 0.1], a: "é\n", "": -0 })).toBe(
      '{"":0,"a":"é\\n","b":[1,1e+21,1e-7,0.1]}',
    );
  });

  it("orders keys by UTF-16 code unit", () => {
    expect(canonicalJson({ "\u{1f600}": 1, דּ: 2, a: 3, B: 4 })).toBe(
      '{"B":4,"a":3,"\u{1f600}":1,"דּ":2}',
    );
  });

  it("holds no infinity", () => {
    expect(() => canonicalJson([Number.POSITIVE_INFINITY])).toThrowError(
      RangeError,
    );
  });
});
