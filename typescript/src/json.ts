// JSON as the specification reads and writes it: a strict reader that rejects
// what RFC 8259 does and an object that holds a key twice, and a writer of
// RFC 8785 canonical JSON.

export type JsonValue =
  null | boolean | number | string | JsonValue[] | JsonObject;

export interface JsonObject {
  [key: string]: JsonValue;
}

export function isObject(value: unknown): value is JsonObject {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

// Text that is not a JSON document.
export class JsonSyntaxError extends Error {
  readonly offset: number;

  constructor(reason: string, offset: number) {
    super(`${reason} at offset ${offset}`);
    this.name = "JsonSyntaxError";
    this.offset = offset;
  }
}

const maxDepth = 512;
const numberPattern = /-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/y;
const escapes: Readonly<Record<string, string>> = {
  '"': '"',
  "\\": "\\",
  "/": "/",
  b: "\b",
  f: "\f",
  n: "\n",
  r: "\r",
  t: "\t",
};

class Reader {
  readonly #text: string;
  #at = 0;

  constructor(text: string) {
    this.#text = text;
  }

  document(): JsonValue {
    const value = this.#value(0);
    this.#space();
    if (this.#at !== this.#text.length) {
      this.#fail("unexpected text after the document");
    }
    return value;
  }

  #fail(reason: string): never {
    throw new JsonSyntaxError(reason, this.#at);
  }

  #space(): void {
    while (" \t\n\r".includes(this.#text.charAt(this.#at) || "x")) {
      this.#at += 1;
    }
  }

  #take(literal: string): boolean {
    if (this.#text.startsWith(literal, this.#at)) {
      this.#at += literal.length;
      return true;
    }
    return false;
  }

  #value(depth: number): JsonValue {
    if (depth > maxDepth) {
      this.#fail("the document nests too deeply");
    }
    this.#space();
    const first = this.#text.charAt(this.#at);
    if (first === "{") {
      return this.#object(depth);
    }
    if (first === "[") {
      return this.#array(depth);
    }
    if (first === '"') {
      return this.#string();
    }
    if (this.#take("true")) {
      return true;
    }
    if (this.#take("false")) {
      return false;
    }
    if (this.#take("null")) {
      return null;
    }
    numberPattern.lastIndex = this.#at;
    const number = numberPattern.exec(this.#text);
    if (number === null) {
      this.#fail("expected a value");
    }
    this.#at += number[0].length;
    return Number(number[0]);
  }

  #object(depth: number): JsonObject {
    const object: JsonObject = {};
    this.#at += 1;
    this.#space();
    if (this.#take("}")) {
      return object;
    }
    for (;;) {
      this.#space();
      if (this.#text.charAt(this.#at) !== '"') {
        this.#fail("expected a key");
      }
      const key = this.#string();
      if (Object.hasOwn(object, key)) {
        this.#fail(`an object holds the key ${JSON.stringify(key)} twice`);
      }
      this.#space();
      if (!this.#take(":")) {
        this.#fail("expected ':'");
      }
      // Defined, not assigned, so that a key named __proto__ is a member.
      Object.defineProperty(object, key, {
        value: this.#value(depth + 1),
        enumerable: true,
        writable: true,
        configurable: true,
      });
      this.#space();
      if (this.#take("}")) {
        return object;
      }
      if (!this.#take(",")) {
        this.#fail("expected ',' or '}'");
      }
    }
  }

  #array(depth: number): JsonValue[] {
    const array: JsonValue[] = [];
    this.#at += 1;
    this.#space();
    if (this.#take("]")) {
      return array;
    }
    for (;;) {
      array.push(this.#value(depth + 1));
      this.#space();
      if (this.#take("]")) {
        return array;
      }
      if (!this.#take(",")) {
        this.#fail("expected ',' or ']'");
      }
    }
  }

  #string(): string {
    let held = "";
    this.#at += 1;
    for (;;) {
      const letter = this.#text.charAt(this.#at);
      if (letter === "") {
        this.#fail("a string does not end");
      }
      this.#at += 1;
      if (letter === '"') {
        return held;
      }
      if (letter < " ") {
        this.#fail("a string holds a control character");
      }
      if (letter !== "\\") {
        held += letter;
        continue;
      }
      const escape = this.#text.charAt(this.#at);
      this.#at += 1;
      if (escape === "u") {
        const digits = this.#text.slice(this.#at, this.#at + 4);
        if (!/^[0-9a-fA-F]{4}$/.test(digits)) {
          this.#fail("expected four hexadecimal digits");
        }
        held += String.fromCharCode(Number.parseInt(digits, 16));
        this.#at += 4;
      } else if (Object.hasOwn(escapes, escape)) {
        held += escapes[escape];
      } else {
        this.#fail("unknown escape");
      }
    }
  }
}

// Reads the text of a document. A number too large for binary64 reads as an
// infinity, which no member accepts.
export function parseDocument(text: string): JsonValue {
  return new Reader(text).document();
}

// A value as RFC 8785 canonical JSON: no white space, the members of an
// object in the order of their keys' UTF-16 code units, and each number as
// ECMAScript writes it.
export function canonicalJson(value: unknown): string {
  if (Array.isArray(value)) {
    return `[${value.map(canonicalJson).join(",")}]`;
  }
  if (isObject(value)) {
    const members = Object.keys(value)
      .filter((key) => value[key] !== undefined)
      .sort((first, second) => (first < second ? -1 : first > second ? 1 : 0))
      .map((key) => `${JSON.stringify(key)}:${canonicalJson(value[key])}`);
    return `{${members.join(",")}}`;
  }
  if (typeof value === "number" && !Number.isFinite(value)) {
    throw new RangeError("canonical JSON holds no infinity and no NaN");
  }
  return JSON.stringify(value);
}
