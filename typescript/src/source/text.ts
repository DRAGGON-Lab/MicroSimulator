// Reads source text in Python, C++, Rust, or TypeScript into its shape: the
// names, calls, brackets, and operators of the builder calls a program is
// made of, with where in the text each stands.

import type { Language } from "./printer.ts";

// Source text that is not a builder program, and where in the text.
export class SourceError extends Error {
  // The offsets of the text at fault: its start, and one past its end.
  readonly from: number;
  readonly to: number;

  constructor(message: string, from: number, to: number) {
    super(message);
    this.name = "SourceError";
    this.from = from;
    this.to = Math.max(to, from + 1);
  }
}

interface Span {
  from: number;
  to: number;
}

// One value among the items of a call or of brackets, with the name it is
// given when it is given one.
export interface Item {
  name?: string;
  // The key of a dictionary's entry, where it is not a plain name.
  key?: Shape;
  value: Shape;
}

export type Shape = Span &
  (
    | { s: "num"; v: number }
    | { s: "str"; v: string }
    // A name, with the names it is reached through: `ms.GridFace.XLower`.
    | { s: "name"; path: string[] }
    | { s: "member"; on: Shape; name: string }
    | { s: "call"; callee: Shape; items: Item[]; braces: boolean }
    | { s: "seq"; open: "[" | "(" | "{"; items: Item[] }
    | { s: "unary"; op: string; arg: Shape }
    | { s: "binary"; op: string; left: Shape; right: Shape }
  );

export interface Statement {
  // The name bound, or nothing for the value a program gives back.
  name?: string;
  // The type a C++ declaration names.
  type?: string[];
  value: Shape;
}

interface Token extends Span {
  kind: "num" | "str" | "name" | "punct" | "newline" | "end";
  text: string;
  value?: number | string;
}

const puncts = [
  "::",
  "**",
  "<=",
  ">=",
  "==",
  "!=",
  "&&",
  "||",
  "->",
  "=>",
  "(",
  ")",
  "[",
  "]",
  "{",
  "}",
  ",",
  ".",
  ":",
  ";",
  "=",
  "+",
  "-",
  "*",
  "/",
  "<",
  ">",
  "&",
  "|",
  "~",
  "!",
  "#",
  "?",
];

function tokens(text: string, language: Language): Token[] {
  const found: Token[] = [];
  const python = language === "python";
  let depth = 0;
  let at = 0;
  const push = (
    kind: Token["kind"],
    from: number,
    to: number,
    value?: number | string,
  ) => {
    found.push({
      kind,
      text: text.slice(from, to),
      from,
      to,
      ...(value === undefined ? {} : { value }),
    });
  };
  while (at < text.length) {
    const letter = text[at] as string;
    if (letter === "\n") {
      if (python && depth === 0) {
        push("newline", at, at + 1);
      }
      at += 1;
      continue;
    }
    if (/\s/.test(letter)) {
      at += 1;
      continue;
    }
    const comment = python ? letter === "#" : text.startsWith("//", at);
    // A line of the C++ preprocessor says nothing of the model.
    const directive = language === "cpp" && letter === "#";
    if (comment || directive) {
      const end = text.indexOf("\n", at);
      at = end === -1 ? text.length : end;
      continue;
    }
    if (text.startsWith("/*", at)) {
      const end = text.indexOf("*/", at + 2);
      at = end === -1 ? text.length : end + 2;
      continue;
    }
    // A C++ raw string holds its text as written.
    const raw = /^R"([^()\s]*)\(/.exec(text.slice(at, at + 24));
    if (language === "cpp" && raw !== null) {
      const close = `)${raw[1]}"`;
      const end = text.indexOf(close, at + raw[0].length);
      if (end === -1) {
        throw new SourceError(
          "a raw string is not closed",
          at,
          at + raw[0].length,
        );
      }
      push("str", at, end + close.length, text.slice(at + raw[0].length, end));
      at = end + close.length;
      continue;
    }
    if (
      letter === '"' ||
      (letter === "'" && language !== "rust" && language !== "cpp")
    ) {
      let end = at + 1;
      while (end < text.length && text[end] !== letter && text[end] !== "\n") {
        end += text[end] === "\\" ? 2 : 1;
      }
      if (text[end] !== letter) {
        throw new SourceError("a string is not closed", at, end);
      }
      let value: string;
      try {
        const body = text.slice(at + 1, end);
        value = JSON.parse(
          letter === '"'
            ? `"${body}"`
            : `"${body.replace(/\\'/g, "'").replace(/"/g, '\\"')}"`,
        ) as string;
      } catch {
        throw new SourceError(
          "a string holds an escape that is not read",
          at,
          end + 1,
        );
      }
      push("str", at, end + 1, value);
      at = end + 1;
      continue;
    }
    const number = /^(\d[\d_']*\.?[\d_']*|\.\d[\d_']*)([eE][+-]?\d+)?/.exec(
      text.slice(at, at + 64),
    );
    if (
      number !== null &&
      !(
        number[0].endsWith(".") &&
        /[A-Za-z_]/.test(text[at + number[0].length] ?? "")
      )
    ) {
      let end = at + number[0].length;
      const digits = number[0].replace(/[_']/g, "");
      // A suffix that names the number's type says nothing of its value.
      const suffix = /^(f32|f64|u32|u64|usize|[fFuUlL]+)\b/.exec(
        text.slice(end, end + 8),
      );
      if (
        suffix !== null &&
        language !== "python" &&
        language !== "typescript"
      ) {
        end += suffix[0].length;
      }
      push("num", at, end, Number(digits));
      at = end;
      continue;
    }
    const name = /^[A-Za-z_$][\w$]*/.exec(text.slice(at, at + 128));
    if (name !== null) {
      push("name", at, at + name[0].length);
      at += name[0].length;
      continue;
    }
    const punct = puncts.find((candidate) => text.startsWith(candidate, at));
    if (punct === undefined) {
      throw new SourceError(`\`${letter}\` is not read here`, at, at + 1);
    }
    if ("([{".includes(punct)) {
      depth += 1;
    } else if (")]}".includes(punct)) {
      depth = Math.max(0, depth - 1);
    }
    push("punct", at, at + punct.length);
    at += punct.length;
  }
  push("end", text.length, text.length);
  return found;
}

// How tightly each operator a language writes between operands binds.
const binaries: Record<Language, Record<string, number>> = {
  python: {
    "|": 1,
    "&": 2,
    "<": 0,
    "<=": 0,
    ">": 0,
    ">=": 0,
    "==": 0,
    "!=": 0,
    "+": 4,
    "-": 4,
    "*": 5,
    "/": 5,
    "**": 7,
  },
  cpp: {
    "||": 1,
    "&&": 2,
    "==": 3,
    "!=": 3,
    "<": 3.5,
    "<=": 3.5,
    ">": 3.5,
    ">=": 3.5,
    "+": 4,
    "-": 4,
    "*": 5,
    "/": 5,
  },
  rust: { "+": 4, "-": 4, "*": 5, "/": 5 },
  typescript: { "+": 4, "-": 4, "*": 5, "/": 5 },
};
const unaryBinds = 6;

// The words that begin a statement that says nothing of the model, and the
// token each such statement runs through.
const skipped: Record<Language, Record<string, string>> = {
  python: { import: "newline", from: "newline", def: "newline" },
  cpp: { namespace: ";", using: ";" },
  rust: { use: ";", pub: "{", fn: "{" },
  typescript: { import: ";", export: "{", function: "{" },
};
const keywords = new Set([
  "const",
  "let",
  "mut",
  "auto",
  "var",
  "final",
  "static",
  "constexpr",
  "await",
]);

class Reader {
  readonly #tokens: Token[];
  readonly #language: Language;
  #at = 0;

  constructor(text: string, language: Language) {
    this.#language = language;
    this.#tokens = tokens(text, language);
  }

  get #ended(): boolean {
    return (this.#tokens[this.#at] as Token).kind === "end";
  }

  get #next(): Token {
    return this.#tokens[this.#at] as Token;
  }

  #peek(offset = 1): Token {
    return this.#tokens[
      Math.min(this.#at + offset, this.#tokens.length - 1)
    ] as Token;
  }

  #is(text: string, token = this.#next): boolean {
    return (
      (token.kind === "punct" || token.kind === "name") && token.text === text
    );
  }

  #take(): Token {
    const token = this.#next;
    this.#at += 1;
    return token;
  }

  #expect(text: string): Token {
    if (!this.#is(text)) {
      const found =
        this.#next.kind === "end"
          ? "the end of the text"
          : `\`${this.#next.text}\``;
      throw new SourceError(
        `\`${text}\` belongs here, where ${found} is`,
        this.#next.from,
        this.#next.to,
      );
    }
    return this.#take();
  }

  #fail(what: string): never {
    const found =
      this.#next.kind === "end"
        ? "the text ends"
        : `\`${this.#next.text.trim() || "a new line"}\` is`;
    throw new SourceError(
      `${what} belongs here, where ${found}`,
      this.#next.from,
      this.#next.to,
    );
  }

  // The items between brackets, each a value, a value with a name, or a
  // key with its value.
  #items(close: string): Item[] {
    const items: Item[] = [];
    while (!this.#is(close)) {
      const named =
        this.#next.kind === "name" &&
        (this.#is("=", this.#peek()) ||
          (this.#is(":", this.#peek()) && !this.#is("::", this.#peek())));
      if (
        this.#is(".") &&
        this.#peek().kind === "name" &&
        this.#is("=", this.#peek(2))
      ) {
        // A C++ designated member: `.name = value`.
        this.#take();
        const name = this.#take().text;
        this.#take();
        items.push({ name, value: this.expression(0) });
      } else if (named) {
        const name = this.#take().text;
        this.#take();
        items.push({ name, value: this.expression(0) });
      } else {
        const value = this.expression(0);
        if (this.#is(":")) {
          this.#take();
          items.push(
            value.s === "str"
              ? { name: value.v, value: this.expression(0) }
              : { key: value, value: this.expression(0) },
          );
        } else {
          items.push({ value });
        }
      }
      if (!this.#is(close)) {
        this.#expect(",");
      }
    }
    this.#take();
    return items;
  }

  #primary(): Shape {
    const token = this.#take();
    const { from } = token;
    if (token.kind === "num") {
      return { s: "num", v: token.value as number, from, to: token.to };
    }
    if (token.kind === "str") {
      return { s: "str", v: token.value as string, from, to: token.to };
    }
    if (token.kind === "name") {
      if (token.text === "new" && this.#next.kind === "name") {
        return this.#primary();
      }
      // A Rust macro that makes a list: `vec![...]`.
      if (this.#is("!") && this.#is("[", this.#peek())) {
        this.#take();
        this.#take();
        const items = this.#items("]");
        return { s: "seq", open: "[", items, from, to: this.#peek(-1).to };
      }
      return { s: "name", path: [token.text], from, to: token.to };
    }
    if (token.kind === "punct") {
      if (token.text === "(" || token.text === "[" || token.text === "{") {
        const close = { "(": ")", "[": "]", "{": "}" }[token.text] as string;
        const items = this.#items(close);
        const to = this.#peek(-1).to;
        // Brackets around one value only group it.
        const only = items[0];
        if (
          token.text === "(" &&
          items.length === 1 &&
          only !== undefined &&
          only.name === undefined
        ) {
          const trailing = this.#tokens[this.#at - 2];
          if (trailing === undefined || trailing.text !== ",") {
            return { ...only.value, from, to };
          }
        }
        return { s: "seq", open: token.text, items, from, to };
      }
      if (token.text === "-" || token.text === "~" || token.text === "!") {
        const arg = this.expression(unaryBinds);
        return { s: "unary", op: token.text, arg, from, to: arg.to };
      }
      if (token.text === "&" || token.text === "+") {
        // A borrow in Rust, or a sign: the value itself.
        return this.expression(unaryBinds);
      }
    }
    this.#at -= 1;
    return this.#fail("a value");
  }

  #postfix(): Shape {
    let shape = this.#primary();
    for (;;) {
      if ((this.#is(".") || this.#is("::")) && this.#peek().kind === "name") {
        const separator = this.#take().text;
        const name = this.#take();
        shape =
          shape.s === "name" && (separator === "::" || !this.#is("("))
            ? {
                s: "name",
                path: [...shape.path, name.text],
                from: shape.from,
                to: name.to,
              }
            : {
                s: "member",
                on: shape,
                name: name.text,
                from: shape.from,
                to: name.to,
              };
      } else if (this.#is("(")) {
        this.#take();
        const items = this.#items(")");
        shape = {
          s: "call",
          callee: shape,
          items,
          braces: false,
          from: shape.from,
          to: this.#peek(-1).to,
        };
      } else if (
        this.#is("{") &&
        this.#language === "cpp" &&
        shape.s === "name"
      ) {
        this.#take();
        const items = this.#items("}");
        shape = {
          s: "call",
          callee: shape,
          items,
          braces: true,
          from: shape.from,
          to: this.#peek(-1).to,
        };
      } else if (
        this.#is("?") ||
        (this.#is("!") && this.#language === "typescript")
      ) {
        this.#take();
      } else {
        return shape;
      }
    }
  }

  expression(binds: number): Shape {
    let left = this.#postfix();
    for (;;) {
      const op = this.#next.kind === "punct" ? this.#next.text : "";
      const own = binaries[this.#language][op];
      if (own === undefined || own < binds) {
        return left;
      }
      this.#take();
      // `**` groups from the right, and every other operator from the left.
      const right = this.expression(op === "**" ? own : own + 0.01);
      left = { s: "binary", op, left, right, from: left.from, to: right.to };
    }
  }

  #skipThrough(end: string): void {
    while (this.#next.kind !== "end") {
      const token = this.#take();
      if (
        token.kind === end ||
        (token.kind === "punct" && token.text === end)
      ) {
        return;
      }
    }
  }

  // The names of a path such as `ms::Signal`, when one stands here.
  #path(): string[] | undefined {
    const start = this.#at;
    if (this.#next.kind !== "name") {
      return undefined;
    }
    const path = [this.#take().text];
    while ((this.#is("::") || this.#is(".")) && this.#peek().kind === "name") {
      this.#take();
      path.push(this.#take().text);
    }
    if (this.#next.kind === "name") {
      return path;
    }
    this.#at = start;
    return undefined;
  }

  statements(): Statement[] {
    const found: Statement[] = [];
    const finish = () => {
      if (this.#next.kind === "newline" || this.#is(";")) {
        this.#take();
      } else if (this.#next.kind !== "end" && !this.#is("}")) {
        this.#fail(this.#language === "python" ? "the end of the line" : "`;`");
      }
    };
    while (this.#next.kind !== "end") {
      const token = this.#next;
      if (token.kind === "newline" || this.#is(";") || this.#is("}")) {
        this.#take();
        continue;
      }
      const skip =
        token.kind === "name" ? skipped[this.#language][token.text] : undefined;
      if (skip !== undefined) {
        this.#skipThrough(skip);
        continue;
      }
      if (this.#is("return")) {
        this.#take();
        found.push({ value: this.expression(0) });
        finish();
        continue;
      }
      while (this.#next.kind === "name" && keywords.has(this.#next.text)) {
        this.#take();
      }
      // A C++ declaration names a type before the name it binds.
      const type = this.#language === "cpp" ? this.#path() : undefined;
      if (type !== undefined) {
        const name = this.#take();
        if (
          this.#is("(") &&
          this.#is(")", this.#peek()) &&
          this.#is("{", this.#peek(2))
        ) {
          // The function the program is the body of.
          this.#skipThrough("{");
          continue;
        }
        if (this.#is("=")) {
          this.#take();
          found.push({ name: name.text, type, value: this.expression(0) });
        } else if (this.#is("{") || this.#is("(")) {
          const close = this.#take().text === "{" ? "}" : ")";
          const items = this.#items(close);
          const callee: Shape = {
            s: "name",
            path: type,
            from: token.from,
            to: name.to,
          };
          found.push({
            name: name.text,
            type,
            value: {
              s: "call",
              callee,
              items,
              braces: true,
              from: token.from,
              to: this.#peek(-1).to,
            },
          });
        } else {
          this.#fail("`=` or `{`");
        }
        finish();
        continue;
      }
      const bound =
        this.#next.kind === "name" &&
        (this.#is("=", this.#peek()) || this.#is(":", this.#peek()));
      if (bound) {
        const name = this.#take().text;
        if (this.#is(":")) {
          // A type the binding states, which the value says again.
          while (
            !this.#is("=") &&
            !this.#ended &&
            this.#next.kind !== "newline" &&
            !this.#is(";")
          ) {
            this.#take();
          }
        }
        this.#expect("=");
        found.push({ name, value: this.expression(0) });
      } else {
        found.push({ value: this.expression(0) });
      }
      finish();
    }
    return found;
  }
}

/** The statements of source text: each a binding, or the value the program gives back. */
export function readStatements(text: string, language: Language): Statement[] {
  return new Reader(text, language).statements();
}
