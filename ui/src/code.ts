// How code is colored, wherever it is shown: the theme a highlighter colors
// tokens with, and what the theme cannot say for itself. The colors are the
// kit's tokens, so code follows the theme of the page it is on.

// The parts of a program that are told apart, each an ink of `theme.css`.
export const codeInks = {
  ink: "var(--ms-ink)",
  keyword: "var(--ms-code-keyword)",
  string: "var(--ms-code-string)",
  number: "var(--ms-code-number)",
  comment: "var(--ms-code-comment)",
  function: "var(--ms-code-function)",
  type: "var(--ms-code-type)",
  property: "var(--ms-code-property)",
  namespace: "var(--ms-code-namespace)",
  punctuation: "var(--ms-code-punctuation)",
} as const;

const rule = (foreground: string, scope: string[], fontStyle?: string) => ({
  scope,
  settings: { foreground, ...(fontStyle === undefined ? {} : { fontStyle }) },
});

/**
 * The theme, as a highlighter that reads TextMate grammars takes one. A rule
 * lower in the list wins over one above it for the same token.
 */
export const codeTheme = {
  name: "microsimulator",
  type: "dark" as const,
  colors: {
    "editor.foreground": codeInks.ink,
    "editor.background": "transparent",
  },
  tokenColors: [
    rule(codeInks.punctuation, [
      "punctuation",
      "keyword.operator",
      "meta.brace",
      "storage.type.function.arrow",
    ]),
    rule(codeInks.property, [
      "variable.parameter",
      "meta.object-literal.key",
      "variable.other.property",
      "variable.other.member",
      // What is reached through a dot, in Python.
      "meta.attribute",
      "support.type.property-name",
      "entity.name.tag",
      "entity.other.attribute-name",
    ]),
    rule(codeInks.function, [
      "entity.name.function",
      "support.function",
      "meta.function-call.generic",
      "variable.function",
    ]),
    rule(codeInks.type, [
      "entity.name.type",
      "entity.name.class",
      "entity.other.inherited-class",
      "support.type",
      "support.class",
    ]),
    rule(codeInks.namespace, [
      "entity.name.namespace",
      "entity.name.scope-resolution",
      "entity.name.module",
    ]),
    rule(codeInks.keyword, [
      "keyword",
      "storage",
      "variable.language",
      "meta.preprocessor",
      "keyword.control.directive",
    ]),
    // An operator is punctuation, though a grammar names it a keyword.
    rule(codeInks.punctuation, [
      "keyword.operator",
      "keyword.operator.assignment",
      "punctuation.separator",
      "punctuation.accessor",
    ]),
    rule(codeInks.keyword, [
      "keyword.operator.new",
      "keyword.operator.expression",
      "keyword.operator.logical.python",
    ]),
    rule(codeInks.number, [
      "constant.numeric",
      // The point of a number, which a grammar may name punctuation.
      "punctuation.separator.dot.decimal",
      "constant.numeric punctuation",
      "constant.numeric keyword",
      "constant.language",
      "constant.other.caps",
      "constant.character",
      "keyword.other.unit",
      "support.constant",
    ]),
    rule(codeInks.string, ["string", "punctuation.definition.string"]),
    rule(codeInks.property, [
      "constant.character.escape",
      "meta.embedded",
      "punctuation.section.embedded",
    ]),
    rule(
      codeInks.comment,
      ["comment", "punctuation.definition.comment"],
      "italic",
    ),
  ],
};

// A token as a highlighter gives it: its text and its color.
export interface CodeToken {
  content: string;
  color?: string;
}

const names = /[A-Za-z_$][\w$]*/g;
// The inks of a name, which may yet be the name of a type or a namespace.
const nameInks: ReadonlySet<string | undefined> = new Set([
  codeInks.ink,
  codeInks.function,
  codeInks.namespace,
  codeInks.property,
  undefined,
]);

/**
 * Colors what a grammar leaves alone because it cannot know it: a name that
 * begins with a capital is a type, in every language of the model API, and
 * `ms` is the library's namespace. `Strain` in `ms.Strain("E. coli")` is a
 * call to a grammar, and a type to a reader.
 */
export function refineCodeTokens<Token extends CodeToken>(
  lines: Token[][],
): Token[][] {
  return lines.map((line) =>
    line.flatMap((token) => {
      if (!nameInks.has(token.color)) {
        return [token];
      }
      const parts: Token[] = [];
      let at = 0;
      const push = (to: number, color: string | undefined) => {
        if (to > at) {
          parts.push({
            ...token,
            content: token.content.slice(at, to),
            ...(color === undefined ? {} : { color }),
            ...("offset" in token
              ? { offset: (token.offset as number) + at }
              : {}),
          });
          at = to;
        }
      };
      for (const match of token.content.matchAll(names)) {
        const name = match[0];
        const color =
          name === "ms"
            ? codeInks.namespace
            : /^[A-Z][A-Z0-9_]+$/.test(name)
              ? codeInks.number
              : /^[A-Z]/.test(name)
                ? codeInks.type
                : undefined;
        if (color !== undefined) {
          push(match.index, token.color);
          push(match.index + name.length, color);
        }
      }
      push(token.content.length, token.color);
      return parts;
    }),
  );
}

// The same, as a step a highlighter runs on the tokens of every block.
export const codeTransformer = {
  name: "microsimulator",
  tokens: refineCodeTokens,
};
