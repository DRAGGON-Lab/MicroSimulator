// Turns a file of code into the LaTeX a deck shows it with, colored as the
// website and the app color code: by Shiki, with the app's theme and its
// refinements from ui/src/code.ts.
//
//   node scripts/highlight.ts <code file> <tex file>
//
// The language comes from the file's extension. Each line of code becomes a
// \mscodeline, and each token a group that sets its color by name; the theme
// defines those names for its light and its dark variant.

import { readFileSync, writeFileSync } from "node:fs";
import { extname } from "node:path";
import {
  codeToTokens,
  type BundledLanguage,
  type ThemedToken,
  type ThemeRegistration,
} from "shiki";

import { codeTheme, refineCodeTokens } from "../../ui/src/code.ts";

const languages: Record<string, BundledLanguage> = {
  ".c": "c",
  ".cpp": "cpp",
  ".h": "cpp",
  ".hpp": "cpp",
  ".lean": "lean",
  ".py": "python",
  ".rs": "rust",
  ".sh": "sh",
  ".toml": "toml",
  ".ts": "typescript",
  ".yaml": "yaml",
};

// Each ink of the app's theme, by the name the Beamer theme gives its color.
const colors: Record<string, string> = {
  "--ms-ink": "msInk",
  "--ms-code-keyword": "msCodeKeyword",
  "--ms-code-string": "msCodeString",
  "--ms-code-number": "msCodeNumber",
  "--ms-code-comment": "msCodeComment",
  "--ms-code-function": "msCodeFunction",
  "--ms-code-type": "msCodeType",
  "--ms-code-property": "msCodeProperty",
  "--ms-code-namespace": "msCodeNamespace",
  "--ms-code-punctuation": "msCodePunctuation",
};

const ink = (name: string) => `var(${name})`;

// Shiki's grammar for Lean colors its keywords, comments and declared names,
// and leaves the rest of a statement in plain ink. Within those plain runs a
// name after a dot is a field and a name in a binder, between an opening
// parenthesis and its colon, is a parameter, both colored as properties, as
// the app colors them in Python. A number takes the number's ink, the
// quantifiers and the operators of the model's equations the keyword's, and
// the rest of the punctuation recedes.
const leanName = /[A-Za-z_Ͱ-Ͽἀ-῿][\wͰ-Ͽἀ-῿'!?₀-₉]*/u;
const leanPiece = new RegExp(
  `(\\s+)|(${leanName.source})|(\\d+(?:\\.\\d+)?)|(.)`,
  "gu",
);
const leanOperators = new Set("∀∃∈∉→←↔≤≥≠∧∨¬∘•·∇Δ∑∫∂");

function refineLean(lines: ThemedToken[][]): ThemedToken[][] {
  return lines.map((line) => {
    const out: ThemedToken[] = [];
    let afterDot = false;
    let inBinder = false;
    for (const token of line) {
      if (token.color !== ink("--ms-ink")) {
        out.push(token);
        afterDot = false;
        continue;
      }
      for (const [piece, space, name, number] of token.content.matchAll(
        leanPiece,
      )) {
        const part = (color: string | undefined) =>
          out.push({ ...token, content: piece, color });
        if (space !== undefined) {
          part(token.color);
        } else if (name !== undefined) {
          part(afterDot || inBinder ? ink("--ms-code-property") : token.color);
          afterDot = false;
        } else if (number !== undefined) {
          part(ink("--ms-code-number"));
          afterDot = false;
        } else {
          afterDot = piece === ".";
          if (piece === "(") inBinder = true;
          if (piece === ":" || piece === ")") inBinder = false;
          part(
            leanOperators.has(piece)
              ? ink("--ms-code-keyword")
              : ink("--ms-code-punctuation"),
          );
        }
      }
    }
    return out;
  });
}

const special: Record<string, string> = {
  "\\": "\\textbackslash{}",
  "{": "\\{",
  "}": "\\}",
  $: "\\$",
  "&": "\\&",
  "#": "\\#",
  "^": "\\textasciicircum{}",
  _: "\\_",
  "%": "\\%",
  "~": "\\textasciitilde{}",
  // A space is one character wide, so indentation lines up.
  " ": "\\mssp{}",
};

const escape = (text: string) =>
  text.replace(/[\\{}$&#^_%~ ]/g, (c) => special[c]);

function color(token: ThemedToken): string {
  const name = /var\((--[\w-]+)\)/.exec(token.color ?? "")?.[1];
  return (name && colors[name]) ?? "msInk";
}

function line(tokens: ThemedToken[]): string {
  const body = tokens
    .map((token) => {
      const style = token.fontStyle ?? 0;
      const shape =
        (style & 1 ? "\\itshape" : "") + (style & 2 ? "\\bfseries" : "");
      return `{\\color{${color(token)}}${shape}${shape ? " " : ""}${escape(token.content)}}`;
    })
    .join("");
  return `\\mscodeline{${body}}`;
}

const [from, to] = process.argv.slice(2);
if (from === undefined || to === undefined) {
  throw new Error("usage: node scripts/highlight.ts <code file> <tex file>");
}
const lang = languages[extname(from)];
if (lang === undefined) {
  throw new Error(`${from}: no language is known for this extension`);
}
const code = readFileSync(from, "utf8").replace(/\s+$/, "");
const { tokens } = await codeToTokens(code, {
  lang,
  theme: codeTheme as ThemeRegistration,
});
const refined = refineCodeTokens(tokens);
const lines = lang === "lean" ? refineLean(refined) : refined;
writeFileSync(to, lines.map(line).join("\n") + "\n");
