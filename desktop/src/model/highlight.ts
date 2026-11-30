// Colors a program's text as the website colors code: with the grammars of
// each language, and the design kit's theme.

import type { SourceLanguage } from "@microsimulator/model";
import { codeTheme, refineCodeTokens } from "@microsimulator/ui";
import { createHighlighterCore, type HighlighterCore } from "shiki/core";
import { createJavaScriptRegexEngine } from "shiki/engine/javascript";

// A run of text in one ink. A token with no color is in the text's own.
export interface Token {
  content: string;
  color?: string;
  italic?: boolean;
}

let loading: Promise<HighlighterCore> | undefined;
let loaded: HighlighterCore | undefined;

// Loads the grammars, once. They are read from the app's own files.
export function loadHighlighter(): Promise<HighlighterCore> {
  loading ??= createHighlighterCore({
    themes: [codeTheme],
    langs: [
      import("shiki/langs/python.mjs"),
      import("shiki/langs/cpp.mjs"),
      import("shiki/langs/rust.mjs"),
      import("shiki/langs/typescript.mjs"),
    ],
    engine: createJavaScriptRegexEngine(),
  }).then((highlighter) => {
    loaded = highlighter;
    return highlighter;
  });
  return loading;
}

/**
 * The tokens of a program's text, line by line. Joined, with a new line
 * between the lines, they are the text. Before the grammars are loaded, each
 * line is one token in the text's own ink.
 */
export function highlight(text: string, language: SourceLanguage): Token[][] {
  if (loaded === undefined) {
    return text.split("\n").map((line) => [{ content: line }]);
  }
  const lines = loaded.codeToTokensBase(text, {
    lang: language,
    theme: codeTheme.name,
  });
  return refineCodeTokens(
    lines.map((line) =>
      line.map((token): Token => ({
        content: token.content,
        ...(token.color === undefined ? {} : { color: token.color }),
        // The second bit of a token's style says that it is italic.
        ...((token.fontStyle ?? 0) & 1 ? { italic: true } : {}),
      })),
    ),
  );
}
