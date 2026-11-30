// The model as code: the program that states it, in each language of the
// model API. The text is the model's, so editing it edits the model.

import {
  sourceIsWhole,
  sourceOf,
  type SourceLanguage,
} from "@microsimulator/model";
import { Banner, Button, cx, Kbd, Tabs, toast } from "@microsimulator/ui";
import { Check, Copy, RotateCcw, TriangleAlert } from "lucide-react";
import { useEffect, useMemo, useRef, useState } from "react";

import type { Controller } from "../app/controller.ts";
import { modelOf, type OpenDocument } from "../document/document.ts";
import { codeLanguages, placeOf, readCode, type CodeProblem } from "./code.ts";
import { highlight, loadHighlighter } from "./highlight.ts";

// The measure the text and its colors share, so that one lies on the other.
const type =
  "m-0 px-5 py-4 font-mono text-[12.5px] leading-[1.7] whitespace-pre [tab-size:4]";

const remembered = "microsimulator.code.language";

function lastLanguage(): SourceLanguage {
  try {
    const held = window.localStorage.getItem(remembered);
    const known = codeLanguages.find((language) => language.value === held);
    return known?.value ?? "python";
  } catch {
    return "python";
  }
}

const indents: Record<SourceLanguage, string> = {
  python: "    ",
  cpp: "  ",
  rust: "    ",
  typescript: "  ",
};

export function CodePanel({ app }: { app: Controller }) {
  const open = app.open as OpenDocument;
  const [language, setLanguage] = useState<SourceLanguage>(lastLanguage);
  // What has been typed and not yet made the model's. Null while the text
  // is the model's own.
  const [draft, setDraft] = useState<string | null>(null);
  const area = useRef<HTMLTextAreaElement>(null);
  // Whether the grammars that color the text are loaded.
  const [ready, setReady] = useState(false);
  useEffect(() => {
    let shown = true;
    void loadHighlighter().then(() => shown && setReady(true));
    return () => {
      shown = false;
    };
  }, []);

  const written = useMemo(
    () => sourceOf(open.document, language),
    [open.document, language],
  );
  const whole = useMemo(() => sourceIsWhole(open.document), [open.document]);
  const reading = useMemo(
    () => (draft === null ? null : readCode(draft, language, open.document)),
    [draft, language, open.document],
  );
  const problem: CodeProblem | null =
    reading !== null && "problem" in reading ? reading.problem : null;
  const text = draft ?? written;

  // Makes what was typed the model's, when it reads as a model.
  const apply = (): boolean => {
    if (reading === null) {
      return true;
    }
    if ("problem" in reading) {
      return false;
    }
    if (reading.changed) {
      const stated = modelOf(reading.document);
      app.update((model) => {
        if (stated.metadata === undefined) {
          delete model.metadata;
        } else {
          model.metadata = stated.metadata;
        }
        if (stated.spec === undefined) {
          delete model.spec;
        } else {
          model.spec = stated.spec;
        }
      });
    }
    setDraft(null);
    return true;
  };

  const choose = (next: SourceLanguage) => {
    // Text that is not a model stays where it is until it is put right.
    if (!apply()) {
      toast({
        tone: "danger",
        title: "This code is not a model yet",
        description: "Put it right, or revert it, to see another language.",
      });
      return;
    }
    setLanguage(next);
    try {
      window.localStorage.setItem(remembered, next);
    } catch {
      // The choice is then only for this window.
    }
  };

  // A model that changes elsewhere, by a form or by undo, is what the text
  // shows unless something typed here is waiting.
  useEffect(() => {
    if (draft === written) {
      setDraft(null);
    }
  }, [draft, written]);

  const place =
    problem?.from === undefined ? null : placeOf(text, problem.from);

  // The text in color, with what is wrong in it underlined.
  const colored = useMemo(() => {
    const from = problem?.from ?? -1;
    const to = problem?.to ?? -1;
    let at = 0;
    return highlight(text, language).map((line, row) => {
      const spans = line.flatMap((token, index) => {
        const start = at;
        at += token.content.length;
        const cut = [start, at, from, to]
          .filter((offset) => offset >= start && offset <= at)
          .sort((first, second) => first - second);
        return cut.slice(0, -1).map((begin, part) => {
          const end = cut[part + 1] as number;
          const wrong = begin >= from && end <= to;
          return begin === end ? null : (
            <span
              key={`${index}.${part}`}
              style={
                token.color === undefined ? undefined : { color: token.color }
              }
              className={cx(
                token.italic && "italic",
                wrong &&
                  "underline decoration-danger decoration-wavy underline-offset-4",
              )}
            >
              {text.slice(begin, end)}
            </span>
          );
        });
      });
      // The new line that ends the line.
      at += 1;
      return (
        <span key={row}>
          {spans}
          {"\n"}
        </span>
      );
    });
    // The grammars arrive after the text is first shown.
  }, [text, language, problem?.from, problem?.to, ready]);

  const showProblem = () => {
    if (problem?.from !== undefined && area.current !== null) {
      area.current.focus();
      area.current.setSelectionRange(problem.from, problem.to ?? problem.from);
    }
  };

  return (
    <div className="flex h-full min-h-0 flex-col bg-surface text-ink">
      <div className="flex shrink-0 items-end">
        <div className="min-w-0 flex-1">
          <Tabs
            aria-label="Language"
            value={language}
            tabs={codeLanguages}
            onChange={choose}
          />
        </div>
        <div className="flex h-10 shrink-0 items-center gap-1 border-b border-line pr-3">
          {draft === null ? null : (
            <Button size="sm" variant="ghost" onClick={() => setDraft(null)}>
              <RotateCcw /> Revert
            </Button>
          )}
          <Button
            size="sm"
            variant="ghost"
            onClick={() => {
              void navigator.clipboard
                .writeText(text)
                .then(() => toast({ title: "Copied the code" }));
            }}
          >
            <Copy /> Copy
          </Button>
        </div>
      </div>
      {whole ? null : (
        <div className="shrink-0 px-4 pt-3">
          <Banner tone="info" title="The code leaves part of this model out">
            The model states something no builder verb does. It stays in the
            model as it is, and is not shown here.
          </Banner>
        </div>
      )}
      {/* The text is typed into a field that shows no ink of its own, over
          the same text in color. The two scroll as one. */}
      <div className="min-h-0 flex-1 overflow-auto" data-selectable>
        <div className="relative min-h-full min-w-max">
          <pre aria-hidden className={cx(type, "pointer-events-none")}>
            {colored}
          </pre>
          <textarea
            ref={area}
            aria-label={`The model in ${codeLanguages.find((held) => held.value === language)?.label ?? language}`}
            aria-invalid={problem !== null || undefined}
            className={cx(
              type,
              "absolute inset-0 h-full w-full resize-none overflow-hidden bg-transparent text-transparent caret-ink outline-none",
            )}
            spellCheck={false}
            autoCapitalize="off"
            autoCorrect="off"
            wrap="off"
            value={text}
            onChange={(event) => setDraft(event.target.value)}
            onBlur={() => {
              apply();
            }}
            onKeyDown={(event) => {
              if (event.key === "Escape") {
                setDraft(null);
              } else if (
                event.key === "Enter" &&
                (event.metaKey || event.ctrlKey)
              ) {
                event.preventDefault();
                apply();
              } else if (event.key === "Tab" && !event.shiftKey) {
                // Tab indents, as it does where code is written.
                event.preventDefault();
                const field = event.currentTarget;
                const { selectionStart, selectionEnd, value } = field;
                const indent = indents[language];
                setDraft(
                  value.slice(0, selectionStart) +
                    indent +
                    value.slice(selectionEnd),
                );
                requestAnimationFrame(() => {
                  field.selectionStart = selectionStart + indent.length;
                  field.selectionEnd = selectionStart + indent.length;
                });
              }
            }}
          />
        </div>
      </div>
      <div
        role="status"
        className={cx(
          "flex min-h-9 shrink-0 items-center gap-2 border-t border-line px-4 py-1.5 text-[12px]",
          problem === null ? "text-muted" : "text-danger",
        )}
      >
        {problem !== null ? (
          <button
            type="button"
            onClick={showProblem}
            className="flex min-w-0 items-center gap-2 text-left outline-none focus-visible:underline [&>svg]:size-3.5 [&>svg]:shrink-0"
          >
            <TriangleAlert />
            <span className="min-w-0" data-selectable>
              {place === null
                ? ""
                : `Line ${place.line}, column ${place.column}: `}
              {problem.message}
            </span>
          </button>
        ) : draft === null ? (
          <span className="flex items-center gap-2 [&>svg]:size-3.5">
            <Check /> This is the model. Edit it here to change the model.
          </span>
        ) : (
          <span className="flex items-center gap-1.5">
            Reads as a model. <Kbd>⌘</Kbd>
            <Kbd>↵</Kbd> makes it the model, and <Kbd>Esc</Kbd> reverts.
          </span>
        )}
      </div>
    </div>
  );
}
