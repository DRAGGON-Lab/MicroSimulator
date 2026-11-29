// Fields: a label, a control, and what is said about them.

import { ChevronDown, ChevronUp } from "lucide-react";
import {
  createContext,
  useContext,
  useEffect,
  useId,
  useState,
  type ReactNode,
} from "react";

import { cx } from "./cx.ts";

interface FieldState {
  id: string;
  describedBy: string | undefined;
  invalid: boolean;
}

const FieldContext = createContext<FieldState | null>(null);

// What a control inside a Field takes from it: its id, what describes it,
// and whether it is in error.
export function useField(): Partial<FieldState> {
  return useContext(FieldContext) ?? {};
}

/**
 * A control with its label. `layout` puts the label beside the control, for a
 * panel of short values, or above it, for a wide one.
 */
export function Field({
  label,
  hint,
  error,
  layout = "beside",
  children,
}: {
  label: string;
  hint?: string | undefined;
  // What is wrong with the value. Shown in place of the hint.
  error?: string | undefined;
  layout?: "beside" | "above";
  children: ReactNode;
}) {
  const id = useId();
  const note = error ?? hint;
  const noteId = note === undefined ? undefined : `${id}-note`;
  return (
    <FieldContext.Provider
      value={{ id, describedBy: noteId, invalid: error !== undefined }}
    >
      <div
        className={cx(
          "grid gap-x-3 gap-y-1",
          layout === "beside"
            ? "grid-cols-[minmax(0,2fr)_minmax(0,3fr)] items-start"
            : "grid-cols-1",
        )}
      >
        <label
          htmlFor={id}
          className={cx(
            "truncate text-muted",
            // Beside a control, a label sits on the line of its first row.
            layout === "beside" ? "leading-7" : "text-[12.5px] font-medium",
          )}
        >
          {label}
        </label>
        {children}
        {note === undefined ? null : (
          <p
            id={noteId}
            className={cx(
              "text-[12px] leading-snug",
              layout === "beside" && "col-start-2",
              error === undefined ? "text-quiet" : "text-danger",
            )}
          >
            {note}
          </p>
        )}
      </div>
    </FieldContext.Provider>
  );
}

export const inputBox =
  "flex h-7 w-full min-w-0 items-center rounded-control border border-line-strong bg-sunken text-ink " +
  "transition-[border-color,box-shadow] duration-150 " +
  "hover:border-quiet " +
  "focus-within:border-accent focus-within:shadow-[0_0_0_3px_var(--ms-accent-soft)] " +
  "has-[:disabled]:opacity-50 has-[:disabled]:hover:border-line-strong " +
  "data-[invalid]:border-danger data-[invalid]:focus-within:shadow-[0_0_0_3px_var(--ms-danger-soft)]";

const inputText =
  "h-full w-full min-w-0 bg-transparent px-2 outline-none placeholder:text-quiet";

interface InputProps {
  id?: string;
  placeholder?: string;
  disabled?: boolean;
  invalid?: boolean;
  // What a number is in, or what a path ends with, after the value.
  suffix?: ReactNode;
  // Formulas and paths are set in the monospace face.
  mono?: boolean;
  "aria-label"?: string;
}

/**
 * A line of text. It reports a value when a person leaves it or presses
 * Enter, and Escape takes back what they typed.
 */
export function TextField({
  value,
  onCommit,
  suffix,
  mono = false,
  invalid,
  inputMode,
  ...rest
}: InputProps & {
  value: string;
  onCommit: (value: string) => void;
  inputMode?: "text" | "decimal" | "numeric";
}) {
  const field = useField();
  const [draft, setDraft] = useState(value);
  useEffect(() => setDraft(value), [value]);
  const wrong = invalid ?? field.invalid ?? false;
  return (
    <div className={inputBox} data-invalid={wrong || undefined}>
      <input
        id={rest.id ?? field.id}
        className={cx(inputText, mono && "font-mono text-[12.5px]")}
        value={draft}
        placeholder={rest.placeholder}
        disabled={rest.disabled}
        inputMode={inputMode}
        aria-label={rest["aria-label"]}
        aria-invalid={wrong || undefined}
        aria-describedby={field.describedBy}
        spellCheck={false}
        autoComplete="off"
        onChange={(event) => setDraft(event.target.value)}
        onBlur={() => draft !== value && onCommit(draft)}
        onKeyDown={(event) => {
          if (event.key === "Enter") {
            event.currentTarget.blur();
          } else if (event.key === "Escape") {
            setDraft(value);
          }
        }}
      />
      {suffix === undefined ? null : (
        <span className="shrink-0 pr-2 text-[12px] text-quiet">{suffix}</span>
      )}
    </div>
  );
}

// A number as a person would write it: the shortest decimal that names the
// same binary32 value a document holds.
export function numberText(value: number): string {
  for (let digits = 1; digits < 9; digits += 1) {
    const short = Number(value.toPrecision(digits));
    if (Math.fround(short) === Math.fround(value)) {
      return String(short);
    }
  }
  return String(value);
}

/**
 * A number, or nothing where a number may be left out. What is typed becomes
 * the value when it is a number within the bounds; until then the field
 * shows that it is not.
 */
export function NumberField({
  value,
  onCommit,
  minimum,
  maximum,
  integer = false,
  step,
  suffix,
  invalid,
  ...rest
}: InputProps & {
  value: number | undefined;
  onCommit: (value: number | undefined) => void;
  minimum?: number;
  maximum?: number;
  // Takes whole numbers only.
  integer?: boolean;
  // What the arrow keys and the steppers add. Left out, there are no steppers.
  step?: number;
}) {
  const field = useField();
  const text = value === undefined ? "" : numberText(value);
  const [draft, setDraft] = useState(text);
  useEffect(() => setDraft(text), [text]);

  const read = (typed: string): number | undefined | null => {
    if (typed.trim() === "") {
      return undefined;
    }
    const number = Number(typed);
    const within =
      Number.isFinite(number) &&
      (!integer || Number.isInteger(number)) &&
      (minimum === undefined || number >= minimum) &&
      (maximum === undefined || number <= maximum);
    return within ? number : null;
  };
  const typed = read(draft);
  const wrong = typed === null || (invalid ?? field.invalid ?? false);
  const commit = (next: number | undefined | null) => {
    if (next !== null && next !== value) {
      onCommit(next);
    }
  };
  const nudge = (direction: 1 | -1) => {
    if (step === undefined || rest.disabled === true) {
      return;
    }
    const from = typeof typed === "number" ? typed : (value ?? minimum ?? 0);
    const next = Number((from + direction * step).toPrecision(12));
    const held = Math.min(maximum ?? next, Math.max(minimum ?? next, next));
    setDraft(numberText(held));
    commit(held);
  };

  return (
    <div
      className={cx(inputBox, "group/number")}
      data-invalid={wrong || undefined}
    >
      <input
        id={rest.id ?? field.id}
        className={inputText}
        value={draft}
        placeholder={rest.placeholder}
        disabled={rest.disabled}
        inputMode={integer ? "numeric" : "decimal"}
        aria-label={rest["aria-label"]}
        aria-invalid={wrong || undefined}
        aria-describedby={field.describedBy}
        spellCheck={false}
        autoComplete="off"
        onChange={(event) => setDraft(event.target.value)}
        onBlur={() => commit(typed)}
        onKeyDown={(event) => {
          if (event.key === "Enter") {
            event.currentTarget.blur();
          } else if (event.key === "Escape") {
            setDraft(text);
          } else if (event.key === "ArrowUp" && step !== undefined) {
            event.preventDefault();
            nudge(1);
          } else if (event.key === "ArrowDown" && step !== undefined) {
            event.preventDefault();
            nudge(-1);
          }
        }}
      />
      {suffix === undefined ? null : (
        <span className="shrink-0 pr-2 text-[12px] text-quiet">{suffix}</span>
      )}
      {step === undefined ? null : (
        <span className="flex h-full shrink-0 flex-col border-l border-line-strong opacity-0 transition-opacity group-focus-within/number:opacity-100 group-hover/number:opacity-100">
          {([1, -1] as const).map((direction) => (
            <button
              key={direction}
              type="button"
              tabIndex={-1}
              aria-label={direction === 1 ? "Increase" : "Decrease"}
              disabled={rest.disabled}
              onClick={() => nudge(direction)}
              className="flex flex-1 items-center px-1 text-quiet hover:bg-hover hover:text-ink"
            >
              {direction === 1 ? (
                <ChevronUp className="size-3" />
              ) : (
                <ChevronDown className="size-3" />
              )}
            </button>
          ))}
        </span>
      )}
    </div>
  );
}

// Several lines of text, reported as a TextField reports its one.
export function TextArea({
  value,
  onCommit,
  rows = 3,
  mono = false,
  invalid,
  enterCommits = false,
  ...rest
}: InputProps & {
  value: string;
  onCommit: (value: string) => void;
  rows?: number;
  // Enter reports the value, as in a field of one line, and does not begin a
  // new line.
  enterCommits?: boolean;
}) {
  const field = useField();
  const [draft, setDraft] = useState(value);
  useEffect(() => setDraft(value), [value]);
  const wrong = invalid ?? field.invalid ?? false;
  return (
    <div
      className={cx(inputBox, "h-auto items-stretch")}
      data-invalid={wrong || undefined}
    >
      <textarea
        id={rest.id ?? field.id}
        rows={rows}
        className={cx(
          "w-full resize-none bg-transparent px-2 py-1.5 outline-none placeholder:text-quiet",
          mono && "font-mono text-[12.5px] leading-relaxed",
        )}
        value={draft}
        placeholder={rest.placeholder}
        disabled={rest.disabled}
        aria-label={rest["aria-label"]}
        aria-invalid={wrong || undefined}
        aria-describedby={field.describedBy}
        spellCheck={false}
        onChange={(event) => setDraft(event.target.value)}
        onBlur={() => draft !== value && onCommit(draft)}
        onKeyDown={(event) => {
          if (event.key === "Escape") {
            setDraft(value);
          } else if (event.key === "Enter" && enterCommits) {
            event.preventDefault();
            event.currentTarget.blur();
          }
        }}
      />
    </div>
  );
}
