// The composer's fields: each shows one member of the open model and writes
// what a person sets back into the document.
//
// A field shows what the document states. Where it states nothing, the field
// is empty and its placeholder is the value the specification gives the
// member, so a document stays as short as its author made it.

import type { Expression, JsonValue, documents } from "@microsimulator/model";
import { Plus, Trash2 } from "lucide-react";
import {
  createContext,
  useContext,
  useEffect,
  useState,
  type ReactNode,
} from "react";

import {
  issuePath,
  modelOf,
  valueAt,
  type ModelResource,
  type OpenDocument,
  type Path,
} from "../document/document.ts";
import {
  FormulaError,
  parseFormula,
  printFormula,
  readsOf,
} from "../formula/formula.ts";
import {
  Button,
  Field,
  IconButton,
  NumberField,
  numberText,
  Segmented,
  Select,
  Switch,
  TextArea,
  TextField,
  type Option,
} from "@microsimulator/ui";

export interface Editor {
  open: OpenDocument;
  // Says that a field shows the issue at a path, so that the page does not
  // say it a second time. Returns what takes the claim back.
  claim(path: string): () => void;
  set(path: Path, value: JsonValue | undefined): void;
  update(change: (model: ModelResource) => void): void;
}

const EditorContext = createContext<Editor | null>(null);
export const EditorProvider = EditorContext.Provider;

export function useEditor(): Editor {
  const editor = useContext(EditorContext);
  if (editor === null) {
    throw new Error("a composer field is used inside the Model view");
  }
  return editor;
}

// What the document states at a path, what the member comes to, and what is
// wrong with it.
export function useMember(path: Path) {
  const { open, set, claim } = useEditor();
  const at = issuePath(open.document, path);
  const error = open.issues.find((issue) => issue.path === at)?.message;
  useEffect(
    () => (error === undefined ? undefined : claim(at)),
    [at, claim, error],
  );
  return {
    stated: valueAt(modelOf(open.document), path),
    effective: valueAt(open.effective, path),
    error,
    set: (value: JsonValue | undefined) => set(path, value),
  };
}

interface Labelled {
  path: Path;
  label: string;
  hint?: string;
}

export function NumberAt({
  path,
  label,
  hint,
  unit,
  integer = false,
  minimum,
  maximum,
  none = "None",
}: Labelled & {
  unit?: string | undefined;
  integer?: boolean;
  minimum?: number;
  maximum?: number;
  // What the field says when the member has no value and no default.
  none?: string;
}) {
  const member = useMember(path);
  return (
    <Field label={label} hint={hint} error={member.error}>
      <NumberField
        value={typeof member.stated === "number" ? member.stated : undefined}
        onCommit={member.set}
        integer={integer}
        {...(minimum === undefined ? {} : { minimum })}
        {...(maximum === undefined ? {} : { maximum })}
        suffix={unit}
        placeholder={
          typeof member.effective === "number"
            ? numberText(member.effective)
            : none
        }
      />
    </Field>
  );
}

export function TextAt({
  path,
  label,
  hint,
  mono = false,
  required = false,
  lines,
}: Labelled & {
  mono?: boolean;
  // A member that cannot be left out keeps an empty value, which is reported.
  required?: boolean;
  // Shown as a box of this many lines.
  lines?: number;
}) {
  const member = useMember(path);
  const value = typeof member.stated === "string" ? member.stated : "";
  const commit = (text: string) =>
    member.set(text === "" && !required ? undefined : text);
  const placeholder =
    typeof member.effective === "string" ? member.effective : "";
  return (
    <Field
      label={label}
      hint={hint}
      error={member.error}
      layout={lines === undefined ? "beside" : "above"}
    >
      {lines === undefined ? (
        <TextField
          value={value}
          onCommit={commit}
          mono={mono}
          placeholder={placeholder}
        />
      ) : (
        <TextArea value={value} onCommit={commit} rows={lines} mono={mono} />
      )}
    </Field>
  );
}

export function SwitchAt({ path, label }: { path: Path; label: string }) {
  const member = useMember(path);
  return (
    <Switch
      label={label}
      checked={(member.stated ?? member.effective) === true}
      onChange={member.set}
    />
  );
}

export function SelectAt<Value extends string>({
  path,
  label,
  hint,
  options,
  none,
}: Labelled & {
  options: ReadonlyArray<Option<Value>>;
  // What the choice of stating nothing is called, where that is a choice.
  none?: string;
}) {
  const member = useMember(path);
  const held = member.stated ?? member.effective;
  const value = (held ?? (none === undefined ? options[0]?.value : "")) as
    Value | "";
  return (
    <Field label={label} hint={hint} error={member.error}>
      <Select<Value | "">
        value={value}
        options={
          none === undefined
            ? options
            : [{ value: "", label: none }, ...options]
        }
        onChange={(next) => member.set(next === "" ? undefined : next)}
      />
    </Field>
  );
}

/**
 * A few numbers that go together, such as the three of a position. Setting
 * one states them all, each of the others as it stood.
 */
export function VectorAt({
  path,
  label,
  hint,
  parts = ["x", "y", "z"],
  integer = false,
  minimum,
}: Labelled & {
  parts?: readonly string[];
  integer?: boolean;
  minimum?: number;
}) {
  const member = useMember(path);
  const stated = Array.isArray(member.stated)
    ? (member.stated as number[])
    : undefined;
  const effective = Array.isArray(member.effective)
    ? (member.effective as number[])
    : undefined;
  return (
    <Field label={label} hint={hint} error={member.error}>
      <div className="flex gap-1.5">
        {parts.map((part, index) => (
          <NumberField
            key={part}
            aria-label={`${label}, ${part}`}
            value={stated?.[index]}
            integer={integer}
            {...(minimum === undefined ? {} : { minimum })}
            placeholder={
              effective?.[index] === undefined
                ? part
                : numberText(effective[index])
            }
            onCommit={(value) => {
              const next = parts.map(
                (_, other) => stated?.[other] ?? effective?.[other] ?? 0,
              );
              next[index] = value ?? effective?.[index] ?? 0;
              member.set(next);
            }}
          />
        ))}
      </div>
    </Field>
  );
}

// A list of numbers, written with commas between them.
export function NumbersAt({ path, label, hint }: Labelled) {
  const member = useMember(path);
  const [wrong, setWrong] = useState(false);
  const stated = Array.isArray(member.stated)
    ? (member.stated as number[])
    : [];
  return (
    <Field
      label={label}
      hint={hint}
      error={wrong ? "Numbers, with commas between them" : member.error}
    >
      <TextField
        value={stated.map(numberText).join(", ")}
        placeholder="None"
        onCommit={(text) => {
          const parts = text
            .split(",")
            .map((part) => part.trim())
            .filter(Boolean);
          const numbers = parts.map(Number);
          const bad = numbers.some((number) => !Number.isFinite(number));
          setWrong(bad);
          if (!bad) {
            member.set(numbers.length === 0 ? undefined : numbers);
          }
        }}
      />
    </Field>
  );
}

function readsText(expression: Expression): string | undefined {
  const reads = readsOf(expression);
  const parts = [
    ...reads.signals.map((name) => `signal ${name}`),
    ...reads.species.map((name) => `species ${name}`),
    ...reads.properties.map((name) => `property ${name}`),
  ];
  return parts.length === 0 ? undefined : `Reads ${parts.join(", ")}.`;
}

/**
 * A rule, written as a formula. What is typed becomes the rule when it is a
 * formula; until then the field says what is wrong with it and where.
 */
export function FormulaField({
  value,
  onCommit,
  label,
  hint,
  error,
  layout = "above",
  optional = true,
}: {
  value: Expression | undefined;
  onCommit: (value: Expression | undefined) => void;
  label: string;
  hint?: string | undefined;
  error?: string | undefined;
  layout?: "above" | "beside";
  // Whether an empty field removes the rule.
  optional?: boolean;
}) {
  const { open } = useEditor();
  const [problem, setProblem] = useState<string | null>(null);
  const text = value === undefined ? "" : printFormula(value, open.symbols);
  return (
    <Field
      label={label}
      layout={layout}
      hint={value === undefined ? hint : (readsText(value) ?? hint)}
      error={problem ?? error}
    >
      <TextArea
        mono
        enterCommits
        rows={Math.min(Math.max(Math.ceil(text.length / 52), 1), 6)}
        value={text}
        placeholder={optional ? "None" : ""}
        onCommit={(typed) => {
          if (typed.trim() === "" && optional) {
            setProblem(null);
            onCommit(undefined);
            return;
          }
          try {
            const parsed = parseFormula(typed, open.symbols);
            setProblem(null);
            onCommit(parsed);
          } catch (thrown) {
            if (!(thrown instanceof FormulaError)) {
              throw thrown;
            }
            setProblem(thrown.message);
          }
        }}
      />
    </Field>
  );
}

export function FormulaAt({
  path,
  label,
  hint,
  optional = true,
}: Labelled & { optional?: boolean }) {
  const member = useMember(path);
  return (
    <FormulaField
      label={label}
      hint={hint}
      error={member.error}
      optional={optional}
      value={member.stated as Expression | undefined}
      onCommit={member.set}
    />
  );
}

type Distribution = documents.Distribution;
type DistributionType = Distribution["type"] | "None";

const distributionTypes: ReadonlyArray<Option<DistributionType>> = [
  { value: "Constant", label: "A fixed value" },
  { value: "Uniform", label: "Evenly between two" },
  { value: "Normal", label: "Normal about a mean" },
];

/**
 * A random quantity: how it is drawn, the numbers of the draw, and the
 * bounds a draw is held within.
 */
export function DistributionField({
  value,
  onCommit,
  label,
  error,
  unit,
  optional = false,
}: {
  value: Distribution | undefined;
  onCommit: (value: Distribution | undefined) => void;
  label: string;
  error?: string | undefined;
  unit?: string | undefined;
  optional?: boolean;
}) {
  const type: DistributionType = value?.type ?? "None";
  const center =
    value === undefined
      ? 1
      : value.type === "Constant"
        ? value.value
        : value.type === "Uniform"
          ? (value.lower + value.upper) / 2
          : value.mean;
  const change = (next: DistributionType) => {
    if (next === "None") {
      onCommit(undefined);
    } else if (next === "Constant") {
      onCommit({ type: "Constant", value: center });
    } else if (next === "Uniform") {
      onCommit({ type: "Uniform", lower: center * 0.9, upper: center * 1.1 });
    } else {
      onCommit({ type: "Normal", mean: center, deviation: center * 0.1 });
    }
  };
  const part = (name: string, key: string, required = true) => (
    <div className="min-w-0 flex-1">
      <NumberField
        aria-label={`${label}, ${name}`}
        value={(value as unknown as Record<string, number | undefined>)?.[key]}
        placeholder={name}
        suffix={unit}
        onCommit={(number) => {
          if (value === undefined || (number === undefined && required)) {
            return;
          }
          const next = { ...value } as Record<string, unknown>;
          if (number === undefined) {
            delete next[key];
          } else {
            next[key] = number;
          }
          onCommit(next as unknown as Distribution);
        }}
      />
    </div>
  );
  return (
    <Field label={label} error={error}>
      <div className="flex flex-col gap-1.5">
        <Select<DistributionType>
          aria-label={`${label}, how it is drawn`}
          value={type}
          options={
            optional
              ? [{ value: "None", label: "None" }, ...distributionTypes]
              : distributionTypes
          }
          onChange={change}
        />
        {value === undefined ? null : (
          <>
            <div className="flex gap-1.5">
              {value.type === "Constant" ? part("Value", "value") : null}
              {value.type === "Uniform" ? (
                <>
                  {part("From", "lower")}
                  {part("To", "upper")}
                </>
              ) : null}
              {value.type === "Normal" ? (
                <>
                  {part("Mean", "mean")}
                  {part("Deviation", "deviation")}
                </>
              ) : null}
            </div>
            {value.type === "Constant" ? null : (
              <div className="flex gap-1.5">
                {part("No less than", "minimum", false)}
                {part("No more than", "maximum", false)}
              </div>
            )}
          </>
        )}
      </div>
    </Field>
  );
}

export function DistributionAt({
  path,
  label,
  unit,
  optional = false,
}: Labelled & { unit?: string | undefined; optional?: boolean }) {
  const member = useMember(path);
  return (
    <DistributionField
      label={label}
      unit={unit}
      optional={optional}
      error={member.error}
      value={member.stated as Distribution | undefined}
      onCommit={(value) =>
        member.set(value as unknown as JsonValue | undefined)
      }
    />
  );
}

/**
 * Names, each with a number: the levels a founder starts with, or the
 * concentrations outside a port.
 */
export function NamedNumbersAt({
  path,
  label,
  hint,
  noun,
  names,
}: Labelled & {
  // What a name is the name of, as in "species".
  noun: string;
  // The names the model already holds, to choose from.
  names: readonly string[];
}) {
  const list = useList<{ name: string; value: number }>(path);
  const taken = list.items.map((item) => item.name);
  const free = names.filter((name) => !taken.includes(name));
  return (
    <Field label={label} hint={hint}>
      <div className="flex flex-col gap-1.5">
        {list.items.map((item, index) => (
          <div key={index} className="flex items-center gap-1.5">
            <div className="min-w-0 flex-1">
              <Select
                aria-label={`${label}: the ${noun} of entry ${index + 1}`}
                value={item.name}
                options={[...new Set([item.name, ...names])].map((name) => ({
                  value: name,
                  label: name,
                  disabled: name !== item.name && taken.includes(name),
                }))}
                onChange={(name) => list.replace(index, { ...item, name })}
              />
            </div>
            <div className="w-24 shrink-0">
              <NumberField
                aria-label={`${label}: the value for ${item.name}`}
                value={item.value}
                onCommit={(value) =>
                  value !== undefined && list.replace(index, { ...item, value })
                }
              />
            </div>
            <IconButton
              label={`Remove ${item.name}`}
              size="sm"
              onClick={() => list.remove(index)}
            >
              <Trash2 />
            </IconButton>
          </div>
        ))}
        <div>
          <Button
            size="sm"
            variant="ghost"
            disabled={free.length === 0}
            onClick={() => list.add({ name: free[0] as string, value: 0 })}
          >
            <Plus />
            {names.length === 0
              ? `The model has no ${noun} yet`
              : `Add a ${noun}`}
          </Button>
        </div>
      </div>
    </Field>
  );
}

// A page of the composer: its title, what it is about, and its groups.
export function Page({
  title,
  about,
  actions,
  children,
}: {
  title: string;
  about?: string;
  actions?: ReactNode;
  children: ReactNode;
}) {
  return (
    <div className="mx-auto max-w-[46rem] px-10 pt-9 pb-24">
      <div className="flex items-start justify-between gap-4">
        <div className="min-w-0">
          <h1 className="truncate font-display text-[24px] leading-tight font-semibold tracking-[-0.02em]">
            {title}
          </h1>
          {about === undefined ? null : (
            <p className="mt-1 max-w-[62ch] text-muted">{about}</p>
          )}
        </div>
        {actions}
      </div>
      <div className="mt-7 flex flex-col gap-9">{children}</div>
    </div>
  );
}

// A set of fields that belong together, under a heading.
export function Group({
  title,
  about,
  action,
  children,
}: {
  title: string;
  about?: string;
  action?: ReactNode;
  children: ReactNode;
}) {
  return (
    <section>
      <div className="flex items-end justify-between gap-4 border-b border-line pb-2">
        <div>
          <h2 className="font-display text-[15px] font-semibold">{title}</h2>
          {about === undefined ? null : (
            <p className="mt-0.5 max-w-[62ch] text-[12.5px] text-muted">
              {about}
            </p>
          )}
        </div>
        {action}
      </div>
      <div className="mt-4 flex flex-col gap-3">{children}</div>
    </section>
  );
}

// One of a list's entries, with a way to remove it.
export function Entry({
  title,
  onRemove,
  children,
}: {
  title: string;
  onRemove: () => void;
  children: ReactNode;
}) {
  return (
    <div className="rounded-panel border border-line bg-surface">
      <div className="flex h-9 items-center justify-between border-b border-line pr-1 pl-3">
        <span className="truncate text-[12.5px] font-medium text-muted">
          {title}
        </span>
        <IconButton label={`Remove ${title}`} size="sm" onClick={onRemove}>
          <Trash2 />
        </IconButton>
      </div>
      <div className="flex flex-col gap-3 p-3">{children}</div>
    </div>
  );
}

export function AddButton({
  children,
  onClick,
}: {
  children: ReactNode;
  onClick: () => void;
}) {
  return (
    <Button size="sm" onClick={onClick}>
      <Plus /> {children}
    </Button>
  );
}

/**
 * The list a path holds, and how to add to it and take from it. A list left
 * empty is removed from the document.
 */
export function useList<Item>(path: Path) {
  const { open, update } = useEditor();
  const items = (valueAt(modelOf(open.document), path) ?? []) as Item[];
  const write = (next: Item[]) =>
    update((model) => {
      let holder = model as Record<string | number, unknown>;
      for (const step of path.slice(0, -1)) {
        holder[step] ??= {};
        holder = holder[step] as Record<string | number, unknown>;
      }
      const last = path.at(-1) as string | number;
      if (next.length === 0) {
        delete holder[last];
      } else {
        holder[last] = next;
      }
    });
  return {
    items,
    add: (item: Item) => write([...items, item]),
    remove: (index: number) => write(items.filter((_, at) => at !== index)),
    replace: (index: number, item: Item) =>
      write(items.map((held, at) => (at === index ? item : held))),
    move: (index: number, by: -1 | 1) => {
      const to = index + by;
      if (to < 0 || to >= items.length) {
        return;
      }
      const next = [...items];
      [next[index], next[to]] = [next[to] as Item, next[index] as Item];
      write(next);
    },
  };
}

// A name not yet among those taken: the stem, then the stem with a number.
export function freshName(stem: string, taken: readonly string[]): string {
  if (!taken.includes(stem)) {
    return stem;
  }
  for (let number = 2; ; number += 1) {
    const name = `${stem} ${number}`;
    if (!taken.includes(name)) {
      return name;
    }
  }
}

export { Segmented };
