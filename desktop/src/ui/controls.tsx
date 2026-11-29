// The form controls of the app: one look for every field, in the Model view
// and the Run view alike.

import { useEffect, useId, useState, type ReactNode } from "react";

export function Section({
  title,
  action,
  children,
}: {
  title: string;
  action?: ReactNode;
  children: ReactNode;
}) {
  return (
    <section className="border-b border-line px-4 py-3.5">
      <div className="mb-2.5 flex items-center justify-between">
        <h2 className="text-[13px] font-semibold">{title}</h2>
        {action}
      </div>
      <div className="flex flex-col gap-2.5">{children}</div>
    </section>
  );
}

export function Field({
  label,
  hint,
  children,
}: {
  label: string;
  hint?: string | undefined;
  children: (id: string) => ReactNode;
}) {
  const id = useId();
  return (
    <div className="grid grid-cols-[7.5rem_1fr] items-center gap-x-3 gap-y-1">
      <label htmlFor={id} className="text-mute">
        {label}
      </label>
      {children(id)}
      {hint === undefined ? null : (
        <p className="col-start-2 text-[12px] text-mute">{hint}</p>
      )}
    </div>
  );
}

const box =
  "h-7 w-full min-w-0 rounded border border-line bg-white px-2 text-ink " +
  "placeholder:text-mute/70 disabled:bg-glass disabled:text-mute";

/**
 * A field of text that reports a value when the person leaves it or presses
 * Enter, so that a half-typed number is never taken for a value.
 */
export function TextInput({
  id,
  value,
  onCommit,
  placeholder,
  disabled = false,
  invalid = false,
  inputMode,
}: {
  id?: string;
  value: string;
  onCommit: (value: string) => void;
  placeholder?: string;
  disabled?: boolean;
  invalid?: boolean;
  inputMode?: "decimal" | "numeric" | "text";
}) {
  const [draft, setDraft] = useState(value);
  useEffect(() => setDraft(value), [value]);
  return (
    <input
      id={id}
      className={`${box} ${invalid ? "border-safranin" : ""}`}
      value={draft}
      placeholder={placeholder}
      disabled={disabled}
      inputMode={inputMode}
      aria-invalid={invalid}
      spellCheck={false}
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
  );
}

export function Select<Value extends string>({
  id,
  value,
  options,
  onChange,
  disabled = false,
}: {
  id?: string;
  value: Value;
  options: ReadonlyArray<{ value: Value; label: string; disabled?: boolean }>;
  onChange: (value: Value) => void;
  disabled?: boolean;
}) {
  return (
    <select
      id={id}
      className={`${box} pr-6`}
      value={value}
      disabled={disabled}
      onChange={(event) => onChange(event.target.value as Value)}
    >
      {options.map((option) => (
        <option
          key={option.value}
          value={option.value}
          disabled={option.disabled}
        >
          {option.label}
        </option>
      ))}
    </select>
  );
}

export function Toggle({
  label,
  checked,
  onChange,
  disabled = false,
}: {
  label: string;
  checked: boolean;
  onChange: (checked: boolean) => void;
  disabled?: boolean;
}) {
  return (
    <label className="flex items-center gap-2">
      <input
        type="checkbox"
        className="size-3.5 accent-violet"
        checked={checked}
        disabled={disabled}
        onChange={(event) => onChange(event.target.checked)}
      />
      <span className={disabled ? "text-mute" : ""}>{label}</span>
    </label>
  );
}

export function Button({
  children,
  onClick,
  kind = "quiet",
  disabled = false,
  title,
}: {
  children: ReactNode;
  onClick: () => void;
  kind?: "primary" | "quiet";
  disabled?: boolean;
  title?: string;
}) {
  const look =
    kind === "primary"
      ? "bg-violet text-white hover:bg-violet-deep disabled:bg-line disabled:text-mute"
      : "border border-line bg-white text-ink hover:border-mute disabled:text-mute disabled:hover:border-line";
  return (
    <button
      type="button"
      title={title}
      disabled={disabled}
      onClick={onClick}
      className={`inline-flex h-7 items-center gap-1.5 rounded px-2.5 font-medium whitespace-nowrap ${look}`}
    >
      {children}
    </button>
  );
}
