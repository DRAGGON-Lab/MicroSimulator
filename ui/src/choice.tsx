// Controls that choose: on or off, one of several, a place along a range.

import { Checkbox as BaseCheckbox } from "@base-ui/react/checkbox";
import { Select as BaseSelect } from "@base-ui/react/select";
import { Slider as BaseSlider } from "@base-ui/react/slider";
import { Switch as BaseSwitch } from "@base-ui/react/switch";
import { Tabs as BaseTabs } from "@base-ui/react/tabs";
import { Check, ChevronsUpDown } from "lucide-react";
import type { ReactNode } from "react";

import { cx } from "./cx.ts";
import { inputBox, useField } from "./fields.tsx";
import { popupSurface } from "./overlays.tsx";

// Turns something on or off, at once.
export function Switch({
  checked,
  onChange,
  label,
  disabled = false,
}: {
  checked: boolean;
  onChange: (checked: boolean) => void;
  // What it turns on, read beside it.
  label: string;
  disabled?: boolean;
}) {
  return (
    <label
      className={cx(
        "flex items-center justify-between gap-3",
        disabled && "opacity-50",
      )}
    >
      <span>{label}</span>
      <BaseSwitch.Root
        checked={checked}
        onCheckedChange={onChange}
        disabled={disabled}
        className={cx(
          // The thumb is centered in the track by the track itself, whatever
          // element the track is drawn as.
          "relative flex h-[18px] w-8 shrink-0 items-center rounded-pill bg-line-strong p-0 transition-colors duration-150",
          "data-[checked]:bg-accent",
        )}
      >
        <BaseSwitch.Thumb className="block size-3.5 translate-x-0.5 rounded-full bg-white shadow-[0_1px_2px_rgb(0_0_0/0.35)] transition-transform duration-150 ease-out-strong data-[checked]:translate-x-4" />
      </BaseSwitch.Root>
    </label>
  );
}

// Marks one thing of a set, to be acted on later.
export function Checkbox({
  checked,
  onChange,
  label,
  disabled = false,
}: {
  checked: boolean;
  onChange: (checked: boolean) => void;
  label: string;
  disabled?: boolean;
}) {
  return (
    <label className={cx("flex items-center gap-2", disabled && "opacity-50")}>
      <BaseCheckbox.Root
        checked={checked}
        onCheckedChange={onChange}
        disabled={disabled}
        className={cx(
          "flex size-4 shrink-0 items-center justify-center rounded-[4px] border border-line-strong bg-sunken transition-colors duration-150",
          "data-[checked]:border-accent data-[checked]:bg-accent",
        )}
      >
        <BaseCheckbox.Indicator className="text-on-accent">
          <Check className="size-3" strokeWidth={3} />
        </BaseCheckbox.Indicator>
      </BaseCheckbox.Root>
      <span>{label}</span>
    </label>
  );
}

export interface Option<Value extends string> {
  value: Value;
  label: string;
  // Said under the label in the list, for a choice that needs explaining.
  description?: string;
  disabled?: boolean;
}

// One of several, from a list that opens.
export function Select<Value extends string>({
  value,
  options,
  onChange,
  disabled = false,
  id,
  "aria-label": ariaLabel,
}: {
  value: Value;
  options: ReadonlyArray<Option<Value>>;
  onChange: (value: Value) => void;
  disabled?: boolean;
  id?: string;
  "aria-label"?: string;
}) {
  const field = useField();
  return (
    <BaseSelect.Root
      value={value}
      onValueChange={(next) => next !== null && onChange(next as Value)}
      items={options}
      disabled={disabled}
    >
      <BaseSelect.Trigger
        id={id ?? field.id}
        aria-label={ariaLabel}
        aria-describedby={field.describedBy}
        className={cx(
          inputBox,
          "cursor-default justify-between gap-2 px-2 text-left outline-none",
          "data-[popup-open]:border-accent data-[disabled]:opacity-50",
        )}
      >
        <BaseSelect.Value className="truncate" />
        <BaseSelect.Icon className="shrink-0 text-quiet">
          <ChevronsUpDown className="size-3.5" />
        </BaseSelect.Icon>
      </BaseSelect.Trigger>
      <BaseSelect.Portal>
        <BaseSelect.Positioner
          sideOffset={6}
          alignItemWithTrigger={false}
          className="z-50"
        >
          <BaseSelect.Popup
            className={cx(
              popupSurface,
              "max-h-[18rem] min-w-[var(--anchor-width)] overflow-y-auto p-1",
            )}
          >
            {options.map((option) => (
              <BaseSelect.Item
                key={option.value}
                value={option.value}
                disabled={option.disabled === true}
                className={cx(
                  "grid cursor-default grid-cols-[1fr_auto] items-center gap-x-3 rounded-control px-2.5 py-1.5 outline-none",
                  "data-[highlighted]:bg-hover data-[disabled]:opacity-45",
                )}
              >
                <BaseSelect.ItemText>{option.label}</BaseSelect.ItemText>
                <BaseSelect.ItemIndicator className="text-accent">
                  <Check className="size-3.5" strokeWidth={2.5} />
                </BaseSelect.ItemIndicator>
                {option.description === undefined ? null : (
                  <span className="col-span-2 text-[12px] text-quiet">
                    {option.description}
                  </span>
                )}
              </BaseSelect.Item>
            ))}
          </BaseSelect.Popup>
        </BaseSelect.Positioner>
      </BaseSelect.Portal>
    </BaseSelect.Root>
  );
}

// A place along a range, set by dragging.
export function Slider({
  value,
  onChange,
  minimum,
  maximum,
  step = 1,
  disabled = false,
  "aria-label": ariaLabel,
}: {
  value: number;
  onChange: (value: number) => void;
  minimum: number;
  maximum: number;
  step?: number;
  disabled?: boolean;
  "aria-label"?: string;
}) {
  const field = useField();
  return (
    <BaseSlider.Root
      value={value}
      onValueChange={(next) => onChange(next as number)}
      min={minimum}
      max={maximum}
      step={step}
      disabled={disabled}
      className="flex h-7 w-full items-center data-[disabled]:opacity-50"
    >
      <BaseSlider.Control className="flex h-4 w-full items-center">
        <BaseSlider.Track className="relative h-1 w-full rounded-pill bg-line-strong">
          <BaseSlider.Indicator className="rounded-pill bg-accent" />
          <BaseSlider.Thumb
            id={field.id}
            aria-label={ariaLabel}
            className="size-3.5 rounded-full border-2 border-accent bg-white shadow-[0_1px_3px_rgb(0_0_0/0.35)] outline-none transition-transform duration-150 ease-out-strong hover:scale-110 has-[:focus-visible]:shadow-[0_0_0_4px_var(--ms-accent-soft)] data-[dragging]:scale-110"
          />
        </BaseSlider.Track>
      </BaseSlider.Control>
    </BaseSlider.Root>
  );
}

/**
 * One of a few, all in view, with the chosen one marked by a tile that slides
 * to it. As tabs it switches what a place shows; alone it sets a value.
 */
export function Segmented<Value extends string>({
  value,
  options,
  onChange,
  size = "md",
  "aria-label": ariaLabel,
}: {
  value: Value;
  options: ReadonlyArray<{ value: Value; label: string; icon?: ReactNode }>;
  onChange: (value: Value) => void;
  size?: "sm" | "md";
  "aria-label": string;
}) {
  return (
    <BaseTabs.Root
      value={value}
      onValueChange={(next) => onChange(next as Value)}
    >
      <BaseTabs.List
        aria-label={ariaLabel}
        className={cx(
          "relative z-0 inline-flex rounded-[8px] bg-hover p-0.5",
          size === "md" ? "h-8" : "h-7",
        )}
      >
        {options.map((option) => (
          <BaseTabs.Tab
            key={option.value}
            value={option.value}
            className={cx(
              "flex h-full flex-1 items-center justify-center gap-1.5 rounded-control px-3 font-medium whitespace-nowrap text-muted outline-none",
              "transition-colors duration-150 hover:text-ink data-[active]:text-ink",
              "focus-visible:outline-2 focus-visible:outline-accent [&>svg]:size-3.5",
            )}
          >
            {option.icon}
            {option.label}
          </BaseTabs.Tab>
        ))}
        <BaseTabs.Indicator className="absolute top-1/2 left-0 -z-10 h-[calc(100%-4px)] w-[var(--active-tab-width)] translate-x-[var(--active-tab-left)] -translate-y-1/2 rounded-control bg-raised shadow-[inset_0_0_0_1px_var(--ms-line-strong),0_1px_2px_rgb(0_0_0/0.18)] transition-[translate,width] duration-200 ease-out-strong" />
      </BaseTabs.List>
    </BaseTabs.Root>
  );
}

/**
 * Tabs across the top of a panel, underlined where one is open. The panels
 * are the caller's to draw for the value it holds.
 */
export function Tabs<Value extends string>({
  value,
  tabs,
  onChange,
  "aria-label": ariaLabel,
}: {
  value: Value;
  tabs: ReadonlyArray<{ value: Value; label: string; count?: number }>;
  onChange: (value: Value) => void;
  "aria-label": string;
}) {
  return (
    <BaseTabs.Root
      value={value}
      onValueChange={(next) => onChange(next as Value)}
    >
      <BaseTabs.List
        aria-label={ariaLabel}
        className="relative flex h-10 gap-4 border-b border-line px-4"
      >
        {tabs.map((tab) => (
          <BaseTabs.Tab
            key={tab.value}
            value={tab.value}
            className="flex h-full items-center gap-1.5 font-medium text-muted outline-none transition-colors duration-150 hover:text-ink focus-visible:text-ink data-[active]:text-ink"
          >
            {tab.label}
            {tab.count === undefined ? null : (
              <span className="rounded-pill bg-hover px-1.5 text-[11px] text-muted">
                {tab.count}
              </span>
            )}
          </BaseTabs.Tab>
        ))}
        <BaseTabs.Indicator className="absolute bottom-[-1px] left-0 h-0.5 w-[var(--active-tab-width)] translate-x-[var(--active-tab-left)] rounded-pill bg-accent transition-[translate,width] duration-200 ease-out-strong" />
      </BaseTabs.List>
    </BaseTabs.Root>
  );
}

/**
 * A column of places, of which one is where a person is: each an icon over
 * its name, with a quiet tile behind the one chosen.
 */
export function PlaceTabs<Value extends string>({
  value,
  options,
  onChange,
  "aria-label": ariaLabel,
}: {
  value: Value;
  options: ReadonlyArray<{ value: Value; label: string; icon: ReactNode }>;
  onChange: (value: Value) => void;
  "aria-label": string;
}) {
  return (
    <BaseTabs.Root
      orientation="vertical"
      value={value}
      onValueChange={(next) => onChange(next as Value)}
    >
      <BaseTabs.List
        aria-label={ariaLabel}
        className="relative z-0 flex flex-col gap-1"
      >
        {options.map((option) => (
          <BaseTabs.Tab
            key={option.value}
            value={option.value}
            className={cx(
              "flex w-12 flex-col items-center gap-1 rounded-control pt-2 pb-1.5 text-[11px] leading-none font-medium text-muted outline-none",
              "transition-colors duration-150 hover:text-ink data-[active]:text-ink",
              "focus-visible:outline-2 focus-visible:outline-accent [&>svg]:size-[17px] data-[active]:[&>svg]:text-accent",
            )}
          >
            {option.icon}
            {option.label}
          </BaseTabs.Tab>
        ))}
        <BaseTabs.Indicator className="absolute top-0 left-0 -z-10 h-[var(--active-tab-height)] w-full translate-y-[var(--active-tab-top)] rounded-control bg-hover transition-[translate,height] duration-200 ease-out-strong" />
      </BaseTabs.List>
    </BaseTabs.Root>
  );
}
