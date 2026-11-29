// Buttons. One action on a screen may be primary; it carries the brand's
// gradient.

import { Tooltip as BaseTooltip } from "@base-ui/react/tooltip";
import type { ComponentProps, ReactNode } from "react";

import { cx } from "./cx.ts";
import { Spinner } from "./feedback.tsx";
import { tooltipPopup } from "./overlays.tsx";

export type ButtonVariant = "primary" | "solid" | "subtle" | "ghost" | "danger";
// The large size is for a page, where an action is a call to it.
export type ButtonSize = "sm" | "md" | "lg";

const base =
  "relative inline-flex shrink-0 items-center justify-center gap-1.5 rounded-control " +
  "font-medium whitespace-nowrap select-none " +
  "transition-[transform,background-color,border-color,color,filter,opacity] duration-150 ease-out-strong " +
  "active:scale-[0.97] disabled:pointer-events-none disabled:opacity-45 " +
  "[&>svg]:size-3.5 [&>svg]:shrink-0";

const sizes: Record<ButtonSize, string> = {
  sm: "h-7 px-2.5 text-[12.5px]",
  md: "h-8 px-3 text-[13px]",
  lg: "h-11 gap-2 rounded-[8px] px-5 text-[15px] [&>svg]:size-4",
};

const variants: Record<ButtonVariant, string> = {
  primary:
    "bg-[image:var(--ms-gradient-action)] text-white shadow-action hover:brightness-110",
  solid: "bg-accent text-on-accent hover:brightness-110",
  subtle:
    "border border-line-strong bg-raised text-ink hover:bg-hover active:bg-pressed",
  ghost: "text-muted hover:bg-hover hover:text-ink active:bg-pressed",
  danger:
    "border border-danger/40 bg-danger-soft text-danger hover:border-danger/70",
};

/**
 * The look of a button, for what acts as one and is not a `button`: a link
 * that is a call to action.
 */
export function buttonClass({
  variant = "subtle",
  size = "md",
}: {
  variant?: ButtonVariant;
  size?: ButtonSize;
} = {}): string {
  return cx(base, sizes[size], variants[variant]);
}

export interface ButtonProps extends Omit<ComponentProps<"button">, "type"> {
  variant?: ButtonVariant;
  size?: ButtonSize;
  // Shows that the action is under way, and takes no further press.
  loading?: boolean;
}

export function Button({
  variant = "subtle",
  size = "md",
  loading = false,
  disabled,
  className,
  children,
  ...rest
}: ButtonProps) {
  return (
    <button
      type="button"
      disabled={disabled === true || loading}
      aria-busy={loading || undefined}
      className={cx(base, sizes[size], variants[variant], className)}
      {...rest}
    >
      {loading ? <Spinner /> : null}
      {children}
    </button>
  );
}

const squares: Record<ButtonSize, string> = {
  sm: "size-7",
  md: "size-8",
  lg: "size-11",
};

/**
 * A button that is an icon alone. Its label is its accessible name and the
 * tooltip a pointer finds.
 */
export function IconButton({
  label,
  variant = "ghost",
  size = "md",
  tooltipSide = "top",
  className,
  children,
  ...rest
}: Omit<ButtonProps, "loading" | "aria-label"> & {
  label: string;
  // The side of the button its tooltip opens on, where the top has no room.
  tooltipSide?: "top" | "bottom" | "left" | "right";
  children: ReactNode;
}) {
  return (
    <BaseTooltip.Root>
      <BaseTooltip.Trigger
        render={
          <button
            type="button"
            aria-label={label}
            className={cx(
              base,
              squares[size],
              variants[variant],
              "[&>svg]:size-4",
              className,
            )}
            {...rest}
          />
        }
      >
        {children}
      </BaseTooltip.Trigger>
      <BaseTooltip.Portal>
        <BaseTooltip.Positioner
          side={tooltipSide}
          sideOffset={8}
          collisionPadding={8}
        >
          <BaseTooltip.Popup className={tooltipPopup}>
            {label}
          </BaseTooltip.Popup>
        </BaseTooltip.Positioner>
      </BaseTooltip.Portal>
    </BaseTooltip.Root>
  );
}
