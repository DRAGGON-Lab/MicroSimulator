// What tells a person the state of things: a spinner, a chip, a banner, an
// empty place, a keyboard key.

import { CircleAlert, Info, TriangleAlert, X } from "lucide-react";
import type { ReactNode } from "react";

import { cx } from "./cx.ts";

export function Spinner({ className }: { className?: string }) {
  return (
    <span
      role="status"
      aria-label="Working"
      className={cx(
        "inline-block size-3.5 animate-spin-fast rounded-full border-2 border-current border-r-transparent",
        className,
      )}
    />
  );
}

export type Tone = "neutral" | "accent" | "live" | "warning" | "danger";

const chipTones: Record<Tone, string> = {
  neutral: "bg-hover text-muted",
  accent: "bg-accent-soft text-accent",
  live: "bg-live-soft text-live",
  warning: "bg-warning-soft text-warning",
  danger: "bg-danger-soft text-danger",
};

// A short word that classes something: a kind, a state, a count.
export function Chip({
  tone = "neutral",
  dot = false,
  children,
}: {
  tone?: Tone;
  // A dot before the word, for a state that is live.
  dot?: boolean;
  children: ReactNode;
}) {
  return (
    <span
      className={cx(
        "inline-flex h-5 items-center gap-1.5 rounded-pill px-2 text-[11.5px] font-medium whitespace-nowrap",
        chipTones[tone],
      )}
    >
      {dot ? (
        <span className="size-1.5 rounded-full bg-current" aria-hidden />
      ) : null}
      {children}
    </span>
  );
}

const bannerTones = {
  info: {
    look: "border-accent/30 bg-accent-soft",
    icon: Info,
    ink: "text-accent",
  },
  warning: {
    look: "border-warning/35 bg-warning-soft",
    icon: TriangleAlert,
    ink: "text-warning",
  },
  danger: {
    look: "border-danger/35 bg-danger-soft",
    icon: CircleAlert,
    ink: "text-danger",
  },
} as const;

/**
 * Something a person should know about what is on screen, with what they can
 * do about it.
 */
export function Banner({
  tone = "info",
  title,
  children,
  action,
  onDismiss,
}: {
  tone?: keyof typeof bannerTones;
  title?: string;
  children?: ReactNode;
  action?: ReactNode;
  onDismiss?: () => void;
}) {
  const { look, icon: Icon, ink } = bannerTones[tone];
  return (
    <div
      role={tone === "danger" ? "alert" : "status"}
      className={cx(
        "flex items-start gap-2.5 rounded-panel border px-3 py-2.5",
        look,
      )}
    >
      <Icon className={cx("mt-0.5 size-4 shrink-0", ink)} aria-hidden />
      <div className="min-w-0 flex-1" data-selectable>
        {title === undefined ? null : (
          <p className="font-medium text-ink">{title}</p>
        )}
        {children === undefined ? null : (
          <div className="text-ink/85">{children}</div>
        )}
      </div>
      {action}
      {onDismiss === undefined ? null : (
        <button
          type="button"
          aria-label="Dismiss"
          onClick={onDismiss}
          className="-m-1 rounded-control p-1 text-muted transition-colors hover:bg-hover hover:text-ink"
        >
          <X className="size-3.5" />
        </button>
      )}
    </div>
  );
}

// A place with nothing in it yet, and how to put something there.
export function EmptyState({
  art,
  title,
  children,
  actions,
  onStage = false,
}: {
  art?: ReactNode;
  title: string;
  children?: ReactNode;
  actions?: ReactNode;
  // Drawn over the stage, which is dark in both themes.
  onStage?: boolean;
}) {
  return (
    <div className="flex h-full items-center justify-center p-8">
      <div className="flex max-w-[26rem] flex-col items-center text-center">
        {art}
        <h2
          className={cx(
            "font-display text-[19px] leading-snug font-semibold tracking-[-0.01em]",
            art !== undefined && "mt-5",
            onStage ? "text-stage-ink" : "text-ink",
          )}
        >
          {title}
        </h2>
        {children === undefined ? null : (
          <p
            className={cx(
              "mt-1.5 text-[13px]",
              onStage ? "text-stage-muted" : "text-muted",
            )}
          >
            {children}
          </p>
        )}
        {actions === undefined ? null : (
          <div className="mt-5 flex gap-2">{actions}</div>
        )}
      </div>
    </div>
  );
}

// A key of the keyboard, as it is named on one.
export function Kbd({ children }: { children: ReactNode }) {
  return (
    <kbd className="inline-flex h-[18px] min-w-[18px] items-center justify-center rounded-[4px] border border-line-strong bg-raised px-1 font-sans text-[11px] font-medium text-muted">
      {children}
    </kbd>
  );
}
