// What opens over the window: tooltips, popovers, menus, dialogs, toasts.

import { Dialog as BaseDialog } from "@base-ui/react/dialog";
import { Menu as BaseMenu } from "@base-ui/react/menu";
import { Popover as BasePopover } from "@base-ui/react/popover";
import { Toast as BaseToast } from "@base-ui/react/toast";
import { Tooltip as BaseTooltip } from "@base-ui/react/tooltip";
import { X } from "lucide-react";
import type { ReactElement, ReactNode } from "react";

import { cx } from "./cx.ts";

const opening =
  "origin-[var(--transform-origin)] transition-[opacity,transform] duration-150 ease-out-strong " +
  "data-[starting-style]:scale-[0.97] data-[starting-style]:opacity-0 " +
  "data-[ending-style]:scale-[0.97] data-[ending-style]:opacity-0";

export const tooltipPopup = cx(
  "rounded-control bg-raised px-2 py-1 text-[12px] leading-tight font-medium text-ink shadow-popover",
  opening,
);

export const popupSurface = cx(
  "rounded-panel bg-raised text-ink shadow-popover outline-none",
  opening,
);

// A few words about a control, for a pointer that rests on it.
export function Tooltip({
  label,
  children,
  side = "top",
}: {
  label: ReactNode;
  children: ReactElement;
  side?: "top" | "bottom" | "left" | "right";
}) {
  return (
    <BaseTooltip.Root>
      <BaseTooltip.Trigger render={children} />
      <BaseTooltip.Portal>
        <BaseTooltip.Positioner side={side} sideOffset={8} collisionPadding={8}>
          <BaseTooltip.Popup className={tooltipPopup}>
            {label}
          </BaseTooltip.Popup>
        </BaseTooltip.Positioner>
      </BaseTooltip.Portal>
    </BaseTooltip.Root>
  );
}

export function Popover({
  trigger,
  children,
  side = "bottom",
  align = "start",
}: {
  trigger: ReactElement;
  children: ReactNode;
  side?: "top" | "bottom" | "left" | "right";
  align?: "start" | "center" | "end";
}) {
  return (
    <BasePopover.Root>
      <BasePopover.Trigger render={trigger} />
      <BasePopover.Portal>
        <BasePopover.Positioner side={side} align={align} sideOffset={8}>
          <BasePopover.Popup className={cx(popupSurface, "p-3")}>
            {children}
          </BasePopover.Popup>
        </BasePopover.Positioner>
      </BasePopover.Portal>
    </BasePopover.Root>
  );
}

export interface MenuItem {
  label: string;
  icon?: ReactNode;
  // The keys that do the same, as a person reads them.
  shortcut?: string;
  onSelect: () => void;
  disabled?: boolean;
  danger?: boolean;
  // Starts a new group, under a hairline.
  separated?: boolean;
}

export function Menu({
  trigger,
  items,
  align = "start",
}: {
  trigger: ReactElement;
  items: readonly MenuItem[];
  align?: "start" | "center" | "end";
}) {
  return (
    <BaseMenu.Root>
      <BaseMenu.Trigger render={trigger} />
      <BaseMenu.Portal>
        <BaseMenu.Positioner align={align} sideOffset={6}>
          <BaseMenu.Popup className={cx(popupSurface, "min-w-52 p-1")}>
            {items.map((item) => (
              <div key={item.label}>
                {item.separated === true ? (
                  <BaseMenu.Separator className="mx-1 my-1 h-px bg-line" />
                ) : null}
                <BaseMenu.Item
                  disabled={item.disabled === true}
                  onClick={item.onSelect}
                  className={cx(
                    "flex h-8 cursor-default items-center gap-2.5 rounded-control px-2.5 outline-none",
                    "data-[highlighted]:bg-hover data-[disabled]:opacity-45",
                    "[&>svg]:size-3.5 [&>svg]:text-muted",
                    item.danger === true && "text-danger [&>svg]:text-danger",
                  )}
                >
                  {item.icon}
                  <span className="flex-1">{item.label}</span>
                  {item.shortcut === undefined ? null : (
                    <span className="text-[12px] text-quiet">
                      {item.shortcut}
                    </span>
                  )}
                </BaseMenu.Item>
              </div>
            ))}
          </BaseMenu.Popup>
        </BaseMenu.Positioner>
      </BaseMenu.Portal>
    </BaseMenu.Root>
  );
}

// A question the window asks before it goes on.
export function Dialog({
  open,
  onOpenChange,
  title,
  description,
  children,
  actions,
}: {
  open: boolean;
  onOpenChange: (open: boolean) => void;
  title: string;
  description?: ReactNode;
  children?: ReactNode;
  actions?: ReactNode;
}) {
  return (
    <BaseDialog.Root open={open} onOpenChange={onOpenChange}>
      <BaseDialog.Portal>
        <BaseDialog.Backdrop className="fixed inset-0 bg-[rgb(4_8_18/0.55)] backdrop-blur-[2px] transition-opacity duration-150 data-[ending-style]:opacity-0 data-[starting-style]:opacity-0" />
        <BaseDialog.Popup
          className={cx(
            popupSurface,
            "fixed top-1/2 left-1/2 w-[26rem] max-w-[calc(100vw-2rem)] -translate-x-1/2 -translate-y-1/2 p-5",
          )}
        >
          <BaseDialog.Title className="font-display text-[17px] leading-snug font-semibold tracking-[-0.01em]">
            {title}
          </BaseDialog.Title>
          {description === undefined ? null : (
            <BaseDialog.Description className="mt-1.5 text-muted">
              {description}
            </BaseDialog.Description>
          )}
          {children === undefined ? null : (
            <div className="mt-4">{children}</div>
          )}
          {actions === undefined ? null : (
            <div className="mt-5 flex justify-end gap-2">{actions}</div>
          )}
        </BaseDialog.Popup>
      </BaseDialog.Portal>
    </BaseDialog.Root>
  );
}

const toasts = BaseToast.createToastManager();

/**
 * Tells a person what just happened, for a few seconds, without taking the
 * window from them.
 */
export function toast(message: {
  title: string;
  description?: string;
  tone?: "neutral" | "danger";
}): void {
  toasts.add({
    title: message.title,
    description: message.description,
    type: message.tone ?? "neutral",
    timeout: message.tone === "danger" ? 8000 : 3500,
  });
}

function ToastList() {
  const { toasts: shown } = BaseToast.useToastManager();
  return shown.map((item) => (
    <BaseToast.Root
      key={item.id}
      toast={item}
      className={cx(
        "flex w-[20rem] items-start gap-3 rounded-panel bg-raised px-3.5 py-3 text-ink shadow-popover",
        "transition-[opacity,transform] duration-200 ease-out-strong",
        "data-[starting-style]:translate-y-2 data-[starting-style]:opacity-0",
        "data-[ending-style]:translate-y-2 data-[ending-style]:opacity-0",
        item.type === "danger" && "ring-1 ring-danger/40",
      )}
    >
      <div className="min-w-0 flex-1">
        <BaseToast.Title className="font-medium" />
        <BaseToast.Description className="text-muted" />
      </div>
      <BaseToast.Close
        aria-label="Dismiss"
        className="-m-1 rounded-control p-1 text-muted hover:bg-hover hover:text-ink"
      >
        <X className="size-3.5" />
      </BaseToast.Close>
    </BaseToast.Root>
  ));
}

// Holds what the overlays share: one delay for tooltips, one place for toasts.
export function OverlayProvider({ children }: { children: ReactNode }) {
  return (
    <BaseTooltip.Provider delay={450} closeDelay={0}>
      <BaseToast.Provider toastManager={toasts}>
        {children}
        <BaseToast.Portal>
          <BaseToast.Viewport className="fixed right-4 bottom-4 z-50 flex flex-col gap-2">
            <ToastList />
          </BaseToast.Viewport>
        </BaseToast.Portal>
      </BaseToast.Provider>
    </BaseTooltip.Provider>
  );
}
