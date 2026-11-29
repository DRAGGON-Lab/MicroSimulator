// The window's bar: the product's name at its middle, and the commands that
// belong to the window as a whole at its end.

import { ChevronLeft, Moon, Sun } from "lucide-react";

import {
  Button,
  Chip,
  cx,
  IconButton,
  useTheme,
  Wordmark,
} from "@microsimulator/ui";
import type { Controller } from "../controller.ts";
import { FileMenu } from "./FileMenu.tsx";

export function TitleBar({
  app,
  onHome,
  native,
}: {
  app: Controller;
  // Asked for by the way back and by the product's name.
  onHome: () => void;
  native: boolean;
}) {
  const theme = useTheme();
  const somethingOpen = app.viewing !== null || app.open !== null;
  return (
    <header
      data-tauri-drag-region
      className={cx(
        "relative flex h-11 shrink-0 items-center border-b border-line bg-surface pr-2",
        // The app's own window draws its close, minimize and zoom buttons
        // over the bar's start.
        native ? "pl-[5.25rem]" : "pl-2",
      )}
    >
      {/* The way back carries no tooltip, which would cover the page. */}
      {somethingOpen ? (
        <Button
          variant="ghost"
          aria-label="Library"
          className="relative size-8 px-0"
          onClick={onHome}
        >
          <ChevronLeft />
        </Button>
      ) : null}
      <div className="pointer-events-none absolute inset-0 flex items-center justify-center">
        {/* The name is a flex item whether or not it is a button, so that no
            line of the button's own text sets where it stands. */}
        {somethingOpen ? (
          <button
            type="button"
            aria-label="Go to the library"
            onClick={onHome}
            className="pointer-events-auto flex rounded-control outline-none transition-opacity duration-150 hover:opacity-80 focus-visible:outline-2 focus-visible:outline-offset-4 focus-visible:outline-accent"
          >
            <Wordmark size={15} />
          </button>
        ) : (
          <Wordmark size={15} />
        )}
      </div>
      <div className="ml-auto flex items-center gap-0.5">
        {app.info !== null && !app.info.simulates ? (
          <Chip tone="warning">Stand-in engine</Chip>
        ) : null}
        <IconButton
          label={
            theme.theme === "dark"
              ? "Use the light theme"
              : "Use the dark theme"
          }
          onClick={() =>
            theme.choose(theme.theme === "dark" ? "light" : "dark")
          }
        >
          {theme.theme === "dark" ? <Sun /> : <Moon />}
        </IconButton>
        <FileMenu app={app} onHome={onHome} />
      </div>
    </header>
  );
}
