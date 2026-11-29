// The shell: the title bar, with the open document and the switch between
// its Model and its Run, over whichever of the two is open.

import {
  Ellipsis,
  FilePlus2,
  Film,
  FolderOpen,
  Image,
  History,
  Moon,
  Redo2,
  Save,
  SaveAll,
  Sun,
  Undo2,
  X,
} from "lucide-react";
import { useEffect, useMemo, useState } from "react";

import { platform as hostPlatform, type Platform } from "../engine/index.ts";
import { examples, groups, type Example } from "../library/examples.ts";
import { ModelView } from "../model/ModelView.tsx";
import { RunView } from "../run/RunView.tsx";
import { ViewingView } from "../run/ViewingView.tsx";
import {
  Banner,
  Button,
  Chip,
  cx,
  IconButton,
  Kbd,
  ListRow,
  Wordmark,
  Menu,
  Segmented,
  toast,
  useTheme,
} from "../ui/index.ts";
import { useController, type Controller } from "./controller.ts";
import { DeviceGlyph } from "./DeviceGlyph.tsx";
import { deviceNames, fileName, formatCount, titleCase } from "./format.ts";

type Place = "Model" | "Run";

function describe(example: Example): string {
  return [
    deviceNames[example.device],
    formatCount(example.strains, "strain", "strains"),
    ...(example.signals.length === 0 ? [] : [example.signals.join(" and ")]),
  ].join(", ");
}

// An action of the welcome screen, in a column of them: what it does, what
// that means, and its shortcut when it has one.
function WelcomeAction({
  icon,
  title,
  description,
  shortcut,
  onClick,
}: {
  icon: React.ReactNode;
  title: string;
  description: string;
  shortcut?: string;
  onClick: () => void;
}) {
  return (
    <button
      type="button"
      onClick={onClick}
      className="group flex w-full items-center gap-3 rounded-panel px-3.5 py-2.5 text-left outline-none transition-colors duration-150 hover:bg-hover focus-visible:outline-2 focus-visible:outline-accent active:bg-pressed"
    >
      <span className="grid size-8 shrink-0 place-items-center rounded-control border border-line bg-raised text-muted transition-colors duration-150 group-hover:border-line-strong group-hover:text-ink [&_svg]:size-4">
        {icon}
      </span>
      <span className="min-w-0 flex-1">
        <span className="block truncate font-medium">{title}</span>
        <span className="block truncate text-[12px] text-muted">
          {description}
        </span>
      </span>
      {shortcut === undefined ? null : (
        <span aria-hidden className="flex shrink-0 gap-1">
          <Kbd>⌘</Kbd>
          <Kbd>{shortcut}</Kbd>
        </span>
      )}
    </button>
  );
}

function Welcome({ app }: { app: Controller }) {
  return (
    <div className="relative h-full overflow-hidden">
      {/* The brand's blue, as light from the corner the page is read from. */}
      <div
        aria-hidden
        className="pointer-events-none absolute -top-48 -left-40 size-[38rem] rounded-full bg-[radial-gradient(closest-side,rgb(10_80_255/0.16),transparent)]"
      />
      <div className="relative mx-auto grid h-full max-w-[76rem] grid-cols-[22rem_minmax(0,1fr)] gap-14 px-10">
        {/* What the app is and how to begin. It stays where it is. */}
        <div className="flex min-h-0 flex-col overflow-y-auto py-14">
          <Wordmark size={34} />
          <h1 className="mt-9 font-display text-[30px] leading-[1.12] font-semibold tracking-[-0.02em]">
            Compose a model of cells in a device. Run it. Watch it grow.
          </h1>
          <p className="mt-4 text-[14px] text-muted">
            A model says what cells do and where they live. A run is one
            execution of it. Open one of the models here, or bring your own.
          </p>

          <Button
            variant="primary"
            className="mt-8 h-10 w-full justify-between px-3.5"
            onClick={() => void app.openFile()}
          >
            <span className="mr-auto flex items-center gap-2">
              <FolderOpen /> Open a document
            </span>
            <span
              aria-hidden
              className="flex gap-1 text-[11px] font-medium [&>span]:grid [&>span]:h-[18px] [&>span]:min-w-[18px] [&>span]:place-items-center [&>span]:rounded-[4px] [&>span]:bg-white/20 [&>span]:px-1"
            >
              <span>⌘</span>
              <span>O</span>
            </span>
          </Button>

          {/* The rows are as wide as the button and padded as it is, so
              their icons and shortcuts stand under its own. */}
          <div className="mt-2 flex flex-col">
            <WelcomeAction
              icon={<FilePlus2 />}
              title="New model"
              description="One strain in an empty chamber"
              shortcut="N"
              onClick={app.newDocument}
            />
            <WelcomeAction
              icon={<History />}
              title="Continue a checkpoint"
              description="Carry a saved run on from where it stopped"
              onClick={() => void app.openCheckpoint()}
            />
          </div>

          <p className="mt-5 px-3.5 text-[12px] text-quiet">
            Or look at what a run saved
          </p>
          <div className="mt-1 flex flex-col">
            <WelcomeAction
              icon={<Image />}
              title="Open a scene"
              description="One moment of a run, as a file"
              onClick={() => void app.openScene()}
            />
            <WelcomeAction
              icon={<Film />}
              title="Open a recording"
              description="A folder of frames to move through"
              onClick={() => void app.openRecording()}
            />
          </div>
        </div>

        {/* The library. It alone scrolls, and fades at the edges it passes. */}
        <div className="min-h-0 overflow-y-auto [mask-image:linear-gradient(to_bottom,transparent,black_3.5rem,black_calc(100%-3.5rem),transparent)]">
          <div className="flex flex-col gap-7 py-14">
            {groups.map((group) => (
              <section key={group}>
                <h2 className="px-3 font-display text-[15px] font-semibold">
                  {group}
                </h2>
                <div className="mt-2 grid grid-cols-2 gap-x-2">
                  {examples
                    .filter((example) => example.group === group)
                    .map((example) => (
                      <ListRow
                        key={example.title}
                        title={example.title}
                        description={describe(example)}
                        leading={<DeviceGlyph device={example.device} />}
                        onClick={() =>
                          app.openModel(example.document, example.timeStep)
                        }
                      />
                    ))}
                </div>
              </section>
            ))}
          </div>
        </div>
      </div>
    </div>
  );
}

function TitleBar({
  app,
  place,
  onPlace,
  native,
}: {
  app: Controller;
  place: Place;
  onPlace: (place: Place) => void;
  native: boolean;
}) {
  const theme = useTheme();
  const open = app.open;
  const title = open?.effective.spec?.title;
  return (
    <header
      data-tauri-drag-region
      className={cx(
        "relative flex h-12 shrink-0 items-center gap-3 border-b border-line bg-surface pr-3",
        // The app's own window draws its close, minimize and zoom buttons
        // over the bar's start.
        native ? "pl-[5.25rem]" : "pl-4",
      )}
    >
      <Wordmark size={15} className="shrink-0" />
      {app.viewing === null && open === null ? null : (
        <span aria-hidden className="h-4 w-px shrink-0 bg-line-strong" />
      )}
      {app.viewing !== null ? (
        <div className="flex min-w-0 items-center gap-2.5">
          <span className="truncate font-display text-[14px] font-semibold tracking-[-0.01em]">
            {app.viewing.name}
          </span>
          <Chip>
            {app.viewing.recording === undefined ? "Scene" : "Recording"}
          </Chip>
        </div>
      ) : open === null ? null : (
        <div className="flex min-w-0 items-center gap-2.5">
          <span className="truncate font-display text-[14px] font-semibold tracking-[-0.01em]">
            {titleCase(title ?? "Untitled")}
          </span>
          {open.path === null ? (
            <Chip>Not saved to a file</Chip>
          ) : (
            <span className="truncate font-mono text-[12px] text-quiet">
              {fileName(open.path)}
            </span>
          )}
          {open.dirty && open.path !== null ? (
            <Chip tone="warning">Edited</Chip>
          ) : null}
          {open.issues.length === 0 ? null : (
            <Chip tone="danger">
              {formatCount(open.issues.length, "issue", "issues")}
            </Chip>
          )}
        </div>
      )}

      {open === null ? null : (
        <div className="absolute left-1/2 -translate-x-1/2">
          <Segmented
            aria-label="The document's two parts"
            size="sm"
            value={place}
            onChange={onPlace}
            options={[
              { value: "Model", label: "Model" },
              { value: "Run", label: "Run" },
            ]}
          />
        </div>
      )}

      <div className="ml-auto flex items-center gap-1">
        {app.info !== null && !app.info.simulates ? (
          <Chip tone="warning">Stand-in engine: not a simulation</Chip>
        ) : null}
        {open === null ? null : (
          <>
            <IconButton label="Undo" disabled={!app.canUndo} onClick={app.undo}>
              <Undo2 />
            </IconButton>
            <IconButton label="Redo" disabled={!app.canRedo} onClick={app.redo}>
              <Redo2 />
            </IconButton>
          </>
        )}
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
        <Menu
          align="end"
          trigger={
            <IconButton label="File">
              <Ellipsis />
            </IconButton>
          }
          items={[
            {
              label: "New model",
              icon: <FilePlus2 />,
              shortcut: "⌘N",
              onSelect: app.newDocument,
            },
            {
              label: "Open a document",
              icon: <FolderOpen />,
              shortcut: "⌘O",
              onSelect: () => void app.openFile(),
            },
            {
              label: "Continue a checkpoint",
              icon: <History />,
              onSelect: () => void app.openCheckpoint(),
            },
            {
              label: "Open a scene",
              icon: <Image />,
              onSelect: () => void app.openScene(),
              separated: true,
            },
            {
              label: "Open a recording",
              icon: <Film />,
              onSelect: () => void app.openRecording(),
            },
            {
              label: "Save",
              icon: <Save />,
              shortcut: "⌘S",
              onSelect: () => void app.save(),
              disabled: open === null,
              separated: true,
            },
            {
              label: "Save as",
              icon: <SaveAll />,
              shortcut: "⇧⌘S",
              onSelect: () => void app.saveAs(),
              disabled: open === null,
            },
            {
              label:
                app.viewing === null
                  ? "Close the document"
                  : "Close what is open",
              icon: <X />,
              onSelect: () =>
                app.viewing === null
                  ? void app.closeDocument()
                  : app.closeViewing(),
              disabled: open === null && app.viewing === null,
              separated: true,
            },
          ]}
        />
      </div>
    </header>
  );
}

export function App({ platform }: { platform?: Platform }) {
  const host = useMemo(() => platform ?? hostPlatform(), [platform]);
  const app = useController(host);
  const [place, setPlace] = useState<Place>("Run");
  const { notice, openFile, save, saveAs, undo, redo, newDocument } = app;

  useEffect(() => {
    if (notice !== null) {
      toast({ title: notice });
    }
  }, [notice]);

  useEffect(() => {
    const onKey = (event: KeyboardEvent) => {
      if (!(event.metaKey || event.ctrlKey)) {
        return;
      }
      // A field being typed in keeps its own undo.
      const typing =
        (event.target as HTMLElement).closest("input, textarea") !== null;
      const commands: Record<string, () => void> = {
        o: () => void openFile(),
        n: newDocument,
        s: () => void (event.shiftKey ? saveAs() : save()),
        ...(typing ? {} : { z: event.shiftKey ? redo : undo }),
      };
      const command = commands[event.key.toLowerCase()];
      if (command !== undefined) {
        event.preventDefault();
        command();
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [openFile, save, saveAs, undo, redo, newDocument]);

  return (
    <div className="flex h-full flex-col bg-canvas">
      <TitleBar
        app={app}
        place={place}
        onPlace={setPlace}
        native={host.native}
      />
      <main className="relative min-h-0 flex-1">
        {app.viewing !== null ? (
          <ViewingView app={app} viewing={app.viewing} />
        ) : app.open === null ? (
          <Welcome app={app} />
        ) : place === "Model" ? (
          <ModelView app={app} />
        ) : (
          <RunView app={app} />
        )}
        {app.problem === null ? null : (
          <div className="pointer-events-none absolute inset-x-0 top-3 z-20 flex justify-center px-4">
            <div className="pointer-events-auto w-full max-w-xl rounded-panel bg-raised shadow-popover">
              <Banner
                tone="danger"
                title="That did not work"
                onDismiss={app.dismissProblem}
              >
                {app.problem}
              </Banner>
            </div>
          </div>
        )}
      </main>
    </div>
  );
}
