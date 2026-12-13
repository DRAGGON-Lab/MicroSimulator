// The welcome screen: what a person can open, beside the library of models
// that come with the app.

import { FilePlus2, Film, FolderOpen, Image, History } from "lucide-react";

import { examples, groups, type Example } from "../library/examples.ts";

import { Button, Kbd, ListRow, Wordmark } from "@microsimulator/ui";
import { type Controller } from "./controller.ts";
import { DeviceGlyph } from "./DeviceGlyph.tsx";
import { deviceNames, formatCount } from "./format.ts";

function describe(example: Example): string {
  // A teaching example can introduce its lesson on the first line of About.
  const introduction = example.document.spec?.description?.split("\n", 1)[0];
  if (introduction) return introduction;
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

export function Welcome({ app }: { app: Controller }) {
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
            Simulate microbial colonies in microfluidic devices.
          </h1>
          <p className="mt-4 text-[14px] leading-[1.5] text-muted">
            Every cell is simulated on its own: it grows, divides, pushes on its
            neighbours and is carried by the flow.
          </p>
          {/* Set a size smaller so that it holds to one line of the column. */}
          <p className="mt-5 text-[12px] whitespace-nowrap text-quiet">
            Start with one of the models on the right, or open your own.
          </p>

          <Button
            variant="primary"
            className="mt-3.5 h-10 w-full justify-between px-3.5"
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
