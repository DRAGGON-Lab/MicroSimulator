// The shell: the open document's name, the switch between its Model and its
// Run, and the file commands.

import { FolderOpen, History, X } from "lucide-react";
import { useMemo, useState } from "react";

import { platform as hostPlatform, type Platform } from "../engine/index.ts";
import { examples } from "../library/examples.ts";
import { ModelView } from "../model/ModelView.tsx";
import { RunView } from "../run/RunView.tsx";
import { Button } from "../ui/controls.tsx";
import { useController, type Controller } from "./controller.ts";

type Place = "Model" | "Run";

function PlaceSwitch({
  place,
  onChange,
}: {
  place: Place;
  onChange: (place: Place) => void;
}) {
  return (
    <div
      role="tablist"
      aria-label="The document's two parts"
      className="flex rounded border border-line bg-white p-0.5"
    >
      {(["Model", "Run"] as const).map((name) => (
        <button
          key={name}
          type="button"
          role="tab"
          aria-selected={place === name}
          onClick={() => onChange(name)}
          className={`h-6 rounded-sm px-4 font-medium ${
            place === name ? "bg-violet text-white" : "text-mute hover:text-ink"
          }`}
        >
          {name}
        </button>
      ))}
    </div>
  );
}

function Welcome({ app }: { app: Controller }) {
  const groups = ["Examples", "Tutorials"] as const;
  return (
    <div className="h-full overflow-y-auto">
      <div className="mx-auto max-w-3xl px-8 py-10">
        <h1 className="text-[22px] leading-tight font-semibold">
          Open a model to run it
        </h1>
        <p className="mt-2 max-w-[60ch] text-mute">
          A model says what cells do and where they live. A run is one execution
          of it. Start from one of the models below, or open a document or a
          checkpoint of your own.
        </p>
        <div className="mt-4 flex gap-2">
          <Button kind="primary" onClick={() => void app.openFile()}>
            <FolderOpen className="size-3.5" /> Open a document
          </Button>
          <Button onClick={() => void app.openCheckpoint()}>
            <History className="size-3.5" /> Continue a checkpoint
          </Button>
        </div>
        {groups.map((group) => (
          <section key={group} className="mt-8">
            <h2 className="text-[13px] font-semibold">{group}</h2>
            <ul className="mt-2 grid grid-cols-2 gap-x-6 border-t border-line">
              {examples
                .filter((example) => example.group === group)
                .map((example) => (
                  <li key={example.name} className="border-b border-line">
                    <button
                      type="button"
                      className="w-full py-2 text-left hover:text-violet"
                      onClick={() => app.openText(example.text, null)}
                    >
                      {example.title}
                    </button>
                  </li>
                ))}
            </ul>
          </section>
        ))}
      </div>
    </div>
  );
}

export function App({ platform }: { platform?: Platform }) {
  const host = useMemo(() => platform ?? hostPlatform(), [platform]);
  const app = useController(host);
  const [place, setPlace] = useState<Place>("Run");
  const title = app.open?.run.spec.model?.spec?.title;

  return (
    <div className="flex h-full flex-col">
      <header className="flex h-11 shrink-0 items-center gap-3 border-b border-line bg-pane px-3">
        <span className="font-semibold">{title ?? "MicroSimulator"}</span>
        {app.open === null ? null : (
          <>
            <PlaceSwitch place={place} onChange={setPlace} />
            <span className="truncate text-mute">
              {app.open.path ?? "Not saved to a file"}
            </span>
          </>
        )}
        <div className="ml-auto flex items-center gap-2">
          {app.info !== null && !app.info.simulates ? (
            <span className="rounded bg-safranin-soft px-2 py-0.5 text-safranin">
              No engine here: the stage shows a stand-in, not a simulation
            </span>
          ) : null}
          {app.open === null ? null : (
            <>
              <Button onClick={() => void app.openFile()}>Open</Button>
              <Button
                onClick={() => void app.closeDocument()}
                title="Close the document"
              >
                <X className="size-3.5" /> Close
              </Button>
            </>
          )}
        </div>
      </header>

      {app.problem === null ? null : (
        <div
          role="alert"
          className="flex items-start gap-3 border-b border-safranin/40 bg-safranin-soft px-3 py-2"
        >
          <p className="flex-1" data-selectable>
            {app.problem}
          </p>
          <Button onClick={app.dismissProblem}>Dismiss</Button>
        </div>
      )}

      <main className="min-h-0 flex-1">
        {app.open === null ? (
          <Welcome app={app} />
        ) : place === "Model" ? (
          <ModelView open={app.open} />
        ) : (
          <RunView app={app} />
        )}
      </main>
    </div>
  );
}
