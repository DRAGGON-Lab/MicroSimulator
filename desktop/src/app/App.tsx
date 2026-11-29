// The app: the window's bar and rail around whichever page is open.

import { useEffect, useMemo, useState } from "react";

import { platform as hostPlatform, type Platform } from "../engine/index.ts";

import { ModelView } from "../model/ModelView.tsx";
import { RunView } from "../run/RunView.tsx";
import { ViewingView } from "../run/ViewingView.tsx";
import { Banner, toast } from "../ui/index.ts";
import { useController } from "./controller.ts";

import { Welcome } from "./Welcome.tsx";
import { Rail, type Place } from "./shell/Rail.tsx";
import { useLeaving } from "./shell/LeaveDialog.tsx";
import { TitleBar } from "./shell/TitleBar.tsx";

export function App({ platform }: { platform?: Platform }) {
  const host = useMemo(() => platform ?? hostPlatform(), [platform]);
  const app = useController(host);
  const [place, setPlace] = useState<Place>("Run");
  const { notice, openFile, save, saveAs, undo, redo, newDocument } = app;
  const { goHome, dialog } = useLeaving(app);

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
      <TitleBar app={app} onHome={goHome} />
      {dialog}
      <div className="flex min-h-0 flex-1">
        {app.viewing === null && app.open === null ? null : (
          <Rail
            place={app.open === null ? null : place}
            onPlace={setPlace}
            onHome={goHome}
          />
        )}
        <main className="relative min-h-0 min-w-0 flex-1">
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
    </div>
  );
}
