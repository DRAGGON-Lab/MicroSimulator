// The page of a model that is open: one part of it, as forms.

import { useCallback, useMemo, useState } from "react";

import type { Controller } from "../app/controller.ts";
import type { OpenDocument } from "../document/document.ts";
import { Banner } from "@microsimulator/ui";
import { EditorProvider, type Editor } from "./editor.tsx";
import { issuesOf, shownPart, type Part } from "./parts.ts";
import { AboutPage } from "./sections/About.tsx";
import { ChannelsPage } from "./sections/Channels.tsx";
import { EnvironmentPage } from "./sections/Environment.tsx";
import { MechanicsPage, NumericsPage } from "./sections/Physics.tsx";
import { StrainPage } from "./sections/Strain.tsx";

export function ModelPage({
  app,
  part,
  onPart,
}: {
  app: Controller;
  part: Part;
  // Opens another part, when the one open is removed.
  onPart: (part: Part) => void;
}) {
  const open = app.open as OpenDocument;
  // The issues that a field on the page shows beside itself.
  const [claimed, setClaimed] = useState<ReadonlySet<string>>(new Set());
  const claim = useCallback((at: string) => {
    setClaimed((held) => new Set(held).add(at));
    return () =>
      setClaimed((held) => {
        const next = new Set(held);
        next.delete(at);
        return next;
      });
  }, []);
  const editor = useMemo<Editor>(
    () => ({ open, set: app.set, update: app.update, claim }),
    [open, app.set, app.update, claim],
  );
  const shown = shownPart(open, part);
  const removeStrain = (index: number) => {
    app.update((model) => {
      model.spec?.strains?.splice(index, 1);
    });
    onPart({ kind: "about" });
  };

  // What is wrong with the model as a whole is said on every page, and what
  // is wrong on this page is said at its top unless a field says it.
  const everywhere = open.issues.filter((issue) =>
    /^\$(\.spec\.model)?(\.spec)?$/.test(issue.path),
  );
  const unclaimed = [
    ...new Set([...everywhere, ...issuesOf(open, shown)]),
  ].filter((issue) => !claimed.has(issue.path));

  return (
    <EditorProvider value={editor}>
      <div className="h-full min-h-0 overflow-y-auto text-ink">
        {unclaimed.length === 0 ? null : (
          <div className="mx-auto flex max-w-[46rem] flex-col gap-2 px-10 pt-6">
            {unclaimed.map((issue) => (
              <Banner
                key={`${issue.path} ${issue.message}`}
                tone="danger"
                title={issue.message}
              >
                <span className="font-mono text-[12px]">{issue.path}</span>
              </Banner>
            ))}
          </div>
        )}
        {shown.kind === "about" ? <AboutPage /> : null}
        {shown.kind === "strain" ? (
          <StrainPage
            key={shown.index}
            index={shown.index}
            onRemove={() => removeStrain(shown.index)}
          />
        ) : null}
        {shown.kind === "channels" ? <ChannelsPage /> : null}
        {shown.kind === "environment" ? <EnvironmentPage /> : null}
        {shown.kind === "mechanics" ? <MechanicsPage /> : null}
        {shown.kind === "numerics" ? <NumericsPage /> : null}
      </div>
    </EditorProvider>
  );
}
