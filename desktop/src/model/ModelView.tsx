// The Model view: what the open document's model states.

import type { Model, ModelSpec, Run } from "@microsimulator/model";

import type { OpenDocument } from "../app/controller.ts";
import { formatCount, formatReal } from "../run/format.ts";

function specOf(document: Model | Run): ModelSpec | null {
  if (document.kind === "Model") {
    return document.spec ?? {};
  }
  return document.spec.model?.spec ?? null;
}

function Row({
  label,
  children,
}: {
  label: string;
  children: React.ReactNode;
}) {
  return (
    <div className="grid grid-cols-[9rem_1fr] gap-x-4 border-b border-line py-2">
      <dt className="text-mute">{label}</dt>
      <dd data-selectable>{children}</dd>
    </div>
  );
}

export function ModelView({ open }: { open: OpenDocument }) {
  // The run holds its model with every default written out.
  const spec = specOf(open.run) ?? {};
  const strains = spec.strains ?? [];
  const media = spec.environment?.media ?? [];
  return (
    <div className="h-full overflow-y-auto">
      <div className="mx-auto max-w-3xl px-8 py-7">
        <h1 className="text-[22px] leading-tight font-semibold">
          {spec.title}
        </h1>
        {spec.description === undefined ? null : (
          <p className="mt-2 max-w-[68ch] text-mute" data-selectable>
            {spec.description}
          </p>
        )}

        {open.issues.length === 0 ? null : (
          <ul
            className="mt-5 rounded border border-safranin/40 bg-safranin-soft px-3 py-2"
            aria-label="What stops this model from running"
          >
            {open.issues.map((issue) => (
              <li key={`${issue.path} ${issue.message}`} data-selectable>
                <span className="font-mono text-[12px] text-safranin">
                  {issue.path}
                </span>{" "}
                {issue.message}
              </li>
            ))}
          </ul>
        )}

        <dl className="mt-6">
          <Row label="Resource name">{open.run.spec.model?.metadata?.name}</Row>
          <Row label="Strains">
            {strains.length === 0 ? (
              "None"
            ) : (
              <ul>
                {strains.map((strain) => (
                  <li key={strain.name}>
                    {strain.name},{" "}
                    {formatCount(
                      strain.founders?.length ?? 0,
                      "founder",
                      "founders",
                    )}
                  </li>
                ))}
              </ul>
            )}
          </Row>
          <Row label="Device">{spec.environment?.device?.type}</Row>
          <Row label="Signals">
            {media.length === 0
              ? "None"
              : media.map((medium) => medium.signal).join(", ")}
          </Row>
          <Row label="Mechanics">
            {spec.mechanics?.enabled === false
              ? "Off: cells grow without pushing on anything"
              : "On"}
          </Row>
          <Row label="Time step">
            {spec.numerics?.timeStep === undefined
              ? "None stated; the run gives one"
              : formatReal(spec.numerics.timeStep)}
          </Row>
          <Row label="Time unit">
            {spec.units?.time ?? "No physical duration stated"}
          </Row>
        </dl>
      </div>
    </div>
  );
}
