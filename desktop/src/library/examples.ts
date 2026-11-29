// The models that come with the app: those of the specification's fixtures
// that the example and tutorial programs declare.

import type { Model } from "@microsimulator/model";

import { titleCase, type DeviceType } from "../app/format.ts";

const sources = import.meta.glob<string>(
  "../../../spec/v1alpha1/examples/{example,tutorial}-*.model.json",
  { query: "?raw", import: "default", eager: true },
);

export interface Example {
  name: string;
  title: string;
  group: "Examples" | "Tutorials";
  device: DeviceType;
  strains: number;
  signals: string[];
  text: string;
}

export const examples: Example[] = Object.entries(sources)
  .map(([path, text]): Example => {
    const name = path.replace(/^.*\/|\.model\.json$/g, "");
    const spec = (JSON.parse(text) as Model).spec ?? {};
    return {
      name,
      title: titleCase(spec.title ?? name),
      group: name.startsWith("tutorial-") ? "Tutorials" : "Examples",
      device: spec.environment?.device?.type ?? "Chamber",
      strains: spec.strains?.length ?? 0,
      signals: (spec.environment?.media ?? []).map((medium) => medium.signal),
      text,
    };
  })
  .sort((first, second) => first.title.localeCompare(second.title));
