// The names a model's rules use: its signals, species, and properties, in
// the order that numbers them. Renaming one here renames it everywhere.

import { rename, type Kind } from "../../document/rename.ts";
import { isReserved } from "../../document/reserved.ts";
import { Field, TextField } from "@microsimulator/ui";
import { Group, Page, useEditor } from "../editor.tsx";

function Names({
  title,
  about,
  kind,
  names,
  empty,
}: {
  title: string;
  about: string;
  kind: Kind;
  names: readonly string[];
  empty: string;
}) {
  const { update } = useEditor();
  return (
    <Group title={title} about={about}>
      {names.length === 0 ? <p className="text-quiet">{empty}</p> : null}
      {names.map((name, index) => (
        <Field
          key={name}
          label={`Channel ${index}`}
          hint={
            kind === "property" && isReserved(name)
              ? "The engine keeps this one. A model may read it and never set it."
              : undefined
          }
        >
          <TextField
            aria-label={`The name of ${kind} ${name}`}
            value={name}
            disabled={kind === "property" && isReserved(name)}
            onCommit={(next) => {
              if (next.trim() !== "") {
                update((model) => rename(model, kind, name, next.trim()));
              }
            }}
          />
        </Field>
      ))}
    </Group>
  );
}

export function ChannelsPage() {
  const { open } = useEditor();
  return (
    <Page
      title="Names"
      about="What the model's rules can read. A name changed here changes everywhere the model uses it: where it is declared, in every formula, and in every reference."
    >
      <Names
        title="Signals"
        about="What the medium carries. Add and remove them under Environment."
        kind="signal"
        names={open.symbols.signals}
        empty="None. The cells sense no signal."
      />
      <Names
        title="Species"
        about="Concentrations inside a cell, which growth dilutes. A species exists as soon as a strain's rules name it."
        kind="species"
        names={open.symbols.species}
        empty="None yet. Write species(name) in a formula, or add one to a strain."
      />
      <Names
        title="Properties"
        about="Numbers a cell carries that only rules change."
        kind="property"
        names={open.symbols.properties}
        empty="None yet."
      />
    </Page>
  );
}
