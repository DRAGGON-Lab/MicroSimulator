// What a model says about itself: its names, its unit of time, who made it,
// and what it refers to.

import { modelSchema, type documents } from "@microsimulator/model";

import type { Path } from "../../document/document.ts";
import { Field, Select, TextField } from "@microsimulator/ui";
import {
  AddButton,
  Entry,
  Group,
  Page,
  SelectAt,
  TextAt,
  useEditor,
  useList,
} from "../editor.tsx";

type Reference = documents.Reference;
type SubjectType = Reference["subject"]["type"];

const qualifiers = (modelSchema.$defs?.["reference"]?.properties?.["qualifier"]
  ?.enum ?? []) as Reference["qualifier"][];

function Authors() {
  const path: Path = ["spec", "about", "authors"];
  const list = useList<documents.Author>(path);
  return (
    <Group
      title="Authors"
      action={
        <AddButton onClick={() => list.add({ familyName: "Author" })}>
          Add an author
        </AddButton>
      }
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((author, index) => (
        <Entry
          key={index}
          title={[author.givenName, author.familyName]
            .filter(Boolean)
            .join(" ")}
          onRemove={() => list.remove(index)}
        >
          <TextAt path={[...path, index, "givenName"]} label="Given name" />
          <TextAt
            path={[...path, index, "familyName"]}
            label="Family name"
            required
          />
          <TextAt path={[...path, index, "affiliation"]} label="Affiliation" />
          <TextAt
            path={[...path, index, "orcid"]}
            label="ORCID"
            mono
            hint="As its address: https://orcid.org/0000-0002-1825-0097"
          />
        </Entry>
      ))}
    </Group>
  );
}

function References() {
  const { open } = useEditor();
  const list = useList<Reference>(["spec", "references"]);
  const strains = (open.effective.spec?.strains ?? []).map(
    (strain) => strain.name,
  );
  const names: Record<Exclude<SubjectType, "Model">, string[]> = {
    Strain: strains,
    Signal: open.symbols.signals,
    Species: open.symbols.species,
    Property: open.symbols.properties,
  };
  return (
    <Group
      title="References"
      about="Links from the model, or from something it names, to an outside resource such as an ontology term or a taxon. A reference never changes what the model computes."
      action={
        <AddButton
          onClick={() =>
            list.add({
              subject: { type: "Model" },
              qualifier: "bqmodel:isDescribedBy",
              resource: "https://doi.org/",
            })
          }
        >
          Add a reference
        </AddButton>
      }
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((reference, index) => {
        const subject = reference.subject;
        return (
          <Entry
            key={index}
            title={subject.type === "Model" ? "The model" : subject.name}
            onRemove={() => list.remove(index)}
          >
            <Field label="About">
              <div className="flex gap-1.5">
                <Select<SubjectType>
                  aria-label="What the reference is about"
                  value={subject.type}
                  options={(
                    [
                      "Model",
                      "Strain",
                      "Signal",
                      "Species",
                      "Property",
                    ] as const
                  ).map((type) => ({
                    value: type,
                    label:
                      type === "Model"
                        ? "The model"
                        : `A ${type.toLowerCase()}`,
                    disabled: type !== "Model" && names[type].length === 0,
                  }))}
                  onChange={(type) =>
                    list.replace(index, {
                      ...reference,
                      subject:
                        type === "Model"
                          ? { type }
                          : { type, name: names[type][0] ?? "" },
                    })
                  }
                />
                {subject.type === "Model" ? null : (
                  <Select
                    aria-label="Which one"
                    value={subject.name}
                    options={[
                      ...new Set([subject.name, ...names[subject.type]]),
                    ].map((name) => ({ value: name, label: name }))}
                    onChange={(name) =>
                      list.replace(index, {
                        ...reference,
                        subject: { type: subject.type, name },
                      })
                    }
                  />
                )}
              </div>
            </Field>
            <Field label="Relation">
              <Select
                value={reference.qualifier}
                options={qualifiers.map((qualifier) => ({
                  value: qualifier,
                  label: qualifier,
                }))}
                onChange={(qualifier) =>
                  list.replace(index, { ...reference, qualifier })
                }
              />
            </Field>
            <Field
              label="Resource"
              hint="An address; identifiers.org where there is one."
            >
              <TextField
                mono
                value={reference.resource}
                onCommit={(resource) =>
                  list.replace(index, { ...reference, resource })
                }
              />
            </Field>
          </Entry>
        );
      })}
    </Group>
  );
}

export function AboutPage() {
  return (
    <Page title="About" about="What the model is called and who made it.">
      <Group title="Names">
        <TextAt
          path={["spec", "title"]}
          label="Title"
          hint="The model's name for people."
        />
        <TextAt
          path={["metadata", "name"]}
          label="Resource name"
          mono
          required
          hint="Lower-case letters, digits, hyphens and dots. A run names its model by this."
        />
        <TextAt path={["spec", "description"]} label="Description" lines={4} />
      </Group>
      <Group title="Units" about="Lengths are in micrometers.">
        <SelectAt
          path={["spec", "units", "time"]}
          label="One unit of time is"
          hint="Left unstated, the model's time has no physical duration."
          none="Not stated"
          options={[
            { value: "s", label: "A second" },
            { value: "min", label: "A minute" },
            { value: "h", label: "An hour" },
          ]}
        />
      </Group>
      <Authors />
      <Group title="Terms">
        <TextAt
          path={["spec", "about", "license"]}
          label="License"
          mono
          hint="An SPDX identifier, such as CC-BY-4.0."
        />
      </Group>
      <References />
    </Page>
  );
}
