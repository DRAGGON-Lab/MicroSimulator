// A strain: what a kind of cell does, rule by rule, and the cells of it the
// model starts with.

import type { Expression, documents } from "@microsimulator/model";
import { Trash2 } from "lucide-react";

import type { Path } from "../../document/document.ts";
import { rename } from "../../document/rename.ts";
import { isReserved } from "../../document/reserved.ts";
import {
  Button,
  Checkbox,
  Field,
  Segmented,
  Select,
  TextField,
} from "@microsimulator/ui";
import {
  AddButton,
  DistributionAt,
  DistributionField,
  Entry,
  FormulaAt,
  FormulaField,
  freshName,
  Group,
  NamedNumbersAt,
  NumberAt,
  Page,
  SelectAt,
  SwitchAt,
  useEditor,
  useList,
  useMember,
  VectorAt,
} from "../editor.tsx";

type Strain = documents.Strain;
type Named<Value> = { name: string; value: Value };
type DivisionMode = "none" | "length" | "added" | "condition";

function Division({ path, strain }: { path: Path; strain: Strain }) {
  const { update } = useEditor();
  const mode: DivisionMode =
    strain.divisionLength !== undefined
      ? strain.addsLength === true
        ? "added"
        : "length"
      : strain.divisionCondition !== undefined
        ? "condition"
        : "none";
  const change = (next: DivisionMode) =>
    update((model) => {
      const held = model.spec?.strains?.[path.at(-1) as number];
      if (held === undefined) {
        return;
      }
      delete held.addsLength;
      if (next === "length" || next === "added") {
        held.divisionLength ??= { type: "Uniform", lower: 3.2, upper: 3.8 };
        delete held.divisionCondition;
        if (next === "added") {
          held.addsLength = true;
        }
      } else {
        delete held.divisionLength;
        if (next === "condition") {
          held.divisionCondition ??= {
            op: "GreaterEqual",
            args: [{ cell: "Length" }, 4],
          };
        } else {
          delete held.divisionCondition;
        }
      }
    });
  return (
    <Group
      title="Division"
      about="A cell divides into two daughters, equal unless the model states a division fraction."
    >
      <Field label="Divides">
        <Select<DivisionMode>
          value={mode}
          onChange={change}
          options={[
            { value: "none", label: "Never" },
            {
              value: "length",
              label: "At a length",
              description: "Drawn afresh for every cell",
            },
            {
              value: "added",
              label: "After adding a length",
              description: "What the cell grows by after its birth",
            },
            { value: "condition", label: "When a condition holds" },
          ]}
        />
      </Field>
      {mode === "length" || mode === "added" ? (
        <DistributionAt
          path={[...path, "divisionLength"]}
          label={mode === "added" ? "Added length" : "Length"}
          unit="um"
        />
      ) : null}
      {mode === "condition" ? (
        <FormulaAt
          path={[...path, "divisionCondition"]}
          label="Divides when"
          hint="The cell divides when this is not zero."
          optional={false}
        />
      ) : null}
      {mode === "none" ? null : (
        <>
          <SelectAt
            path={[...path, "jitter"]}
            label="Daughters turn"
            hint="The small random turn a daughter's axis takes."
            options={[
              { value: "None", label: "Not at all" },
              { value: "XY", label: "In the x/y plane" },
              { value: "XYZ", label: "In all three directions" },
            ]}
          />
          <SelectAt
            path={[...path, "divisionAxis"]}
            label="Daughters point"
            hint="The way a daughter's axis points, before the small turn."
            options={[
              { value: "Same", label: "Along the parent" },
              { value: "Across", label: "Across the parent" },
              { value: "Any", label: "Any way" },
            ]}
          />
          <SwitchAt
            path={[...path, "anchors"]}
            label="A fixed cell keeps one daughter fixed, where its lineage began"
          />
        </>
      )}
    </Group>
  );
}

// A list of names, each with a formula.
function Rules({
  path,
  title,
  about,
  noun,
  names,
  add,
}: {
  path: Path;
  title: string;
  about: string;
  // What a name is the name of, as in "species".
  noun: string;
  // The names to choose from, or undefined when a name is typed.
  names?: readonly string[];
  add: string;
}) {
  const list = useList<Named<Expression>>(path);
  const taken = list.items.map((item) => item.name);
  const free = names?.filter((name) => !taken.includes(name));
  return (
    <Group
      title={title}
      about={about}
      action={
        <AddButton
          onClick={() =>
            list.add({
              name: free?.[0] ?? freshName(noun, taken),
              value: 0,
            })
          }
        >
          {add}
        </AddButton>
      }
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((item, index) => (
        <div key={index} className="flex items-start gap-2">
          <div className="w-44 shrink-0">
            {names === undefined ? (
              <TextField
                aria-label={`The ${noun} of rule ${index + 1}`}
                value={item.name}
                onCommit={(name) => list.replace(index, { ...item, name })}
              />
            ) : (
              <Select
                aria-label={`The ${noun} of rule ${index + 1}`}
                value={item.name}
                options={[...new Set([item.name, ...names])].map((name) => ({
                  value: name,
                  label: name,
                  disabled: name !== item.name && taken.includes(name),
                }))}
                onChange={(name) => list.replace(index, { ...item, name })}
              />
            )}
          </div>
          <div className="min-w-0 flex-1">
            <FormulaInline
              label={`${title}: ${item.name}`}
              value={item.value}
              onCommit={(value) =>
                value !== undefined && list.replace(index, { ...item, value })
              }
            />
          </div>
          <Button
            size="sm"
            variant="ghost"
            aria-label={`Remove the rule for ${item.name}`}
            onClick={() => list.remove(index)}
          >
            <Trash2 />
          </Button>
        </div>
      ))}
    </Group>
  );
}

// A formula with no label of its own beside it, for a row of a list.
function FormulaInline({
  label,
  value,
  onCommit,
}: {
  label: string;
  value: Expression;
  onCommit: (value: Expression | undefined) => void;
}) {
  return (
    <div className="[&_label]:sr-only">
      <FormulaField
        label={label}
        value={value}
        onCommit={onCommit}
        optional={false}
      />
    </div>
  );
}

// A list of names, each with a distribution.
function Draws({
  path,
  title,
  about,
  noun,
  add,
  initial,
}: {
  path: Path;
  title: string;
  about: string;
  noun: string;
  add: string;
  initial: documents.Distribution;
}) {
  const list = useList<Named<documents.Distribution>>(path);
  return (
    <Group
      title={title}
      about={about}
      action={
        <AddButton
          onClick={() =>
            list.add({
              name: freshName(
                noun,
                list.items.map((item) => item.name),
              ),
              value: initial,
            })
          }
        >
          {add}
        </AddButton>
      }
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((item, index) => (
        <Entry
          key={index}
          title={item.name}
          onRemove={() => list.remove(index)}
        >
          <Field label="Name">
            <TextField
              value={item.name}
              onCommit={(name) => list.replace(index, { ...item, name })}
            />
          </Field>
          <DistributionField
            label="Value"
            value={item.value}
            onCommit={(value) =>
              value !== undefined && list.replace(index, { ...item, value })
            }
          />
        </Entry>
      ))}
    </Group>
  );
}

function Transitions({ path, strains }: { path: Path; strains: string[] }) {
  const list = useList<documents.Transition>(path);
  return (
    <Group
      title="Becoming another strain"
      about="A cell of this strain becomes a cell of another on contact with certain neighbors, or when a condition holds."
      action={
        <AddButton
          onClick={() => list.add({ target: strains[0] ?? "", condition: 0 })}
        >
          Add a change
        </AddButton>
      }
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((item, index) => {
        const onContact = item.condition === undefined;
        const neighbors = item.neighbors ?? [];
        return (
          <Entry
            key={index}
            title={`Becomes ${item.target}`}
            onRemove={() => list.remove(index)}
          >
            <Field label="Becomes">
              <Select
                value={item.target}
                options={[...new Set([item.target, ...strains])].map(
                  (name) => ({
                    value: name,
                    label: name,
                  }),
                )}
                onChange={(target) => list.replace(index, { ...item, target })}
              />
            </Field>
            <Field label="Trigger">
              <Segmented<"contact" | "condition">
                aria-label="What triggers the change"
                size="sm"
                value={onContact ? "contact" : "condition"}
                options={[
                  { value: "contact", label: "On contact" },
                  { value: "condition", label: "On a condition" },
                ]}
                onChange={(trigger) =>
                  list.replace(
                    index,
                    trigger === "contact"
                      ? {
                          target: item.target,
                          neighbors: strains.slice(0, 1),
                          rate: 1,
                        }
                      : { target: item.target, condition: 0 },
                  )
                }
              />
            </Field>
            {onContact ? (
              <>
                <Field
                  label="With cells of"
                  hint="Each neighbor of a listed strain can change the cell, at the rate below where the two touch."
                >
                  <div className="flex flex-col gap-1.5">
                    {strains.map((name) => (
                      <Checkbox
                        key={name}
                        label={name}
                        checked={neighbors.includes(name)}
                        onChange={(checked) =>
                          list.replace(index, {
                            ...item,
                            neighbors: checked
                              ? [...neighbors, name]
                              : neighbors.filter((other) => other !== name),
                          })
                        }
                      />
                    ))}
                  </div>
                </Field>
                <NumberAt
                  path={[...path, index, "rate"]}
                  label="Rate on contact"
                  hint="Per unit time and neighbor. It falls in proportion to the gap between the cells."
                  minimum={0}
                />
                <NumberAt
                  path={[...path, index, "reach"]}
                  label="Reach"
                  hint="The gap at which a neighbor no longer changes the cell."
                />
              </>
            ) : (
              <FormulaField
                label="When"
                value={item.condition}
                optional={false}
                onCommit={(condition) =>
                  condition !== undefined &&
                  list.replace(index, { target: item.target, condition })
                }
              />
            )}
          </Entry>
        );
      })}
    </Group>
  );
}

function Founders({ path }: { path: Path }) {
  const { open } = useEditor();
  const list = useList<documents.Founder>(path);
  return (
    <Group
      title="Founders"
      about="The cells of this strain the model starts with."
      action={<AddButton onClick={() => list.add({})}>Add a founder</AddButton>}
    >
      {list.items.length === 0 ? (
        <p className="text-quiet">
          None. A strain with no founders appears only when cells become it.
        </p>
      ) : null}
      {list.items.map((_, index) => (
        <Entry
          key={index}
          title={`Founder ${index + 1}`}
          onRemove={() => list.remove(index)}
        >
          <VectorAt path={[...path, index, "position"]} label="Position" />
          <VectorAt path={[...path, index, "direction"]} label="Direction" />
          <NumberAt
            path={[...path, index, "length"]}
            label="Length"
            unit="um"
            minimum={0}
          />
          <NumberAt
            path={[...path, index, "radius"]}
            label="Radius"
            unit="um"
            none="The strain's"
          />
          <SwitchAt
            path={[...path, index, "fixed"]}
            label="Fixed in place: it grows, and mechanics do not move it"
          />
          <NamedNumbersAt
            path={[...path, index, "species"]}
            label="Starts with"
            hint="Levels of species, in place of the strain's."
            noun="species"
            names={open.symbols.species}
          />
          <NamedNumbersAt
            path={[...path, index, "properties"]}
            label="Carries"
            hint="Values of properties, in place of the strain's."
            noun="property"
            names={open.symbols.properties.filter((name) => !isReserved(name))}
          />
        </Entry>
      ))}
    </Group>
  );
}

// Reactions that change the molecules a cell holds in whole numbers.
function Reactions({ path }: { path: Path }) {
  const { open } = useEditor();
  const list = useList<documents.Reaction>(path);
  const names = open.symbols.properties.filter((name) => !isReserved(name));
  return (
    <Group
      title="Reactions"
      about="Each happens at random, one occurrence at a time, among molecules that the cell holds in whole numbers."
      action={
        <AddButton
          onClick={() =>
            list.add({
              changes: [{ name: names[0] ?? "molecules", value: 1 }],
              propensity: 0,
            })
          }
        >
          Add a reaction
        </AddButton>
      }
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((reaction, index) => (
        <Entry
          key={index}
          title={`Reaction ${index + 1}`}
          onRemove={() => list.remove(index)}
        >
          <NamedNumbersAt
            path={[...path, index, "changes"]}
            label="Adds"
            hint="What one occurrence adds to each count, in whole numbers. One that would take a count below zero does not happen."
            noun="property"
            names={names}
          />
          <FormulaField
            label="Propensity"
            hint="The probability per unit time that it happens next. Two molecules of one kind meet in n (n - 1) / 2 ways."
            value={reaction.propensity}
            optional={false}
            onCommit={(propensity) =>
              propensity !== undefined &&
              list.replace(index, { ...reaction, propensity })
            }
          />
        </Entry>
      ))}
    </Group>
  );
}

// Properties that count molecules a division deals out.
function Shares({ path }: { path: Path }) {
  const { open } = useEditor();
  const list = useList<string>(path);
  const names = open.symbols.properties.filter((name) => !isReserved(name));
  return (
    <Group
      title="Molecules shared out at division"
      about="Each molecule goes to one of the daughters at random, with the probability of that daughter's share of the biomass."
    >
      {names.length === 0 ? (
        <p className="text-quiet">The model has no property yet.</p>
      ) : null}
      <div className="flex flex-col gap-1.5">
        {names.map((name) => (
          <Checkbox
            key={name}
            label={name}
            checked={list.items.includes(name)}
            onChange={(checked) =>
              checked ? list.add(name) : list.remove(list.items.indexOf(name))
            }
          />
        ))}
      </div>
    </Group>
  );
}

// Groups of properties that count things a cell copies before it divides.
function Partitions({ path }: { path: Path }) {
  const list = useList<string[]>(path);
  return (
    <Group
      title="Things copied before division"
      about="A group holds whole counts of things a cell copies before dividing. Each count is doubled and the copies are dealt at random, so each daughter holds as many in all as its parent did."
      action={
        <AddButton onClick={() => list.add(["copies"])}>Add a group</AddButton>
      }
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((group, index) => (
        <div key={index} className="flex items-start gap-2">
          <div className="min-w-0 flex-1">
            <Field
              label={`Group ${index + 1}`}
              hint="The names of its properties, with commas between them."
            >
              <TextField
                value={group.join(", ")}
                onCommit={(text) => {
                  const names = text
                    .split(",")
                    .map((name) => name.trim())
                    .filter(Boolean);
                  if (names.length === 0) {
                    list.remove(index);
                  } else {
                    list.replace(index, names);
                  }
                }}
              />
            </Field>
          </div>
          <Button
            size="sm"
            variant="ghost"
            aria-label={`Remove group ${index + 1}`}
            onClick={() => list.remove(index)}
          >
            <Trash2 />
          </Button>
        </div>
      ))}
    </Group>
  );
}

export function StrainPage({
  index,
  onRemove,
}: {
  index: number;
  onRemove: () => void;
}) {
  const { open, update } = useEditor();
  const path: Path = ["spec", "strains", index];
  const name = useMember([...path, "name"]);
  const strains =
    open.document.kind === "Model"
      ? (open.document.spec?.strains ?? [])
      : (open.document.spec.model.spec?.strains ?? []);
  const strain = strains[index];
  if (strain === undefined) {
    return null;
  }
  return (
    <Page
      title={strain.name === "" ? "A strain with no name" : strain.name}
      about="A strain is a kind of cell and what it does."
      actions={
        <Button variant="danger" size="sm" onClick={onRemove}>
          <Trash2 /> Remove strain
        </Button>
      }
    >
      <Group title="Cell">
        <Field label="Name" error={name.error}>
          <TextField
            value={strain.name}
            onCommit={(name) =>
              update((model) => rename(model, "strain", strain.name, name))
            }
          />
        </Field>
        <NumberAt
          path={[...path, "radius"]}
          label="Radius"
          unit="um"
          hint="Of a founder that states none."
        />
        <FormulaAt
          path={[...path, "growth"]}
          label="Growth"
          hint="How fast a cell's biomass grows, per unit time, as a fraction of itself."
        />
      </Group>
      <Group title="Swimming">
        <FormulaAt
          path={[...path, "swimming"]}
          label="Speed"
          hint="How fast a cell swims along its axis where nothing is in its way, in um per unit time."
        />
        <FormulaAt
          path={[...path, "tumbling"]}
          label="Tumbles at"
          hint="How often, per unit time, a cell turns to a new direction."
        />
        <SwitchAt
          path={[...path, "tumblesInPlane"]}
          label="New directions lie in the x/y plane"
        />
      </Group>
      <Division path={path} strain={strain} />
      <Rules
        path={[...path, "expression"]}
        title="Species it makes"
        about="The rate of change of each species inside the cell. Growth dilutes them besides."
        noun="species"
        add="Add a species"
      />
      <Rules
        path={[...path, "exchange"]}
        title="Signals it exchanges"
        about="The amount per unit time a cell adds to a signal in the medium. Uptake is negative."
        noun="signal"
        names={open.symbols.signals}
        add="Add an exchange"
      />
      <Rules
        path={[...path, "degradation"]}
        title="Signals it degrades"
        about="The rate, per unit time and per unit of the signal, at which a cell's biomass removes a signal from the medium."
        noun="signal"
        names={open.symbols.signals}
        add="Add a signal"
      />
      <Rules
        path={[...path, "assignment"]}
        title="Species it holds at a value"
        about="Set after every step, in place of a rate."
        noun="species"
        add="Add a species"
      />
      <Reactions path={[...path, "reactions"]} />
      <Draws
        path={[...path, "initialSpecies"]}
        title="Starting species"
        about="The level of a species in a founder that states none."
        noun="species"
        add="Add a species"
        initial={{ type: "Constant", value: 0 }}
      />
      <Draws
        path={[...path, "initialProperties"]}
        title="Starting properties"
        about="A property is a number each cell carries that only rules change: growth does not dilute it."
        noun="property"
        add="Add a property"
        initial={{ type: "Constant", value: 0 }}
      />
      <Draws
        path={[...path, "inheritance"]}
        title="What daughters inherit"
        about="Each daughter takes the parent's level of a species times a draw."
        noun="species"
        add="Add a species"
        initial={{ type: "Uniform", lower: 0.9, upper: 1.1 }}
      />
      <Partitions path={[...path, "partitions"]} />
      <Shares path={[...path, "shares"]} />
      <Group
        title="Growing in chains"
        about="The daughters of a division stay joined end to end, and the chain bends where the caps of its cells press on each other."
      >
        <NumberAt
          path={[...path, "jointStrength"]}
          label="Pull that parts a joint"
          unit="pN"
          hint="At zero the daughters part as they divide. A chain needs daughters that keep their parent's axis, and no tumbling."
        />
      </Group>
      <Group
        title="Holding on to other cells"
        about="Cells that touch stay together until something pulls them apart harder than this, as the polymers on their surfaces hold them."
      >
        <NamedNumbersAt
          path={[...path, "cohesion"]}
          label="Holds on to"
          hint="The force in pN, for cells of each strain. A strain can hold on to its own kind. State a pair of strains on one of the two."
          noun="strain"
          names={strains.map((other) => other.name)}
        />
      </Group>
      <Group
        title="Slowing diffusion"
        about="A signal has to go around the cells or through them, so it spreads more slowly where they are crowded."
      >
        <NumberAt
          path={[...path, "diffusionInside"]}
          label="Diffusivity inside a cell"
          hint="As a share of that in the medium. At zero no signal enters a cell, and at one the cells slow nothing."
        />
      </Group>
      <Rules
        path={[...path, "shedding"]}
        title="Matrix it sheds"
        about="Round particles that are cells of another strain and start where they touch the cell. The rate is the biomass of matrix per unit time, as a fraction of the cell's own."
        noun="strain"
        names={strains.map((other) => other.name)}
        add="Add a matrix"
      />
      <Group title="Death">
        <FormulaAt
          path={[...path, "death"]}
          label="Dies when"
          hint="The cell leaves the model when this is not zero."
        />
      </Group>
      <Transitions
        path={[...path, "transitions"]}
        strains={strains.map((other) => other.name)}
      />
      <Founders path={[...path, "founders"]} />
    </Page>
  );
}
