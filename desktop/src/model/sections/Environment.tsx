// The environment: the device the cells live in, the media it carries, and
// what removes cells from it.

import type { documents } from "@microsimulator/model";

import { deviceNames, type DeviceType } from "../../app/format.ts";
import type { Path } from "../../document/document.ts";
import { rename } from "../../document/rename.ts";
import { Field, Select, TextField } from "@microsimulator/ui";
import {
  AddButton,
  Entry,
  FormulaAt,
  freshName,
  Group,
  NamedNumbersAt,
  NumberAt,
  NumbersAt,
  Page,
  SelectAt,
  SwitchAt,
  useEditor,
  useList,
  VectorAt,
} from "../editor.tsx";

const device: Path = ["spec", "environment", "device"];

const faces = (["XLower", "XUpper", "YLower", "YUpper"] as const).map(
  (face) => ({
    value: face,
    label: `${face.charAt(0).toLowerCase()} ${face.slice(1).toLowerCase()}`,
  }),
);
const regions = [
  { value: "Outside", label: "Out of it" },
  { value: "Inside", label: "Inside it" },
] as const;

// What a device is when a person first chooses it.
const fresh: Record<DeviceType, documents.Device> = {
  Substrate: { type: "Substrate" },
  Chamber: { type: "Chamber" },
  Dish: { type: "Dish" },
  Layout: {
    type: "Layout",
    boxes: [{ low: [0, 0, 0], high: [100, 40, 2] }],
    size: [100, 40],
  },
};

const about: Record<DeviceType, string> = {
  Substrate:
    "A floor at z = 0 with open space above. An empty chamber allows free movement in 3D.",
  Chamber:
    "Walls stated one by one, around an optional lattice for signals. Cells go wherever the walls let them.",
  Layout:
    "Fluid drawn as boxes standing on a common floor, such as a window of a chip design.",
  Dish: "A cylinder about the z axis that holds the cells inside it.",
};

function Walls({
  member,
  title,
  noun,
  children,
}: {
  member: string;
  title: string;
  noun: string;
  children: (path: Path) => React.ReactNode;
}) {
  const path: Path = [...device, member];
  const list = useList<object>(path);
  return (
    <Group
      title={title}
      action={<AddButton onClick={() => list.add({})}>Add a {noun}</AddButton>}
    >
      {list.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {list.items.map((_, index) => (
        <Entry
          key={index}
          title={`${noun.charAt(0).toUpperCase()}${noun.slice(1)} ${index + 1}`}
          onRemove={() => list.remove(index)}
        >
          {children([...path, index])}
        </Entry>
      ))}
    </Group>
  );
}

function Keeps({ path }: { path: Path }) {
  return (
    <SelectAt
      path={[...path, "allowedRegion"]}
      label="Keeps cells"
      options={regions}
    />
  );
}

function Chamber() {
  const { open, set } = useEditor();
  const held = open.effective.spec?.environment?.device;
  const lattice = held?.type === "Chamber" && held.lattice !== undefined;
  const ports = held?.type === "Chamber" && (held.ports ?? []).length > 0;
  return (
    <>
      <Group
        title="Signal lattice"
        about="The lattice the signals live on. A chamber that carries signals needs one."
      >
        <Field label="Lattice">
          <Select
            value={lattice ? "yes" : "no"}
            options={[
              { value: "no", label: "None" },
              { value: "yes", label: "A lattice of sites" },
            ]}
            onChange={(next) =>
              set(
                [...device, "lattice"],
                next === "yes" ? { shape: [16, 16, 1] } : undefined,
              )
            }
          />
        </Field>
        {lattice ? (
          <>
            <VectorAt
              path={[...device, "lattice", "shape"]}
              label="Sites"
              integer
              minimum={1}
            />
            <VectorAt path={[...device, "lattice", "origin"]} label="Origin" />
            <VectorAt
              path={[...device, "lattice", "spacing"]}
              label="Spacing"
            />
            <SwitchAt
              path={[...device, "wallsBlockSignals"]}
              label="Boxes and cylinders keep signals out where they keep cells out"
            />
          </>
        ) : null}
      </Group>
      {lattice || ports ? (
        <Ports about="Whole sides of the lattice that media enters and leaves through." />
      ) : null}
      <Walls member="planes" title="Planes" noun="plane">
        {(path) => (
          <>
            <VectorAt path={[...path, "point"]} label="A point on it" />
            <VectorAt
              path={[...path, "inwardNormal"]}
              label="Cells lie toward"
            />
          </>
        )}
      </Walls>
      <Walls member="boxes" title="Boxes" noun="box">
        {(path) => (
          <>
            <VectorAt path={[...path, "center"]} label="Center" />
            <VectorAt path={[...path, "halfExtents"]} label="Half extents" />
            <Keeps path={path} />
          </>
        )}
      </Walls>
      <Walls member="cylinders" title="Cylinders" noun="cylinder">
        {(path) => (
          <>
            <VectorAt path={[...path, "center"]} label="Center" />
            <NumberAt path={[...path, "radius"]} label="Radius" unit="um" />
            <NumberAt
              path={[...path, "halfHeight"]}
              label="Half height"
              unit="um"
            />
            <Keeps path={path} />
          </>
        )}
      </Walls>
      <Walls member="spheres" title="Spheres" noun="sphere">
        {(path) => (
          <>
            <VectorAt path={[...path, "center"]} label="Center" />
            <NumberAt path={[...path, "radius"]} label="Radius" unit="um" />
            <Keeps path={path} />
          </>
        )}
      </Walls>
    </>
  );
}

function Layout() {
  const boxes = useList<{ low: number[]; high: number[] }>([
    ...device,
    "boxes",
  ]);
  return (
    <>
      <Group title="Window">
        <VectorAt
          path={[...device, "size"]}
          label="Size"
          parts={["x", "y"]}
          hint="The window spans 0 to this in x and in y."
        />
        <NumberAt
          path={[...device, "wallThickness"]}
          label="Wall thickness"
          unit="um"
        />
        <SwitchAt
          path={[...device, "resolvedFlow"]}
          label="Solve the resolved Stokes flow through the ports"
        />
      </Group>
      <Group
        title="Fluid"
        about="Boxes of fluid on the floor at z = 0. Where they overlap, the fluid is as high as the tallest."
        action={
          <AddButton
            onClick={() => boxes.add({ low: [0, 0, 0], high: [20, 20, 2] })}
          >
            Add a box
          </AddButton>
        }
      >
        {boxes.items.map((_, index) => (
          <Entry
            key={index}
            title={`Box ${index + 1}`}
            onRemove={() => boxes.remove(index)}
          >
            <VectorAt path={[...device, "boxes", index, "low"]} label="From" />
            <VectorAt path={[...device, "boxes", index, "high"]} label="To" />
          </Entry>
        ))}
      </Group>
      <Ports
        spans
        about="Openings in the window's sides, with spans measured from its corner. Media enters and leaves through them, and the rest of every side is wall."
      />
    </>
  );
}

// The ports of a device, which open part of a side only where the device
// takes spans.
function Ports({ about, spans = false }: { about: string; spans?: boolean }) {
  const { open } = useEditor();
  const ports = useList<documents.Port>([...device, "ports"]);
  return (
    <Group
      title="Ports"
      about={about}
      action={<AddButton onClick={() => ports.add({})}>Add a port</AddButton>}
    >
      {ports.items.length === 0 ? <p className="text-quiet">None.</p> : null}
      {ports.items.map((_, index) => {
        const path: Path = [...device, "ports", index];
        return (
          <Entry
            key={index}
            title={`Port ${index + 1}`}
            onRemove={() => ports.remove(index)}
          >
            <SelectAt path={[...path, "side"]} label="Side" options={faces} />
            {spans ? (
              <>
                <NumberAt
                  path={[...path, "low"]}
                  label="From"
                  unit="um"
                  none="The whole side"
                />
                <NumberAt
                  path={[...path, "high"]}
                  label="To"
                  unit="um"
                  none="The whole side"
                />
              </>
            ) : null}
            <NumberAt
              path={[...path, "speed"]}
              label="Speed"
              none="Holds a pressure"
              hint="The mean speed through the port, positive into the device."
            />
            <NumberAt path={[...path, "pressure"]} label="Pressure" />
            <NamedNumbersAt
              path={[...path, "media"]}
              label="Carries"
              hint="The concentration of a signal just outside the port. One not listed takes its medium's inlet or outlet."
              noun="signal"
              names={open.symbols.signals}
            />
          </Entry>
        );
      })}
    </Group>
  );
}

function Shape({ type }: { type: DeviceType }) {
  switch (type) {
    case "Dish":
      return (
        <Group title="Dimensions">
          <NumberAt path={[...device, "radius"]} label="Radius" unit="um" />
          <NumberAt path={[...device, "height"]} label="Height" unit="um" />
          <VectorAt path={[...device, "center"]} label="Center" />
        </Group>
      );
    case "Layout":
      return <Layout />;
    case "Substrate":
      return null;
    case "Chamber":
      return <Chamber />;
  }
}

function Media() {
  const path: Path = ["spec", "environment", "media"];
  const { update } = useEditor();
  const list = useList<documents.Medium>(path);
  return (
    <Group
      title="Media"
      about="The signals the medium carries. Their order numbers them."
      action={
        <AddButton
          onClick={() =>
            list.add({
              signal: freshName(
                "signal",
                list.items.map((medium) => medium.signal),
              ),
              diffusion: 1,
            })
          }
        >
          Add a signal
        </AddButton>
      }
    >
      {list.items.length === 0 ? (
        <p className="text-quiet">None. The cells sense no signal.</p>
      ) : null}
      {list.items.map((medium, index) => (
        <Entry
          key={index}
          title={medium.signal}
          onRemove={() => list.remove(index)}
        >
          <Field label="Signal">
            <TextField
              value={medium.signal}
              onCommit={(signal) =>
                update((model) =>
                  rename(model, "signal", medium.signal, signal),
                )
              }
            />
          </Field>
          <NumberAt
            path={[...path, index, "diffusion"]}
            label="Diffusion"
            minimum={0}
          />
          <NumberAt
            path={[...path, index, "initial"]}
            label="Starts at"
            hint="The concentration the fluid starts at."
          />
          <NumberAt
            path={[...path, index, "inlet", "initial"]}
            label="Enters at"
            hint="The concentration entering with the media."
          />
          <NumberAt
            path={[...path, index, "outlet"]}
            label="Outlet"
            hint="The concentration held just outside the outlet."
          />
          <NumbersAt
            path={[...path, index, "inlet", "times"]}
            label="Changes at times"
            hint="When the entering concentration changes."
          />
          <NumbersAt
            path={[...path, index, "inlet", "values"]}
            label="To"
            hint="One concentration for each time."
          />
          <SwitchAt
            path={[...path, index, "inlet", "ramp"]}
            label="Ramp from each concentration to the next"
          />
        </Entry>
      ))}
    </Group>
  );
}

export function EnvironmentPage() {
  const { open, set } = useEditor();
  const type = open.effective.spec?.environment?.device?.type ?? "Substrate";
  return (
    <Page
      title="Environment"
      about="Where the cells live, and what the medium around them carries."
    >
      <Group title="Device" about={about[type]}>
        <Field label="Kind">
          <Select<DeviceType>
            value={type}
            options={(Object.keys(deviceNames) as DeviceType[]).map((kind) => ({
              value: kind,
              label: deviceNames[kind],
            }))}
            onChange={(kind) => set(device, fresh[kind] as never)}
          />
        </Field>
      </Group>
      <Shape type={type} />
      <Media />
      <Group title="Removal">
        <FormulaAt
          path={["spec", "environment", "removal"]}
          label="Cells leave when"
          hint="Cells for which this is not zero leave the model, wherever they are."
        />
      </Group>
    </Page>
  );
}
