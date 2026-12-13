import {
  surfaceColonyTurn,
  type documents,
  type Jitter,
} from "@microsimulator/model";
import { Field, Select } from "@microsimulator/ui";

import { DistributionAt, useEditor, VectorAt } from "../editor.tsx";

type Mode = documents.DivisionOrientation["type"] | Jitter | "Inherit";

export function DivisionOrientation({ strainIndex }: { strainIndex?: number }) {
  const { open, update } = useEditor();
  const spec = open.effective.spec;
  const strain =
    strainIndex === undefined ? undefined : spec?.strains?.[strainIndex];
  const rule =
    strainIndex === undefined
      ? spec?.divisionOrientation
      : strain?.divisionOrientation;
  const mode: Mode =
    strain?.jitter ??
    rule?.type ??
    (strainIndex === undefined ? "Exact" : "Inherit");
  const path =
    strainIndex === undefined
      ? ["spec", "divisionOrientation"]
      : ["spec", "strains", strainIndex, "divisionOrientation"];

  const change = (next: Mode) =>
    update((model) => {
      const spec = (model.spec ??= {});
      const strain =
        strainIndex === undefined ? undefined : spec.strains?.[strainIndex];
      if (strainIndex !== undefined && !strain) return;
      const target = strain ?? spec;
      const previous = target.divisionOrientation;
      const angle =
        previous && previous.type !== "Exact" ? previous.angle : undefined;
      delete target.divisionOrientation;
      if (strain) delete strain.jitter;
      switch (next) {
        case "Inherit":
          break;
        case "Exact":
          target.divisionOrientation = { type: "Exact" };
          break;
        case "Planar":
          target.divisionOrientation = angle
            ? { type: "Planar", angle, axis: [0, 0, 1] }
            : surfaceColonyTurn();
          break;
        case "Isotropic":
          target.divisionOrientation = {
            type: "Isotropic",
            angle: angle ?? { type: "Constant", value: 0 },
          };
          break;
        default:
          if (strain) strain.jitter = next;
      }
    });
  return (
    <>
      <Field
        label="Daughter orientation"
        hint={
          mode === "Planar"
            ? "Rotate about the axis below. The initial ±0.001 rad range is a numerical preset."
            : mode === "Isotropic"
              ? "Draw the deviation from the parent axis with a uniform azimuth."
              : undefined
        }
      >
        <Select<Mode>
          value={mode}
          onChange={change}
          options={[
            ...(strainIndex !== undefined
              ? [
                  {
                    value: "Inherit" as const,
                    label:
                      "Use model setting (" +
                      (spec?.divisionOrientation?.type ?? "Exact") +
                      ")",
                  },
                ]
              : []),
            { value: "Exact", label: "Copy parent axis" },
            { value: "Planar", label: "Turn about an axis" },
            { value: "Isotropic", label: "Turn in 3D" },
            ...(strainIndex !== undefined
              ? [
                  { value: "None" as const, label: "No jitter (legacy)" },
                  {
                    value: "XY" as const,
                    label: "XY component jitter (legacy)",
                  },
                  {
                    value: "XYZ" as const,
                    label: "XYZ component jitter (legacy)",
                  },
                ]
              : []),
          ]}
        />
      </Field>
      {mode === "Planar" || mode === "Isotropic" ? (
        <DistributionAt
          path={[...path, "angle"]}
          label="Turn angle"
          unit="rad"
        />
      ) : null}
      {mode === "Planar" ? (
        <VectorAt
          path={[...path, "axis"]}
          label="Rotation axis"
          hint="Use a nonzero vector normal to the plane of rotation."
        />
      ) : null}
    </>
  );
}
