import { type documents } from "@microsimulator/model";
import { Field, Select } from "@microsimulator/ui";

import { DistributionAt, useEditor, VectorAt } from "../editor.tsx";

type Mode = documents.DivisionOrientation["type"] | "Inherit";

// The range a turn starts with: that of the rule a model has when it states
// none.
const presetAngle: documents.Distribution = {
  type: "Uniform",
  lower: -0.001,
  upper: 0.001,
};

const labels: Record<documents.DivisionOrientation["type"], string> = {
  Exact: "Copy parent axis",
  Planar: "Turn about an axis",
  Isotropic: "Turn in 3D",
};

export function DivisionOrientation({ strainIndex }: { strainIndex?: number }) {
  const { open, update } = useEditor();
  const spec = open.effective.spec;
  const strain =
    strainIndex === undefined ? undefined : spec?.strains?.[strainIndex];
  const rule =
    strainIndex === undefined
      ? spec?.divisionOrientation
      : strain?.divisionOrientation;
  const modelMode = spec?.divisionOrientation?.type ?? "Planar";
  const mode: Mode =
    rule?.type ?? (strainIndex === undefined ? modelMode : "Inherit");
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
      switch (next) {
        case "Inherit":
          break;
        case "Exact":
          target.divisionOrientation = { type: "Exact" };
          break;
        case "Planar":
          target.divisionOrientation = {
            type: "Planar",
            angle: angle ?? presetAngle,
            axis: [0, 0, 1],
          };
          break;
        case "Isotropic":
          target.divisionOrientation = {
            type: "Isotropic",
            angle: angle ?? presetAngle,
          };
          break;
      }
    });
  return (
    <>
      <Field
        label="Daughter orientation"
        hint={
          mode === "Planar"
            ? "Rotate about the axis below. The initial ±0.001 rad range is a numerical convention that keeps a straight chain from staying straight."
            : mode === "Isotropic"
              ? "Draw the deviation from the parent axis with a uniform azimuth. Daughters can leave the plane of their parent."
              : mode === "Exact"
                ? "A chain of cells along x or y stays perfectly straight."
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
                    label: `Use model setting (${labels[modelMode]})`,
                  },
                ]
              : []),
            { value: "Planar", label: labels.Planar },
            { value: "Isotropic", label: labels.Isotropic },
            { value: "Exact", label: labels.Exact },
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
