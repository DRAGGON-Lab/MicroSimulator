// The model's mechanics, how the colony resists flow, and its numerics.

import { DivisionOrientation } from "./DivisionOrientation.tsx";
import type { Path } from "../../document/document.ts";
import {
  Group,
  NumberAt,
  Page,
  SelectAt,
  SwitchAt,
  useEditor,
  VectorAt,
} from "../editor.tsx";

const mechanics: Path = ["spec", "mechanics"];
const numerics: Path = ["spec", "numerics"];
const surface: Path = ["spec", "environment", "surface"];

export function MechanicsPage() {
  const { open } = useEditor();
  const enabled = open.effective.spec?.mechanics?.enabled !== false;
  const load = open.effective.spec?.mechanics?.load?.type ?? "None";
  return (
    <Page
      title="Mechanics"
      about="How cells push on each other and on walls while they grow. Loads are forces in piconewtons."
    >
      <Group
        title="Division"
        about="Each daughter draws a turn at placement. A strain can override this rule."
      >
        <DivisionOrientation />
      </Group>
      <Group title="Contact">
        <SwitchAt
          path={[...mechanics, "enabled"]}
          label="Cells push on each other and on walls"
        />
        {enabled ? (
          <>
            <NumberAt
              path={[...surface, "friction"]}
              label="Surface friction"
              hint="Of a wall, floor, or roof on a cell it presses on, per unit of speed, of cell length, and of pressing force. Zero leaves only the fluid's drag."
              minimum={0}
            />
            <NumberAt
              path={[...mechanics, "contactStiffness"]}
              label="Contact stiffness"
              minimum={0}
            />
            <NumberAt
              path={[...mechanics, "wallStiffness"]}
              label="Wall stiffness"
              minimum={0}
            />
          </>
        ) : null}
      </Group>
      {enabled ? (
        <Group
          title="Growth under load"
          about="How a cell's elongation responds to the axial load its contacts put on it."
        >
          <SelectAt
            path={[...mechanics, "load", "type"]}
            label="Response"
            options={[
              {
                value: "None",
                label: "None",
                description: "Load does not slow growth",
              },
              {
                value: "Linear",
                label: "Linear",
                description:
                  "Falls from the free load and stops at the stall load",
              },
              {
                value: "Exponential",
                label: "Exponential",
                description: "Scaled by exp(−sensitivity × load)",
              },
            ]}
          />
          {load === "Linear" ? (
            <>
              <NumberAt
                path={[...mechanics, "load", "freeLoad"]}
                label="Free load"
                minimum={0}
              />
              <NumberAt
                path={[...mechanics, "load", "stallLoad"]}
                label="Stall load"
                minimum={0}
              />
            </>
          ) : null}
          {load === "Exponential" ? (
            <NumberAt
              path={[...mechanics, "load", "sensitivity"]}
              label="Sensitivity"
              minimum={0}
            />
          ) : null}
        </Group>
      ) : null}
      <Group
        title="Flow around the colony"
        about="The flow can be solved again as the colony grows into it, with the force each cell and the fluid exert on each other. Only with mechanics, in a device that media flows through."
      >
        <NumberAt
          path={[...numerics, "flow", "resolveInterval"]}
          label="Solve again every"
          unit="steps"
          integer
          minimum={0}
          hint="Zero leaves the flow as it was first solved."
        />
        <NumberAt
          path={["spec", "flowFeedback", "hindrance"]}
          label="Crowding"
          hint="How much the cells around a cell raise the fluid's drag on it. Zero leaves crowding out."
          minimum={0}
        />
        <NumberAt
          path={["spec", "flowFeedback", "maxVolumeFraction"]}
          label="Volume fraction cap"
          minimum={0}
          maximum={1}
        />
        <NumberAt
          path={["spec", "flowFeedback", "averagingRadius"]}
          label="Averaging radius"
          unit="um"
        />
        <NumberAt
          path={["spec", "flowFeedback", "couplingTolerance"]}
          label="Solve again after a change of"
          hint="A share of what the cells exert on the fluid. Zero solves only at the interval."
          minimum={0}
        />
      </Group>
    </Page>
  );
}

export function NumericsPage() {
  const { open } = useEditor();
  const unit = open.effective.spec?.units?.time;
  const enabled = open.effective.spec?.mechanics?.enabled !== false;
  const counts = { integer: true, minimum: 0 } as const;
  return (
    <Page
      title="Numerics"
      about="The discretization the model is computed with. These settings change what the model predicts, so they are part of the model."
    >
      <Group title="Time">
        <NumberAt
          path={[...numerics, "timeStep"]}
          label="Time step"
          unit={unit}
          minimum={0}
          none="The run gives one"
          hint="The step the model is meant to be advanced by. A run may override it."
        />
      </Group>
      <Group title="Signals">
        <VectorAt
          path={[...numerics, "lattice", "spacing"]}
          label="Lattice spacing"
          hint="Left out, the device sets it."
        />
        <SelectAt
          path={[...numerics, "signals", "integration"]}
          label="Advanced in time by"
          options={[
            { value: "BackwardEuler", label: "Backward Euler" },
            { value: "CrankNicolson", label: "Crank-Nicolson" },
            { value: "ForwardEuler", label: "Forward Euler" },
          ]}
        />
        <SelectAt
          path={[...numerics, "signals", "advection"]}
          label="Advection"
          options={[
            { value: "Upwind", label: "Upwind" },
            { value: "VanLeer", label: "Van Leer" },
          ]}
        />
        <NumberAt
          path={[...numerics, "signals", "solver", "maxIterations"]}
          label="Solver iterations"
          integer
          minimum={1}
        />
        <NumberAt
          path={[...numerics, "signals", "solver", "absoluteTolerance"]}
          label="Absolute tolerance"
          minimum={0}
        />
        <NumberAt
          path={[...numerics, "signals", "solver", "relativeTolerance"]}
          label="Relative tolerance"
          minimum={0}
        />
      </Group>
      {enabled ? (
        <Group title="Contact solve">
          <NumberAt
            path={[...numerics, "contact", "overlapTolerance"]}
            label="Overlap tolerance"
          />
          <NumberAt
            path={[...numerics, "contact", "candidateMargin"]}
            label="Candidate margin"
            hint="Pairs and walls closer than this enter the solve."
          />
          <NumberAt
            path={[...numerics, "contact", "maxOverlapRecovery"]}
            label="Overlap recovery"
          />
          <NumberAt
            path={[...numerics, "contact", "maxGrowthFraction"]}
            label="Growth per substep"
            hint="The elongation of one cell end per substep at most, in cell radii."
          />
          <NumberAt
            path={[...numerics, "contact", "maxIterations"]}
            label="Iterations"
            {...counts}
          />
          <NumberAt
            path={[...numerics, "contact", "maxRefinements"]}
            label="Refinements"
            {...counts}
          />
          <NumberAt
            path={[...numerics, "contact", "maxStepHalvings"]}
            label="Step halvings"
            {...counts}
          />
          <NumberAt
            path={[...numerics, "contact", "parallelSineThreshold"]}
            label="Parallel sine threshold"
          />
          <NumberAt
            path={[...numerics, "contact", "contactDegeneracyEpsilon"]}
            label="Contact degeneracy"
          />
          <NumberAt
            path={[...numerics, "contact", "constraintDegeneracyEpsilon"]}
            label="Wall degeneracy"
          />
        </Group>
      ) : null}
      <Group title="Flow solve">
        <NumberAt path={[...numerics, "flow", "tolerance"]} label="Tolerance" />
        <NumberAt
          path={[...numerics, "flow", "maxIterations"]}
          label="Iterations"
          integer
          minimum={1}
        />
        <NumberAt
          path={[...numerics, "flow", "portTolerance"]}
          label="Port tolerance"
          hint="Of the flow through a layout's ports."
        />
      </Group>
      <Group title="Degradation">
        <NumberAt
          path={[...numerics, "degradation", "interval"]}
          label="Refresh every"
          unit="steps"
          integer
          minimum={1}
        />
        <NumberAt
          path={["spec", "degradation", "averagingRadius"]}
          label="Averaging radius"
          unit="um"
        />
      </Group>
    </Page>
  );
}
