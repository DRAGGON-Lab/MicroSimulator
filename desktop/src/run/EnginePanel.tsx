// The run's settings: its time step, when it stops, and the engine that
// runs it.

import { Play, RotateCcw } from "lucide-react";

import { settingsProblems, type Controller } from "../app/controller.ts";

import type { BackendKind } from "../engine/index.ts";
import {
  Button,
  Field,
  NumberField,
  PanelSection,
  Select,
  TextField,
} from "@microsimulator/ui";

export function EnginePanel({ app }: { app: Controller }) {
  const settings = app.settings;
  if (settings === null) {
    return null;
  }
  const problems = settingsProblems(settings);
  const unit = app.open?.effective.spec?.units?.time;
  const backends = (app.info?.backends ?? []).map((backend) => ({
    value: backend.kind,
    label: backend.kind,
    disabled: !backend.available,
    ...(backend.available ? {} : { description: "Not on this machine" }),
  }));
  return (
    <>
      <PanelSection title="Time">
        <Field label="Time step" error={problems.timeStep}>
          <NumberField
            value={settings.timeStep}
            onCommit={(timeStep) => app.changeSettings({ timeStep })}
            minimum={0}
            suffix={unit}
            placeholder="None"
          />
        </Field>
        <Field label="Stop after steps">
          <NumberField
            value={settings.stopSteps}
            onCommit={(stopSteps) => app.changeSettings({ stopSteps })}
            integer
            minimum={0}
            placeholder="Never"
          />
        </Field>
        <Field label="Stop at cells">
          <NumberField
            value={settings.stopCells}
            onCommit={(stopCells) => app.changeSettings({ stopCells })}
            integer
            minimum={1}
            placeholder="Never"
          />
        </Field>
      </PanelSection>
      <PanelSection title="Execution">
        <Field label="Seed" error={problems.seed}>
          <TextField
            value={settings.seed}
            inputMode="numeric"
            onCommit={(seed) => app.changeSettings({ seed })}
          />
        </Field>
        <Field label="Backend">
          <Select<BackendKind>
            value={settings.backend}
            options={backends}
            onChange={(backend) => app.changeSettings({ backend })}
          />
        </Field>
        <Field
          label="Steps per frame"
          hint="Steps the model takes between one drawing and the next."
        >
          <NumberField
            value={settings.stepsPerFrame}
            onCommit={(stepsPerFrame) =>
              app.changeSettings({ stepsPerFrame: stepsPerFrame ?? 1 })
            }
            integer
            minimum={1}
            maximum={1000}
            step={1}
          />
        </Field>
      </PanelSection>
      <div className="p-4">
        <Button
          variant={app.session === null ? "primary" : "subtle"}
          className="w-full"
          loading={app.busy && app.session === null}
          onClick={() => (app.session === null ? app.play() : void app.start())}
        >
          {app.session === null ? (
            <>
              <Play /> Run
            </>
          ) : (
            <>
              <RotateCcw /> Restart with these settings
            </>
          )}
        </Button>
      </div>
    </>
  );
}
