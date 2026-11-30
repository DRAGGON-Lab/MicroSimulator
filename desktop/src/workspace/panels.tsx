// The panels a workspace docks: each draws one part of the document from
// what the workspace shares.

import type { IDockviewPanelProps } from "dockview-react";
import {
  CodeXml,
  Cpu,
  Eye,
  MousePointerClick,
  PencilRuler,
  Play,
} from "lucide-react";
import { useEffect, type FunctionComponent, type ReactNode } from "react";

import type { OpenDocument } from "../document/document.ts";
import { CodePanel } from "../model/CodePanel.tsx";
import { ModelPage } from "../model/ModelPage.tsx";
import { partLabel, shownPart } from "../model/parts.ts";
import { CellPanel } from "../run/CellPanel.tsx";
import { DisplayPanel } from "../run/DisplayPanel.tsx";
import { EnginePanel } from "../run/EnginePanel.tsx";
import { StagePane } from "../run/StagePane.tsx";
import { Button, EmptyState, LogoMark } from "@microsimulator/ui";
import { useWorkspace } from "./context.ts";
import type { PanelId } from "./dock.ts";

export const panelIcons: Record<PanelId, ReactNode> = {
  stage: <Play />,
  page: <PencilRuler />,
  code: <CodeXml />,
  floor: null,
  display: <Eye />,
  engine: <Cpu />,
  cell: <MousePointerClick />,
};

// A panel of forms and readouts, which scrolls within its place in the dock.
function Side({ children }: { children: ReactNode }) {
  return (
    <div className="h-full overflow-y-auto bg-surface text-ink">{children}</div>
  );
}

function StagePanel() {
  const { app, select, onLegends, stage } = useWorkspace();
  return (
    <StagePane
      app={app}
      onSelect={select}
      onLegends={onLegends}
      handle={stage}
    />
  );
}

// What the middle shows when its last panel is closed.
function FloorPanel() {
  const { showPanel } = useWorkspace();
  return (
    <EmptyState
      art={<LogoMark size={44} />}
      title="Nothing is open here"
      actions={
        <>
          <Button variant="primary" onClick={() => showPanel("stage")}>
            <Play /> Open the run
          </Button>
          <Button onClick={() => showPanel("page")}>
            <PencilRuler /> Open the model
          </Button>
        </>
      }
    >
      The run and the model open here, as tabs.
    </EmptyState>
  );
}

// The part of the model that is open, under a tab that names it.
function PagePanel({ api }: IDockviewPanelProps) {
  const { app, part, openPart } = useWorkspace();
  const open = app.open as OpenDocument;
  const label = partLabel(open, shownPart(open, part));
  useEffect(() => api.setTitle(label), [api, label]);
  return <ModelPage app={app} part={part} onPart={openPart} />;
}

// The model as code, in each language of the model API.
function CodeDock() {
  const { app } = useWorkspace();
  return <CodePanel app={app} />;
}

function DisplayDock() {
  const { app, legends } = useWorkspace();
  const scene = app.session?.frame.scene ?? null;
  return (
    <Side>
      {scene === null ? (
        <p className="px-4 py-5 text-muted">
          Start the run to choose what the stage shows.
        </p>
      ) : (
        <DisplayPanel
          app={app}
          scene={scene}
          legends={legends}
          flows={app.session?.flows ?? false}
        />
      )}
    </Side>
  );
}

function EngineDock() {
  const { app } = useWorkspace();
  return (
    <Side>
      <EnginePanel app={app} />
    </Side>
  );
}

function CellDock() {
  const { app, cell, stage } = useWorkspace();
  return (
    <Side>
      <CellPanel
        cell={cell}
        scene={app.session?.frame.scene ?? null}
        onClear={() => stage.current?.clearSelection()}
      />
    </Side>
  );
}

export const panels: Record<PanelId, FunctionComponent<IDockviewPanelProps>> = {
  stage: StagePanel,
  page: PagePanel,
  code: CodeDock,
  floor: FloorPanel,
  display: DisplayDock,
  engine: EngineDock,
  cell: CellDock,
};
