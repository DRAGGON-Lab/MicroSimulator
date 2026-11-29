// The commands that act on what is open as a file: new, open, save, close.

import {
  Ellipsis,
  FilePlus2,
  Film,
  FolderOpen,
  History,
  Image,
  Save,
  SaveAll,
  X,
} from "lucide-react";

import { IconButton, Menu } from "@microsimulator/ui";
import type { Controller } from "../controller.ts";

export function FileMenu({
  app,
  onHome,
}: {
  app: Controller;
  // Asked for by closing what is open.
  onHome: () => void;
}) {
  const open = app.open;
  return (
    <Menu
      align="end"
      trigger={
        <IconButton label="File">
          <Ellipsis />
        </IconButton>
      }
      items={[
        {
          label: "New model",
          icon: <FilePlus2 />,
          shortcut: "⌘N",
          onSelect: app.newDocument,
        },
        {
          label: "Open a document",
          icon: <FolderOpen />,
          shortcut: "⌘O",
          onSelect: () => void app.openFile(),
        },
        {
          label: "Continue a checkpoint",
          icon: <History />,
          onSelect: () => void app.openCheckpoint(),
        },
        {
          label: "Open a scene",
          icon: <Image />,
          onSelect: () => void app.openScene(),
          separated: true,
        },
        {
          label: "Open a recording",
          icon: <Film />,
          onSelect: () => void app.openRecording(),
        },
        {
          label: "Save",
          icon: <Save />,
          shortcut: "⌘S",
          onSelect: () => void app.save(),
          disabled: open === null,
          separated: true,
        },
        {
          label: "Save as",
          icon: <SaveAll />,
          shortcut: "⇧⌘S",
          onSelect: () => void app.saveAs(),
          disabled: open === null,
        },
        {
          label:
            app.viewing === null ? "Close the document" : "Close what is open",
          icon: <X />,
          onSelect: onHome,
          disabled: open === null && app.viewing === null,
          separated: true,
        },
      ]}
    />
  );
}
