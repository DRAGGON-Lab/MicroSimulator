// Going back to the library, which asks first when that would lose
// something: edits that are not saved, or a run that is under way.

import { useEffect, useState } from "react";

import { Button, Dialog } from "@microsimulator/ui";
import type { Controller } from "../controller.ts";
import { titleCase } from "../format.ts";

export function useLeaving(app: Controller): {
  // Goes back to the library, or asks whether to.
  goHome: () => void;
  // The question, to be drawn with the window.
  dialog: React.ReactNode;
} {
  const [asking, setAsking] = useState(false);
  // Leaving waits for a save, and stays if nothing was saved.
  const [saving, setSaving] = useState(false);
  const { busy, closeDocument } = app;
  const edited = app.open?.dirty ?? false;
  const underWay = (app.session?.state.completedSteps ?? 0) > 0;

  const leave = () => {
    setAsking(false);
    if (app.viewing === null) {
      void closeDocument();
    } else {
      app.closeViewing();
    }
  };
  const goHome = () => {
    if (app.viewing === null && (edited || underWay)) {
      app.pause();
      setAsking(true);
    } else {
      leave();
    }
  };

  useEffect(() => {
    if (saving && !busy) {
      setSaving(false);
      if (!edited) {
        setAsking(false);
        void closeDocument();
      }
    }
  }, [saving, busy, edited, closeDocument]);

  const title = titleCase(app.open?.effective.spec?.title ?? "Untitled");
  const dialog = (
    <Dialog
      open={asking}
      onOpenChange={setAsking}
      title={`Leave ${title}?`}
      description={
        edited && underWay
          ? "Its changes are not saved, and its run ends where it stands."
          : edited
            ? "Its changes are not saved."
            : "Its run ends where it stands. Save a checkpoint to continue it later."
      }
      actions={
        <>
          <Button variant="ghost" onClick={() => setAsking(false)}>
            Stay
          </Button>
          {edited ? (
            <Button
              onClick={() => {
                setSaving(true);
                void app.save();
              }}
            >
              Save and leave
            </Button>
          ) : null}
          <Button variant="danger" onClick={leave}>
            {edited ? "Leave without saving" : "Leave"}
          </Button>
        </>
      }
    />
  );
  return { goHome, dialog };
}
