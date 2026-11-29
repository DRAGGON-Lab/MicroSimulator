// The rail down the window's side: back to the library, and between the
// document's Run and its Model.

import { ChevronLeft, PencilRuler, Play } from "lucide-react";

import { Button, PlaceTabs } from "../../ui/index.ts";

export type Place = "Model" | "Run";

export function Rail({
  place,
  onPlace,
  onHome,
}: {
  // Null when what is open has no Model and Run to go between.
  place: Place | null;
  onPlace: (place: Place) => void;
  onHome: () => void;
}) {
  return (
    <nav
      aria-label="Places"
      className="flex w-[3.75rem] shrink-0 flex-col items-center gap-2.5 border-r border-line bg-surface py-2.5"
    >
      {/* The way back carries no tooltip: beside it there is only the page,
          which a tooltip would cover. */}
      <Button
        variant="ghost"
        aria-label="Library"
        className="size-8 px-0"
        onClick={onHome}
      >
        <ChevronLeft />
      </Button>
      {place === null ? null : (
        <span aria-hidden className="h-px w-6 bg-line" />
      )}
      {place === null ? null : (
        <PlaceTabs<Place>
          aria-label="The document's two parts"
          value={place}
          onChange={onPlace}
          options={[
            { value: "Run", label: "Run", icon: <Play /> },
            { value: "Model", label: "Model", icon: <PencilRuler /> },
          ]}
        />
      )}
    </nav>
  );
}
