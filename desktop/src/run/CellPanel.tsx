// The values of the cell a person has clicked on the stage.

import {
  channelLabel,
  type SceneCell,
  type SceneFrame,
} from "../viewer/scene.ts";

import { formatNumber } from "../app/format.ts";

import { Button, PanelSection, PropertyList } from "@microsimulator/ui";

export function CellPanel({
  cell,
  scene,
  onClear,
}: {
  cell: SceneCell | null;
  scene: SceneFrame | null;
  onClear: () => void;
}) {
  if (cell === null || scene === null) {
    return (
      <p className="px-4 py-5 text-muted">
        Click a cell on the stage to read its values here.
      </p>
    );
  }
  const growth =
    scene.cells[cell.slot]?.id === cell.id ? scene.growth : undefined;
  const loaded = growth?.loadedRates[cell.slot];
  const load = growth?.axialLoads[cell.slot];
  return (
    <>
      <div className="flex items-center justify-between px-4 pt-4">
        <span className="font-display text-[15px] font-semibold">
          Cell {cell.id}
        </span>
        <Button size="sm" variant="ghost" onClick={onClear}>
          Clear
        </Button>
      </div>
      <div className="px-4 pt-3 pb-4">
        <PropertyList
          rows={[
            ["Parent", cell.parentId ?? "A founder"],
            ["Strain", String(cell.cellType)],
            ["Position", cell.position.map(formatNumber).join(", ")],
            ["Direction", cell.direction.map(formatNumber).join(", ")],
            ["Length", formatNumber(cell.length)],
            ["Radius", formatNumber(cell.radius)],
            ["Nominal growth rate", formatNumber(cell.growthRate)],
            ...(loaded !== undefined && load !== undefined
              ? ([
                  ["Growth under load", formatNumber(loaded)],
                  ["Axial load (pN)", formatNumber(load)],
                ] as const)
              : []),
            ["Fixed", cell.fixed ? "Yes" : "No"],
          ]}
        />
      </div>
      {cell.species.length === 0 ? null : (
        <PanelSection title="Species" count={cell.species.length}>
          <PropertyList
            rows={cell.species.map((level, index) => [
              channelLabel(scene, "species", index),
              formatNumber(level),
            ])}
          />
        </PanelSection>
      )}
    </>
  );
}
