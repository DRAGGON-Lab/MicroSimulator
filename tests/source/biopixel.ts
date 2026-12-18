import {
  cell,
  Expr,
  layout,
  linearLoad,
  min,
  model,
  onContactWith,
  property,
  signal,
  species,
  strain,
  uniform,
  when,
} from "@microsimulator/model";

export function build() {
  const luxi = species("LuxI");
  const recipient = strain("recipient")
    .withRadius(0.45)
    .grows(0.3)
    .dividesAfterAdding(3.5)
    .inheriting([luxi], uniform(0.9, 1.1))
    .becomes(strain("donor"), onContactWith([strain("donor")], 0.02));
  const ahl = signal("AHL");
  const gfp = species("GFP");
  const target = property("target");
  const plasmids = property("plasmids");
  const donor = strain("donor")
    .withRadius(0.45)
    .grows(0.25)
    .expresses(luxi, 1.5)
    .secretes(ahl, Expr.of(0.1).times(luxi))
    .degrades(ahl, 0.05)
    .reports(gfp, min(ahl, 1))
    .dividesWhen(cell.length.atLeast(target), "XYZ")
    .partitioning([plasmids])
    .anchoring()
    .diesWhen(plasmids.lessThan(1))
    .startingWith(luxi, 0)
    .startingWith(plasmids, 8)
    .startingWith(target, uniform(3.2, 3.8))
    .becomes(recipient, when(plasmids.equals(0)));
  const device = layout({
    boxes: [
      { low: [0, 0, 0], high: [100, 300, 10] },
      { low: [100, 100, 0], high: [185, 200, 1.65] },
    ],
    size: [185, 300],
    ports: [{ speed: 20 }, { side: "YUpper" }],
  })
    .withSurface({ friction: 0.002 })
    .carrying(ahl, { diffusion: 100 });
  return model("biopixel-donors")
    .inside(device)
    .inoculate(
      recipient,
      [{ position: [120, 150, 0.8] }, { position: [130, 155, 0.8], fixed: true }],
    )
    .inoculate(donor, [{ position: [140, 145, 0.8], properties: { plasmids: 4 } }])
    .mechanics({ contactStiffness: 5000, load: linearLoad(8, 1) })
    .refreshingDegradationEvery(5, 3);
}
