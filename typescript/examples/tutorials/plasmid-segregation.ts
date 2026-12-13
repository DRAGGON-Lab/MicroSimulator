// Segregation of two incompatible plasmids held as whole copy numbers.
//
// Every cell holds `copiesPerCell` plasmids in all, some of kind A and the
// rest of kind B. Before a cell divides each copy is duplicated, and the
// copies are dealt at random so that each daughter again holds
// `copiesPerCell`. Chance alone therefore drives lineages toward holding one
// kind only, and a cell that has lost a kind never regains it.

import {
  model,
  property,
  species,
  strain,
  surfaceColonyTurn,
  uniform,
  when,
  type ModelBuilder,
  type Strain,
} from "../../src/index.ts";

export function build(copiesPerCell = 10): ModelBuilder {
  // The copy numbers are cell properties: whole counts that growth does not
  // dilute. The fractions are species, shown for inspection only.
  const a = property("A copies");
  const b = property("B copies");
  const aFraction = species("A fraction");
  const bFraction = species("B fraction");

  const holder = (name: string): Strain =>
    strain(name)
      .withRadius(0.5)
      .grows(1)
      .dividesAt(uniform(3.5, 4.0))
      .partitioning([a, b])
      .reports(aFraction, a.over(copiesPerCell))
      .reports(bFraction, b.over(copiesPerCell));

  // A cell's strain names what it holds, so that the colony's sectors show
  // by strain: both kinds, or one kind only.
  const onlyA = holder("A only");
  const onlyB = holder("B only");
  const firstCount = Math.floor(copiesPerCell / 2);
  const mixed = holder("both plasmids")
    .startingWith(a, firstCount)
    .startingWith(b, copiesPerCell - firstCount)
    .becomes(onlyA, when(b.equals(0)))
    .becomes(onlyB, when(a.equals(0)));
  return model("plasmid segregation")
    .divisionOrientation(surfaceColonyTurn())
    .inoculate(mixed, [{ length: 3.5 }])
    .inoculate(onlyA)
    .inoculate(onlyB);
}
