import {
  model,
  planarTurn,
  property,
  species,
  strain,
  uniform,
  when,
} from "@microsimulator/model";

export function build() {
  const aFraction = species("A fraction");
  const aCopies = property("A copies");
  const bFraction = species("B fraction");
  const bCopies = property("B copies");
  const bothPlasmids = strain("both plasmids")
    .grows(1)
    .reports(aFraction, aCopies.over(10))
    .reports(bFraction, bCopies.over(10))
    .dividesAt(uniform(3.5, 4))
    .partitioning([aCopies, bCopies])
    .startingWith(aCopies, 5)
    .startingWith(bCopies, 5)
    .becomes(strain("A only"), when(bCopies.equals(0)))
    .becomes(strain("B only"), when(aCopies.equals(0)));
  const aOnly = strain("A only")
    .grows(1)
    .reports(aFraction, aCopies.over(10))
    .reports(bFraction, bCopies.over(10))
    .dividesAt(uniform(3.5, 4))
    .partitioning([aCopies, bCopies]);
  const bOnly = strain("B only")
    .grows(1)
    .reports(aFraction, aCopies.over(10))
    .reports(bFraction, bCopies.over(10))
    .dividesAt(uniform(3.5, 4))
    .partitioning([aCopies, bCopies]);
  return model("plasmid segregation")
    .divisionOrientation(planarTurn(uniform(-0.001, 0.001), [0, 0, 1]))
    .inoculate(bothPlasmids, [{}])
    .inoculate(aOnly)
    .inoculate(bOnly);
}
