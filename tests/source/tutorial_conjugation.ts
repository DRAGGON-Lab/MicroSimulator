import {
  model,
  normal,
  onContactWith,
  planarTurn,
  strain,
  uniform,
} from "@microsimulator/model";

export function build() {
  const recipient = strain("recipient")
    .withRadius(0.4)
    .grows(1)
    .dividesAfterAdding(normal(1.9, 0.45).atLeast(0.1))
    .becomes(
      strain("transconjugant"),
      onContactWith([strain("donor"), strain("transconjugant")], 0.1),
    );
  const donor = strain("donor")
    .withRadius(0.4)
    .grows(1)
    .dividesAfterAdding(normal(1.9, 0.45).atLeast(0.1));
  const transconjugant = strain("transconjugant")
    .withRadius(0.4)
    .grows(1)
    .dividesAfterAdding(normal(1.9, 0.45).atLeast(0.1));
  return model("conjugation")
    .divisionOrientation(planarTurn(uniform(-0.001, 0.001), [0, 0, 1]))
    .inoculate(recipient, [{ position: [-5, 0, 0], length: 1.9 }])
    .inoculate(donor, [{ position: [5, 0, 0], length: 1.9 }])
    .inoculate(transconjugant);
}
