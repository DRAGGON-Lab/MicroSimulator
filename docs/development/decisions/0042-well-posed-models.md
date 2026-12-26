# ADR 0042: well-posedness is proved about the Model type

- Status: proposed
- Date: 2026-12-23

## Context

A simulation is worth trusting when the model behind it has an answer for the simulation to approach. Some documents that the format allows describe no such model. A species whose rate of production is the square of its own level reaches infinity in finite time. A rate that is one below a threshold and minus one above it has no solution once the level arrives at the threshold, and a run of it flickers there at a pace set by the time step. A strain that changed on contact with a stated probability per step would change about twice as often when the step is halved, so that shortening the step approaches nothing. In each case the engine returns numbers, and nothing in them shows that they belong to the step and not to the model.

The user is the wrong person to find this out. Whether a set of rate laws can run away, or a switch can stall, is a question about the whole document, and halving the step to see whether a result settles is evidence only for the run that was tried.

The Lean library ([ADR 0039](0039-lean-mathematics.md)) can settle the question for a class of models at once, if the class is one that a program can recognize. That asks something of the format as well as of the proofs. A condition such as "the rates are Lipschitz and grow at most linearly" is a fine hypothesis for a theorem and useless to someone who holds a document.

## Decision

**The proof is about the Model type.** The Lean library holds a type of Model documents, a check that a computer can carry out on one, and a theorem that every document the check accepts describes a well-posed model. The aim is a check that refuses a document only for a reason in its mathematics.

**A model that validates is well posed.** The engine applies the conditions of the check wherever it validates a model, so a document that passes describes a well-posed one. Lean proves that the conditions suffice, and the engine enforces them in C++, as it does every other rule of the [format](../../../spec/v1alpha1/model.md). Nobody needs Lean to use MicroSimulator. The same validation runs for the command line, the libraries in every language, and the desktop app, which names each condition that a model breaks and the member that breaks it.

**Well posed means three things.** From every start, and for almost every sequence of random draws, there is exactly one history of the model up to any time, with finitely many events in it. The state at any time then has one probability distribution. And with the same draws, a small enough change to the start makes a small change to the state at a given time. The third holds wherever a history crosses the thresholds of its events cleanly. It cannot hold for a cell that comes exactly to the length it divides at and stalls there, because the least change decides whether it divides, and no rule on documents removes that case. Nor can it hold where two events fall at one instant and one would prevent the other, as when a cell dies of a signal just as the cell that releases it dies. Events that fall together and do not disturb each other, like the divisions of two sisters that grow alike, are crossed cleanly.

**The promise is about the model and not the numbers.** That a run approaches the model as its step shortens is a separate theorem. A run that needs more memory, iterations, or molecules than the engine allows stops with an error.

The check asks for the following. The first six concern the expressions of a document, and the check finds them by working out, for every subexpression, the range it can take and how fast it can grow.

**A rate varies continuously.** `growth`, `expression`, `exchange`, `degradation`, `swimming`, `tumbling`, `shedding`, and `propensity` compare only things that stay constant between events and have separate values: a count, another property, or a strain. A radius is constant too, but two founders can differ in it by as little as one likes, so a rate does not switch on it. A rate that depends on whether a plasmid is present is therefore accepted, and one that switches at a nutrient level is not. A Hill function states a switch of any steepness, and a change of strain on a condition states a switch that a cell makes once. A divisor stays above a positive constant, a logarithm's argument does too, and a power below one is not taken of something that can reach zero.

**A level never becomes negative.** The rate of a species is not negative where its level is zero, and no starting level or inherited factor is. The levels that a document states for its media are not negative either.

**A cell takes up only what is there.** An `exchange` is not negative where its signal is zero. Uptake that follows growth by a yield satisfies this when growth stops without the nutrient, and constant uptake does not. A `degradation` is not negative. The same holds from place to place: the amount a cell takes is spread over its surroundings in proportion to what each place holds, because an amount spread by distance alone would drive an empty place beside a full one below zero.

**Nothing runs away.** The rate of a quantity is bounded by products of quantities that do not depend on it, times at most one that does. The check draws an arrow to each species, signal, count, and to the cells' size from everything its production grows with. Quantities that lie on a common loop may appear together only to the first power in total. The size of the colony is an arrow to every signal that cells release, because twice the cells release twice as much. Growth in proportion to a signal, without a limit, therefore runs away when the cells release that signal, although each of them releases a constant amount. Division is an arrow as well: where daughters may inherit more of a species than their parent held, the species is produced at the rate of growth times its level, because a line of cells divides as often as it grows. A cell that grows in proportion to such a species has daughters that divide sooner than it did, and infinitely many divisions fall in a finite time. A cell's place grows with the colony, because a daughter lies farther out than its parent. Growth that rises with the place without a limit makes the edge of a colony divide ever faster, so it is refused, and growth that a place changes between limits passes. Growth may be in proportion to a count of molecules, and that count be made in proportion to another, as proteins are from messages, where the first in the row is made at a bounded rate. The length at which a cell divides may be read where its draws have bounds. Growth in proportion to the length of the cell passes where every strain that grows draws such a length, because no cell then outgrows some number. Hill functions grow with nothing, so gene circuits with feedback pass, as do linear loss, passive exchange, and an enzyme that acts on a signal. Loss is not limited.

**Growth is not negative.** A cell cannot then shorten to nothing. Starvation is stated by `death`, or by growth that falls to zero.

**An assigned species does not depend on itself.** An assignment that reads its own species, directly or through others, counts steps. A rate that reads an assigned species reads the expression it is assigned, which then meets the conditions of a rate.

**A condition is built from comparisons,** and `Equal` compares only things that are constant between events. An event happens on reaching the boundary that a comparison states, so `Less` and `LessEqual` describe the same model.

**Changes of strain on a condition form no loop that a cell can go around at one instant.** Two strains whose conditions each lead to the other can change forever at one instant if both can hold at once. A switch that turns on above one level of a species and off below a lower one cannot do so, because the level has to travel from the one to the other and changes at a bounded rate. If the two levels were the same, the least change of the level there would bring any number of changes. So along every loop one condition must put a level above a number and another must put it below a lesser one. A level is a species, a property, a signal, the place, the biomass, or the length of the cell, or a weighted sum of these. The length yields to the load, but the load in a colony of bounded size is bounded, and so is the speed at which it shortens a cell. A loop that also passes through a change at a rate is accepted, because that rate is bounded. Division needs no such rule: it conserves a cell's length plus the diameter of its caps and happens only to a cell that has room for two more caps, so a colony that has grown by a bounded amount has divided a bounded number of times.

**A change of strain on contact happens at a rate that fades with the gap.** A transition states `rate`, per unit time and per neighbor, and `reach`. A neighbor that touches the cell changes it at the full rate, and one across a gap `g` at the share `1 - g / reach` of it, down to nothing. Cells at rest against each other sit at a gap of zero, so a rate that switched on there would depend on the least change of their places. The machinery that acts between touching cells also reaches past their surfaces, from tens of nanometers to micrometers, and the model states how far. With the rates of a cell's neighbors adding up to `R`, it changes within a step `dt` with the probability `1 - exp(-R dt)`.

**A held lineage is attached at one place.** A fixed founder of a strain that `anchors` is attached at a place drawn evenly over its length, and the daughter on that place's side of a split stays. A founder attached at its middle would divide right there, and nothing in the model would say which daughter stays.

**The chance to shed into a wall fades.** A place drawn for a particle of matrix that overlaps a wall is kept with a chance that falls from one, where the particle just touches the wall, to zero, where its center reaches it. If a place counted as free up to the point where the center crosses the wall, a cell held with its center in the wall's surface would shed freely or not at all by the least change of its place.

**The pull of cells that hold on fades with the gap.** Two cells pull at each other with the force their strains state for as long as their contact's spring stretches under it. Any farther apart the pull falls in a straight line, to nothing at a gap of 0.1. If the full pull ended at that gap at once, the least change of a cell's place would decide whether it stays or leaves.

**A signal diffuses.** `diffusion` is stated and positive. A medium that is mixed so well, or diffuses so slowly, that its diffusion does not matter still has a value for it. `diffusionInside` is positive too, because cells that fill the space around them and let nothing through would stop diffusion altogether.

**A reservoir is never overdrawn.** The check compares the most that a reservoir's ports can draw, over the whole of their schedules, with what its feed brings in. Speeds tell how much that is. As much fluid leaves a device as enters it, so either all ports onto the reservoir state their speeds, or all others do. Where every port of the device opens onto one reservoir there are no others, and nothing is drawn. In any other case what a pressure drives depends on the walls and the cells, and the model is not accepted.

**The check is conservative.** Whether a formula can reach infinity is not decidable in general, so the check refuses some models that are harmless. A model that the theorem does not reach is refused as well, since accepting it would be a guess.

**The check is written twice and held to one answer.** The theorem is about the check in Lean, and users meet the one in [`well_posed.cpp`](../../../cpp/core/well_posed.cpp). Both read the numbers of a document as exact fractions, so rounding decides nothing, and both give their reasons in the same words. The library writes its verdicts on the example models, and on small models that each break or barely meet one condition, to [`verdicts.txt`](../../../lean/MicroSimulatorTest/verdicts.txt), and a test of the engine compares its own answers with them. Where the arithmetic of a model grows beyond what the engine sets aside for it, the engine refuses the model. The engine's check is not itself proved correct: what stands behind it is this comparison and its likeness to the Lean text.

**What is not yet proved is said to be so.** [Well-posedness](../well-posedness.md) lists every feature of a model as refused, proved, or to prove.

## Consequences

- The check accepts every example model of the format, and every model that the desktop app offers to start from.
- `diffusion` has no default, and a document states it for every signal.
- A strain states a `divisionLength` or a `divisionCondition`, not both, since a document with two rules for one event leaves open which holds.
- A change to a condition is made in Lean, where the theorem has to hold for it, and in the engine, and the verdicts are written again.
- A model that the check refuses out of caution has to be restated before it runs. Each such case is a reason to extend the check, and [Well-posedness](../well-posedness.md) lists those that are known.
- The shallow flow of a layout whose depth steps has to have a limit as the lattice is refined, which is why its pressure varies with depth there ([ADR 0022](0022-brinkman-flow.md)).
- A model with continuous noise, such as the Brownian motion of cells, needs a theory that the library does not have, and is not added without it.
- The state of a run that a program edits between steps is the start of a new history.
