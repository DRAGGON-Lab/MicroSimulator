# Well-posedness

[ADR 0042](decisions/0042-well-posed-models.md) sets the aim that every valid model is well posed, by a theorem of the [Lean library](../../lean/README.md). This page says how far that aim is met, member by member of the [model format](../../spec/v1alpha1/model.md).

Each feature has one of three states. A feature is **refused** when the check turns it away, because no theorem could cover it. It is **proved** when the theorem covers it together with everything else that is proved. It is **to prove** when nothing is known of it yet. The engine runs all three alike: the check is part of the library and not of a run.

**Colonies in still fluid and in a channel are proved.** Every document that the check accepts describes a well-posed model ([`Theorem`](../../lean/MicroSimulator/WellPosedness/Theorem.lean)), and the check accepts cells that grow, swim, tumble, push on each other and on walls, hold on to each other, stay joined in chains, run gene networks, play out reactions among a few molecules, exchange signals, change their strain on a condition or on contact, divide, shed particles of matrix, and die. The fluid in a channel carries the cells and the signals, and its speed and what it brings may change in time. It goes around walls that hang from the ceiling, to the floor or to any height above it, so the depth of a device may step. A device may have any number of ports, on any sides and in parts of them, as long as no two touch. The cells may hold the fluid back and push it as they swim, where every port but one states its speed. Between two ports that hold a pressure a flow that answers the cells is not proved, nor are the links that hold a cell to a surface.

To see what is known of one model, evaluate the check on its file. This takes Lean and is no part of a run:

```sh
cd lean
lake exe check_model ../spec/v1alpha1/examples/minimal.model.json
```

The answer is *proved*, *not yet proved* with the features that the theorem does not speak of, or *refused* with the conditions that the model breaks. The [verdicts on the example models](../../lean/MicroSimulatorTest/verdicts.txt) are kept with the library.

A species that a rule holds at a value has no course of its own, so the check and the theorem speak of the document in which that rule stands wherever the species was read ([`Resolved`](../../lean/MicroSimulator/Document/Format/Resolved.lean)).

The library proves that the check reads rules correctly. The range, the growth, and the continuity that it finds for a rule are those of its value ([`Sound`](../../lean/MicroSimulator/Document/Check/Sound.lean)), for the readings of the cells of a document ([`Reads`](../../lean/MicroSimulator/WellPosedness/Equations/Reads.lean)). Quantities that grow no faster than a sound document allows stay bounded on every finite time ([`Bounded`](../../lean/MicroSimulator/Document/Check/Bounded.lean)). The levels and the size of a colony are such quantities, across all its divisions and deaths, and a colony that gains a bounded biomass, and sheds a bounded biomass of matrix, divides and dies boundedly often ([`Count`](../../lean/MicroSimulator/WellPosedness/Boundedness/Count.lean)). Its cells also tumble and react only so often. Each such event comes when its rate has added up to a number that is drawn, and for almost all draws no cell has infinitely many of these numbers with a finite sum ([`Waits`](../../lean/MicroSimulator/Coupling/History/Waits.lean)). Counts of molecules need more than that, since each reaction may add to them and so make the next one faster. How many reactions there are has no bound that holds for all draws. But the numbers drawn for one cell add up in proportion to how many there are, by the law of large numbers, so what the reactions add to a count is at most a multiple of what they add on average and a constant that depends on the draws. That constant is one number for a whole colony, because the cells that descend from its founders by a bounded number of divisions are finitely many ([`Levels`](../../lean/MicroSimulator/WellPosedness/Boundedness/Levels.lean)). The same argument counts the particles of matrix. A particle adds to the size of the colony at once, and a larger colony sheds more, so their number has to be bounded by what the colony has made and not by an assumed size. The time that a cell has waited to shed is handed down its line like the level of a species, and the particles it has shed are at most in proportion to that wait ([`Particles`](../../lean/MicroSimulator/WellPosedness/Boundedness/Particles.lean)). A division deals counts out at random, and neither it nor a reaction leaves a cell with a count that differs from a founder's by anything but a whole number ([`Counts`](../../lean/MicroSimulator/Document/Meaning/Counts.lean)). So whatever a valid document does up to a given time stays below one bound ([`Bounds`](../../lean/MicroSimulator/WellPosedness/Boundedness/Bounds.lean)). Between two events it does something, and one thing only: from every state that its colony can be in, the laws of growth, contact, chemistry, and transport have one solution, for as long as is asked ([`Between`](../../lean/MicroSimulator/WellPosedness/Uniqueness/Between.lean)). Contact is what makes this hard, since a force that jumps as two cells meet can leave them with two motions or with none. The forces of the model have no jumps, neither the push of cells that overlap nor the pull of cells that hold on to each other, which fades with the gap between them ([`PairForce`](../../lean/MicroSimulator/Mechanics/Contact/Force/PairForce.lean)), so the velocity, the turning, and the shortening of each cell are functions of the state that vary at a bounded rate ([`Numbers`](../../lean/MicroSimulator/WellPosedness/Equations/Numbers.lean)). Fluid that flows through ports adds two difficulties. What enters through a port would raise the amount of a signal in the device by more than the check counts, so the amount is counted from the highest level that any port holds, and that count rises only by what the cells release ([`Balance`](../../lean/MicroSimulator/WellPosedness/Boundedness/Balance.lean)). And a schedule may jump, so the level in a port need not be continuous in time. It moves along straight lines except at finitely many times, which is enough for the signals to have one course ([`Ports`](../../lean/MicroSimulator/Document/Meaning/Ports.lean)). Fluid that answers the cells adds a third, since each cell then moves in a flow that all the others shape. The balance of the forces on the fluid has one solution for any cells, and near cells give near flows, so the flow is one more function of the state ([`AnsweringFlow`](../../lean/MicroSimulator/WellPosedness/Equations/AnsweringFlow.lean)). It is no faster than a multiple of what the ports and the cells do to it, and what the cells do is bounded by their biomass ([`Production`](../../lean/MicroSimulator/WellPosedness/Boundedness/Production.lean)). The events of a colony join these solutions to one history for almost all draws ([`History`](../../lean/MicroSimulator/WellPosedness/Uniqueness/History.lean)). A valid document therefore meets the first of the three demands of well-posedness.

It also meets the third, that the outcome depends continuously on the start ([`Dependence`](../../lean/MicroSimulator/WellPosedness/Continuity/Dependence.lean)). This holds for a history that crosses its thresholds cleanly, in which each event has one cause and the cell goes past it. It also asks that no division be on an edge, as one is whose daughter should lie across her parent when the direction drawn for her is the axis of the parent itself. The least turn of the parent then decides which way the daughter lies. A division is also on an edge when the number drawn for a molecule is just the share of the biomass that decides which daughter gets it, and when a held lineage is attached just where its cell splits. Shedding is on an edge when the number drawn for a place is just the chance to keep it, or when the direction drawn lies along the cell's own axis. Cells that divide at one instant from one start divide a moment apart from a near one, perhaps in another order, and the proof shows that the order makes no difference. That needs the event of one cell to leave what is due to another as it was, which only a joint can prevent: if a cell dies at the instant at which its joint is pulled apart, the joint has either let go before the death or is gone with it. A clean history has no such instant. The second demand is that the outcome is a measurable function of the draws, so that it has a distribution. A history is a sequence of steps, each of which depends measurably on the draws and on the state before it ([`Outcome`](../../lean/MicroSimulator/WellPosedness/Measurability/Outcome.lean)).

[`Goal`](../../lean/MicroSimulator/WellPosedness/Goal.lean) states the theorem as a proposition about all documents, [`Valid`](../../lean/MicroSimulator/Document/Check/Valid.lean) is the validation it speaks of, and [`Meaning`](../../lean/MicroSimulator/Document/Meaning/Basic.lean) the model that a document describes. The check accepts only documents whose features have a meaning in Lean. Those are:

- strains with `radius`, `growth`, `swimming`, `tumbling`, `tumblesInPlane`, `expression`, `assignment`, `exchange`, `degradation`, `divisionLength`, `addsLength`, `divisionCondition`, `divisionFraction`, `divisionAxis`, `jitter`, `inheritance`, `reactions`, `partitions`, `shares`, `anchors`, `shedding`, `cohesion`, `jointStrength`, `death`, `transitions`, `initialSpecies`, `initialProperties`, and founders, and the environment's `removal`;
- a `Substrate`, a `Dish`, a `Layout` without `resolvedFlow`, or a `Chamber`, whose walls may block signals, if with `ports` they reach the ceiling and leave a way past them from a port that states a speed, and any number of media with their `inlet` and `outlet`;
- any number of `ports` of a `Chamber` or of such a `Layout`, by pressure or speed, with their `span`, `schedule` and `media`, if no two touch and one holds a pressure;
- `mechanics` with all its members, and `surface.friction`, but no `adhesion`;
- `flowFeedback` with all its members, where `numerics.flow.resolveInterval` is positive, cells push, and every port but one states a speed.

The aim is met when that list is the whole format: every document that can be written is then either covered by the theorem or refused for a reason in its mathematics, such as a species that runs away. The tables below go through the format member by member, since what is left is counted in members and not in the models that happen to exist. Links act through random events, as tumbling, reactions, and shedding do, and can build on their proof. The [roadmap](../../lean/ROADMAP.md#well-posedness) divides the work into packages.

## Strains

| Member | Refused | Proved | To prove |
| --- | --- | --- | --- |
| `growth` | A rate that jumps, is negative, or grows with the cell | Growth that reads signals, species, and place | |
| `expression` | A rate that jumps, runs away, or is negative at a level of zero | Any number of species in cells that grow, with dilution | |
| `exchange` | The same, and uptake of a signal that has run out | Release and uptake spread around a cell | |
| `degradation` | A negative or jumping rate | Loss from the medium where cells are, spread over `averagingRadius` | |
| `assignment` | A species that depends on itself, and a value that jumps | Species held at a value, which any rule may read | |
| `reactions` | A propensity that makes a count run away, jumps, or reads the growth of the step | Counts that jump at random, which any rule may read | Growth that rises in proportion to a count which reactions add to. It is refused, although such a colony stays finite |
| `divisionLength`, `addsLength`, `divisionFraction` | | Division at drawn lengths, into drawn shares | |
| `divisionCondition`, `death` | A condition not built from comparisons, or `Equal` on something that varies | Events on reaching a boundary, and several at one instant | |
| `jitter` | | Daughters turned by drawn angles, which may overlap neighbors | |
| `divisionAxis` | | Along the parent's axis, across it, or any way | |
| `inheritance` | A negative factor | Levels dealt to daughters | |
| `partitions`, `shares` | A property that is dealt out twice | Copies dealt evenly, and molecules by the biomass of the daughters | |
| a founder's `fixed` | | Cells that nothing moves, and their descendants | |
| `anchors` | | One daughter of a held cell let go, by the side of the split on which its lineage is attached | |
| `swimming` | A speed that jumps, or that rises with the place faster than in proportion to it | Thrust along the axis, and its reaction on a fluid that answers the cells | |
| `tumbling`, `tumblesInPlane` | A rate that jumps | Turns at random times, to a direction in space or in the plane | |
| `cohesion` | A force that the spring of a contact does not reach within 0.1, one that both strains state, and any in a model whose cells do not push | A pull that grows as a contact stretches and fades to nothing at a gap of 0.1 | |
| `jointStrength` | Joints in a model whose cells do not push, and in a strain whose cells tumble or divide other than along the axis of their parent | Joints that pull as a spring, pass to the daughters, and let go at a force | |
| `diffusionInside` | Zero | A share of one | Diffusivity that depends on where the cells are |
| `shedding` | A rate that jumps or runs away | Particles at random times and places, whose places are kept beside a wall with a chance that fades | Matrix that sheds in turn, that starts with properties drawn at random, that reactions add molecules to, or whose daughters inherit more of a species than their parent held. All are refused |
| `transitions` by contact | A change to a strain that does not assign a species which the old one does | Changes at random, at a rate that falls with the gap to each neighbor, also where they form a loop | |
| `transitions` by condition | A loop of conditions, and a change to a strain that does not assign a species which the old one does | Changes on reaching a boundary, which daughters inherit | Loops whose conditions cannot hold together, such as a switch that turns on at one level and off at a lower one |
| `initialSpecies`, `initialProperties`, founders | A negative level | Every start that they can give | A distribution over random starts |
| `radius` | | Cells of different radii, and spheres | |

## Environment

| Member | Refused | Proved | To prove |
| --- | --- | --- | --- |
| `Substrate`, and a `Chamber` with no lattice | | Cells in unbounded space or on a floor, with no signals | |
| `planes`, `spheres`, `boxes`, `cylinders` | A round wall around cells no wider than they are | Walls around cells or among them | |
| A `Chamber` with a lattice | | Signals in a box, and around walls inside it that signals do not pass | |
| `wallsBlockSignals` with `ports` | | Fluid that goes around and under walls that hang from the ceiling, between ports that hold pressures ([`exists_isShallow_fluid`](../../lean/MicroSimulator/Document/Meaning/Ports.lean)) or from one that states a speed, which it carries through its open area ([`intake_fluid_of_statesSpeed`](../../lean/MicroSimulator/Document/Meaning/Ports.lean)) | Walls that end below the ceiling, and a port that states a speed where the check finds no way past the walls, as in a gap narrower than the lattice shows |
| `Layout` | A box or a port that cannot be built | Boxes of any heights, written out as the `Chamber` that they draw ([`Layout`](../../lean/MicroSimulator/Document/Format/Layout.lean)) | `resolvedFlow` |
| `Dish` | A radius no wider than a cell | Cells held in a cylinder, and signals in it | |
| `resolvedFlow` | | | Stokes-Brinkman flow |
| Shallow flow | | That it exists, one for the pressures at the ports, around any walls in a gap whose height may step ([`Steady`](../../lean/MicroSimulator/Flow/Shallow/Steady.lean)). What resists it goes by the depth over each place, which is read from the walls ([`Gap`](../../lean/MicroSimulator/Document/Meaning/Gap.lean)). Cells move in any flow of finite energy, since they feel [its mean around them](decisions/0021-flow-drift.md) and not its velocity at a point ([`Felt`](../../lean/MicroSimulator/WellPosedness/Equations/Felt.lean)) | |
| `ports`, by pressure or speed | Two that touch, as whole sides that meet at an edge do, and speeds at every port | Any number of them, each a whole side or a `span` of it ([`Driven`](../../lean/MicroSimulator/Flow/Shallow/Driven.lean)) | |
| A port's `schedule`, a medium's `inlet` | Times that do not rise, and a negative concentration | Values that change along lines or jump | |
| A port that takes its media from the direction of its flow | | Levels that change places as the flow reverses | |
| `diffusion` | Zero | Transport by diffusion and by the flow of a channel | |
| `reservoirs` | A reservoir that can be overdrawn | | Concentrations that answer what the ports carry |
| `surface.friction` | | Friction that rises with the force on a wall | |
| `surface.adhesion` | | | Links that bind and let go at random, at a rate that rises with force |
| `removal` | As for `death` | As for `death` | |

## Mechanics and flow

| Member | Refused | Proved | To prove |
| --- | --- | --- | --- |
| `mechanics.enabled` false | | Growth and chemistry of cells that nothing moves | |
| `contactStiffness`, `wallStiffness` | | A motion under contact with cells, walls, and obstacles | |
| `axialStiffness` | | A length that follows its load | |
| `load` | | Growth that slows under load | |
| `flowFeedback.hindrance`, `maxVolumeFraction` | | Drag that rises with crowding | |
| `flowFeedback.averagingRadius` | | Forces spread over the fluid | |
| `numerics.flow.resolveInterval` zero | | The flow of a channel, which carries the cells | A flow solved once in a device with corners |
| `numerics.flow.resolveInterval` positive | | A shallow flow that answers the cells at every instant, where every port but one states its speed. There is one such flow, and it follows the cells with no jump ([`AnsweringFlow`](../../lean/MicroSimulator/WellPosedness/Equations/AnsweringFlow.lean)) | A flow between two ports that hold a pressure, which the cells may turn around, and with it the media that enter |

The remaining members of `numerics` choose how a model is computed. They belong to the theorem that a run approaches its model as the step and the lattice are refined, which is separate from this page. `flow.resolveInterval`, `flowFeedback.couplingTolerance`, and `degradation.interval` also delay one part of the model behind another. A delay counted in steps vanishes as the step shortens, while a positive `couplingTolerance` leaves an error of its own size.
