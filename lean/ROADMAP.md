# Roadmap

Where the library is going, and the work between it and there, as packages. [README.md](README.md) says where it stands. [CONTRIBUTING.md](CONTRIBUTING.md) says how the work is done and checked.

## The destination

A reader can trust a simulation for stated reasons when three things hold of every part of the model:

1. **Every system has one answer.** The equations solved at each step have exactly one solution, and it keeps what the model conserves and the signs the model requires.
2. **Every solve arrives.** The iteration that looks for that solution converges to it, and the point where it stops is within a stated distance.
3. **Every quantity has worked examples.** The engine's kernels are tested against exact values of the quantities that the theorems are about.

Proofs about the engine's code come after the mathematics they would be stated against, and are described under [Verified kernels](#verified-kernels).

The theorems are about real numbers. Bounds on what floating-point arithmetic does to each quantity come after these three, since the stopping rules of the solves are where rounding decides an answer.

## Packages

A package is a piece of work that one person can take. Within a section the packages stand in the order they matter to trusting a simulation, the first most. Each row says what a package delivers and not its exact statement, which is the first thing to settle.

Sizes are estimates: *small* is a sitting, *medium* a day, *large* several, and *research* may end in a finding instead of a proof.

### Well-posedness

The aim is that every Model document which passes validation describes a well-posed model. [`EveryValidModelIsWellPosed`](MicroSimulator/WellPosedness/Goal.lean) says so, and [`Theorem`](MicroSimulator/WellPosedness/Theorem.lean) proves it for the documents that `Model.validates` accepts. `Model.isCovered` keeps those to the features the library has a meaning for. Their cells grow by any rules that pass, hold any number of species, play out reactions among whole counts of molecules, swim, tumble, push on each other and on walls, hold on to each other and to surfaces, stay joined in chains, exchange any number of signals, divide, change their strain on a condition or on contact, shed particles of matrix, slow what diffuses among them, and die, in fluid that is at rest or flows between ports that do not touch, which may open onto reservoirs. The device may be a chamber or a layout, and its depth may step. The flow may be the shallow one or resolved over the depth. Fluid at rest may have walls in it that signals do not pass, and so may fluid that flows, where the walls hang from the ceiling and the check finds a way past them from a port that states a speed. [ADR 0042](../docs/development/decisions/0042-well-posed-models.md) gives the conditions on a document, and [the status page](../docs/development/well-posedness.md) lists each member that the theorem has yet to reach.

These packages make the theorem tell more about the documents it covers.

| Package | Delivers | Size |
| --- | --- | --- |
| clean-crossings | That thresholds other than the length at which a cell divides are crossed cleanly, from the rate at which what they compare changes, and that almost surely no random event falls together with another event. A cell that is getting longer, or whose wait passes at a positive rate, goes past its threshold, and events at one instant are kept apart where no joint is in question ([`Crossing`](MicroSimulator/WellPosedness/Continuity/Crossing.lean)) | medium |
| classical-flow-is-weak | That a smooth solution of the Stokes-Brinkman equations which meets the conditions at the walls and the ports is the flow of [`Viscous`](MicroSimulator/Flow/Stokes/Viscous.lean), whose law is stated in its weak form | medium |
| growth-by-self-making-counts | Growth in proportion to a count that makes more of itself, directly or through others, as a plasmid does that copies itself. The check refuses it, and it is open which of these colonies stay finite. [`Lines`](MicroSimulator/Coupling/History/Lines.lean) covers counts that come in an order, in which each is made in proportion to earlier ones | research |

Each package below gives a feature its meaning in `Model.coupled`, adds what the check must ask of it, proves the proposition again, and takes the feature out of `Model.isCovered`.

| Package | Delivers | Size |
| --- | --- | --- |
| flow-turned-by-swimmers | Cells whose swimming follows a signal, between two ports that hold a pressure and take their media from the direction of the flow. What cells read is continuous in time and may change at any rate, and through the push of the swimmers so does the level outside a port. The theory of transport asks for levels that change at a bounded rate ([`Gradual`](MicroSimulator/Transport/Signals/Gradual.lean)), which those have that follow the places of the cells alone ([`AnsweringPorts`](MicroSimulator/WellPosedness/Equations/AnsweringPorts.lean)) | research |
| reservoirs-between-pressures | A reservoir whose ports hold pressures while others open elsewhere, where the ports of one side differ in their pressures, some state speeds, no slab of the chamber lies between the two sides, or the flow answers the cells. One pressure on each side of a slab is covered, as are ports that tell by their speeds how much is drawn, and loops through one reservoir ([`Supply`](MicroSimulator/Document/Check/Supply.lean)) | medium |
| matrix-of-any-kind | Matrix that sheds in turn, that starts with properties drawn at random, or whose daughters inherit more of a species than their parent held | medium |

### Convergence

A run should approach its model as the step and the lattice are refined. This is proved of parts of a model, each given what it takes from the others.

The transport of signals by the upwind scheme with backward Euler steps converges to a signal that is smooth up to the walls and the ports ([`Convergence`](MicroSimulator/Transport/Scheme/Convergence.lean)). The errors are measured at every site or in the mean square over the sites. Cells release and take up signals through their weights ([`Exchange`](MicroSimulator/Coupling/Exchange/Convergence.lean)), and they move, grow, and make species at rates that depend on what they read and on what they see of the flow. Their error and that of the signals are bounded together ([`Colony`](MicroSimulator/Coupling/Colony/Convergence.lean)), so a colony and its signals converge between events.

The velocities of the resolved flow solver converge to a smooth flow among given drags and forces ([`Convergence`](MicroSimulator/Flow/Resolved/Convergence.lean)), in the mean square over the faces. The flow may lose the bound on its second derivatives toward the edges where walls meet, as it does in a rectangular channel, if they still change little over a spacing in the mean square. That they do so in a given device is a hypothesis. The solve is taken to conserve volume exactly.

The three join. Where cells hold back and push the fluid, the error of the flow follows theirs at a rate that does not depend on the grid ([`SideVelocity`](MicroSimulator/Coupling/Exchange/SideVelocity.lean)), and a colony, its signals, and its flow converge together between events, in the mean square ([`SolvedFlow`](MicroSimulator/Coupling/Colony/SolvedFlow.lean)). The theorem takes from a run that its drag, its forces, and what its cells see of the flow are near those of the model wherever the cells are. It asks for a flow and signals that are smooth on a compact region up to its walls, so it does not cover the flow in a rectangular channel.

The motion of cells in contact converges between events ([`Convergence`](MicroSimulator/Mechanics/Convergence.lean)). The forces of a substep approach those of the model's springs as the substep becomes short ([`ShortStep`](MicroSimulator/Mechanics/Contact/Problem/ShortStep.lean)), so the places do too, near any course along which the forces have no jump. For a whole colony, with pairs, walls, links, and joints, the springs of the rows give the rates of the model ([`SpringRows`](MicroSimulator/Mechanics/SpringRows.lean)), and one multiple of the length of a substep and the error of its solve bounds how far off it is for all colonies within a region ([`NearRate`](MicroSimulator/Mechanics/NearRate.lean)). A solve stops by a test on each contact, on the links of each pole, and on each joint, and the multipliers that pass it are near the springs, also where links are close to what they can carry and where a joint is past its strength until the step ends ([`Stopping`](MicroSimulator/Mechanics/Contact/Problem/Stopping.lean)). The force that a solve finds in a joint is near its tension by the places of the cells, so a joint that is let go by that force goes when the model lets it go, but for these errors. A step of a document may therefore be any number of substeps whose solves pass this test ([`Substeps`](MicroSimulator/Convergence/Substeps.lean), [`Advancing`](MicroSimulator/Convergence/Advancing.lean)). The overlap at which a solve stops is one of the errors that have to go to zero, because it decides how well a force is known. At a fixed overlap a shorter step does not make the forces exact.

A run that looks for events only where a step begins still approaches its model through any number of them, if every condition is crossed cleanly and no two are met at once ([`Stages`](MicroSimulator/Foundations/Stages.lean)). This is a theorem about any quantity with such events. For documents a theorem of its own, below, uses the clean histories of the well-posedness of the model.

The theorems are about real numbers, and the residual of every solve is among the errors that have to go to zero. The residual of a transport step counts per unit of time. A solve that stops at a fixed residual in concentration therefore leaves an error in proportion to that residual over the step, and the error grows as the step becomes short. The rounding of binary32 arithmetic has the same effect, since the residual that it allows does not shrink with the step, and grows with the largest diagonal entry of the operator as the lattice is refined. The bound on a run, [`size_sub_le`](MicroSimulator/Transport/Scheme/Convergence.lean), holds at any size of these errors and says how much of them reaches the signals. [`Rounding`](MicroSimulator/Convergence/Rounding.lean) bounds this for a run that stores its concentrations to a relative precision `u`. The storage alone leaves a residual of at most `u (1 / Δt + 2 Λ) A` per unit of time, where `A` is the amount of the signal and `Λ` the largest share of a site's content that leaves it in a unit of time, which grows as `1 / h²`. Steps and spacings for which this exceeds the allowed error are outside the theorem on runs. The bound does not cover the rounding within a solve, which adds to it. The engine solves for the change of the concentrations and not for the concentrations, so that this rounding is in proportion to the change. In exact arithmetic the sweeps are the same ([`iterate_sweep_add`](MicroSimulator/Transport/Scheme/Jacobi.lean)).

That the engine makes such a run is not proved. [A study of a small trap](../docs/development/validation.md#convergence-of-a-whole-model) refines the engine's own runs and measures some of the conditions. The lattice of a `Layout` has one layer of sites outside the window, and a port opens at the far side of it, where the theorem has the port at the edge of the window. The sites within the window meet the conditions if what the outer layer holds is taken for the level at the port. That level is near the stated one only as the spacing and the step go to zero, and the study measures by how much.

Where walls form a corner that points into the fluid, such as the mouth of a trap, the gradients have no bound. The velocities of the resolved solver still converge to the weak flow of the model ([`WeakConvergence`](MicroSimulator/Flow/Resolved/WeakConvergence.lean)), without a rate, and nothing is asked of the smoothness of that flow. The theorem takes a property of the device as a hypothesis, [`IsSnug`](MicroSimulator/Flow/Stokes/Snug.lean): a motion that vanishes at the walls in the sense of integrals is a limit of smooth motions that vanish near them. Whether the device of a document has it is decided by arithmetic at the corners of its walls and ports ([`Model.isFit_device`](MicroSimulator/Convergence/Snug.lean)). Straight channels, traps, and dishes pass, and so do round pillars, which may be sunk into a side wall or into each other ([`Round`](MicroSimulator/Convergence/Round.lean)). A port may be narrower than the wall it stands in, since a thin plate around it leaves a device in which it is not ([`GivesWay`](MicroSimulator/Convergence/GivesWay.lean)). Walls that touch without overlapping do not pass, such as two blocks that meet in an edge or a pillar that touches a side wall, and neither does a pillar that reaches a port. A lattice need not come near the fluid of such a device, because the least change of a wall opens a way there or closes it. The check of a document asks this of its device ([`Facing`](MicroSimulator/Document/Check/Facing.lean)), so the theorems on the runs of documents hold for every device that it accepts. One spacing serves for all times of a run along which the drag, the forces, the pressures at the ports, and the flow are continuous. What a cell reads of the solved velocities converges with them, for all cells at one rate ([`FlowReading`](MicroSimulator/Coupling/Exchange/FlowReading.lean)). That theorem asks that the weight of each site be near the kernel of the model, and the weights by which the engine reads a flow that answers its cells are ([`SiteWeights`](MicroSimulator/Coupling/Exchange/SiteWeights.lean)). Between events, a colony that drags on such a flow and pushes it converges together with it ([`StirredFlow`](MicroSimulator/Coupling/Colony/StirredFlow.lean)). Each solve there takes the push of the cells from what they read of the solve before, as the engine does. That is no small error, but a solve forgets a share of it that does not depend on the grid ([`LaggedFlow`](MicroSimulator/Coupling/Exchange/LaggedFlow.lean)). The cells of a document have the properties that this asks for, along every course on which nothing jumps that its ports state ([`Model.exists_stirring`](MicroSimulator/Convergence/Stirring.lean)). A flow that does not answer the cells is the case in which they have no drag: the ports drive it, and it carries the cells. A port may hold a pressure or state a speed. In the second case the engine finds whichever pressure brings in that much, and nothing is asked of this pressure ([`Inflow`](MicroSimulator/Flow/Resolved/Inflow.lean)). The solve may lose volume, bring in more or less than is stated, and hold a pressure that is a little off, up to a tolerance that goes to zero with the spacing. So a run may look up what its ports state at a time that is a little off. What is lost counts by the pressure that the solve itself has found, since that pressure works on it, so whether a run meets the condition can be read off its solves. The device has to be snug, which the check above decides.

The velocities of the shallow solver, whose unknown is the pressure, converge to the weak shallow flow in the mean square ([`Convergence`](MicroSimulator/Flow/Shallow/Convergence.lean)). The depth may step and the cells may lie anywhere, since nothing is asked of the resistance but that it lies between two bounds and that each site has one near it. A port may hold a pressure or state a speed. The solve may stop at a tolerance: one bound on the volume that it loses, each loss counted with the pressure there, and on the errors of its ports serves for all times of a run. The cells may be off their course and may push with the force of an earlier step: what that adds to the error is bounded in the energy that the resistance takes of it. Every velocity that conserves volume in the device has to be a limit of smooth ones that vanish near its walls, though the flow itself may slip along them. The check that shows a chamber to be snug shows this too ([`Model.isFit_device`](MicroSimulator/Convergence/Snug.lean)). A solve of this flow also forgets a share of the error before it, since the gap resists beside the cells ([`ShallowLag`](MicroSimulator/Coupling/Exchange/ShallowLag.lean)). The theorems on colonies and on the runs of documents, above and below, are therefore about flows of either kind ([`EitherFlow`](MicroSimulator/Coupling/Exchange/EitherFlow.lean)), and the document says which one it has ([`Model.grip`](MicroSimulator/Convergence/Grip.lean)).

A signal at such a corner is only square-integrable, with its slope, and the transport of it converges as well. A device has to be tight for this ([`IsTight`](MicroSimulator/Coupling/Corners/Tight.lean)), which the check of its corners also shows. Fields smooth in place and in time come near the signal and miss its balance by little ([`SmoothCourse`](MicroSimulator/Coupling/Corners/SmoothCourse.lean)). Against them the scheme has a small error in the mean square over a run ([`SignalError`](MicroSimulator/Coupling/Corners/SignalError.lean)). What cells take up of a signal follows it by amount and not in the mean square, so a run is compared first with a [`Companion`](MicroSimulator/Coupling/Corners/Companion.lean) that is fed what the signal of the model is, and the two by amount. In this way a colony, the flow that it stirs, and the signals that it makes and hears converge together around corners, between events ([`Hearing.converges`](MicroSimulator/Coupling/Colony/HeardConvergence.lean)). The diffusivity may follow the cells. The theorem asks that the concentrations of a run stay nonnegative, that no site takes in more than its volume in a unit of time, and that the levels at the ports are near those that the flow of the model gives them, but in the last step and, by an amount that falls by a fixed factor with every step, in the first ones. What a port feeds the site beside it grows as the grid is refined, but a small error of its level stays small in the signal, by comparison with a constant ([`Levels`](MicroSimulator/Transport/Scheme/Levels.lean)). A port may open onto a reservoir, whose level changes with what the flow and diffusion bring through its ports, with its feed, and with what runs over. The level at such a port is that of the reservoir at the start of the step, while the sites beside it are solved for at the end, and the error that this lag makes is paid for by the diffusion through the port ([`Exchanged`](MicroSimulator/Transport/Scheme/Exchanged.lean)). The theorem asks for this that a step takes at most half of what a reservoir holds, which the engine requires of each step. The reservoirs converge with the signals, by amount. The cells of a document have the properties that it asks for, so the runs of a document with signals approach its solution as well ([`Model.exists_run_near_signals`](MicroSimulator/Convergence/Run.lean)). A cell may swim at a speed that follows a signal in a flow that answers it, so that the flow follows what the cells hear. What the ports and the media state may jump. The proof goes from one jump to the next ([`Stretch`](MicroSimulator/Convergence/Stretch.lean)): the last step before a jump takes the levels that hold after it. In the first steps after one the levels may be off as well, because a port that holds a pressure takes its level from what the solve brings in there, and the solve is given what the cells did to the flow before. The error of this falls by a fixed factor with every solve, or there is none, where what enters through that port follows from what the others state ([`SettledFlow`](MicroSimulator/Coupling/Colony/SettledFlow.lean), [`PortLevels`](MicroSimulator/Convergence/PortLevels.lean)). What the ports send into the grid in one step is little by amount ([`Burst`](MicroSimulator/Coupling/Corners/Burst.lean)), so a bounded number of steps at wrong levels does no harm. A document that states no signals and no ports has still fluid and nothing to solve on a grid. A run of it is the steps of its cells, which approach its solution in a device of any shape, open space and dishes among them ([`Lone`](MicroSimulator/Convergence/Lone.lean)). What a run is there is said by the laws of the document at the numbers and the clock of the run itself ([`Record`](MicroSimulator/Convergence/Record.lean)), and it may begin from cells, concentrations, and a time that are a little off, as it does after an event.

Under the same conditions the runs of a document approach its history through any number of events ([`Model.Runs.exists_near`](MicroSimulator/Convergence/Events.lean)). A run finds an event where a step begins, by the numbers of its cells and by what they hear on the grid, and may take it a step late. The step in which it takes one follows the laws of neither colony, since the new cells move in the flow of the old ones, and the theorem asks of it only that the clock, the numbers, and the amounts change little. Divisions, deaths, changes of strain, joints and links that let go, and random events are all among them. The run ends with as many events and with cells of the same names, whose numbers are near, and its concentrations are near the signals by amount. The history has to be clean, in the sense of the well-posedness of the model ([`Path`](MicroSimulator/WellPosedness/Continuity/Path.lean)), and cells may reach their conditions at one instant if their events do not disturb each other. A random event happens in a run, as in the history, once the integral of its rate reaches a drawn number.

Nothing is asked of a document for this but that it passes the check, so the runs of every valid document approach its history for almost all draws, where almost all histories are clean ([`everyValidModelConverges`](MicroSimulator/Convergence/Theorem.lean)). Where all cells divide in time, such a run is held against the document in which growth takes no cell for longer than a cap. That is the same law as long as no cell of the run is longer than the cap, which can be read off the run.

What a run puts on its sites is stated by the formulas of the engine, and so is the level of a port, by what its own solve brings in there. A cell weighs each site by the integral of its tent over it, and these weights are near those of the model on every fine grid ([`Deposits`](MicroSimulator/Convergence/Deposits.lean)). What the cells release and break down in a site, and how much of its diffusivity a signal keeps among them, are sums over the cells by these weights ([`Record`](MicroSimulator/Convergence/Record.lean)). That such sums are near the fields of the model is proved ([`NearColony`](MicroSimulator/Convergence/NearColony.lean)).

An engine that draws in every step whether an event happens, with the probability `1 - exp(-a)` for a rate that adds up to `a` over the step, does the same thing. This is exact for steps of any length ([`StepDraws`](MicroSimulator/Foundations/StepDraws.lean)). The draws of the steps combine into waits that are independent and exponential, though the rates depend on all that was drawn before, and the run is the one that draws these waits once. So the expected value of any bounded observation of the runs approaches that of the model, if the observation has no jump at the states that the model reaches and almost all histories are clean ([`Model.Runs.tendsto_integral_of_steps`](MicroSimulator/Convergence/Distribution.lean)). That almost all histories of a document are clean is not proved, and it is false of some, such as one whose cells grow to the length of division and stall there.

The theorems about smooth signals are about the `upwind` scheme. Those about the runs of a document cover `van_leer` too. Its limiter makes the scheme nonlinear, but a face value between the concentrations on its two sides carries what the upwind value does and a flux against the slope. Where `u² h < 1`, for the solved velocity `u` through a side and the spacing `h`, this flux only lowers the diffusivity there, by at most `|u| h`, which is less than the root of the spacing. At the other sides it stays a flux of its own ([`LimitedLaid`](MicroSimulator/Transport/Scheme/LimitedLaid.lean)). There the solved velocity is far above that of the model, which a smooth velocity comes near in the mean, so the squares of all these fluxes add up to a multiple of the error of the flow, and this goes to zero. Nothing is asked of the velocities near a corner, where a solve with a residual that is small in the mean may leave a few that are large.

For this the concentrations need a bound that does not depend on the grid. Neither scheme makes a concentration greater than what is there, at the ports, or released, but for the fluid that a solve lets gather in a site ([`Greatest`](MicroSimulator/Transport/Scheme/Greatest.lean)), so they have one for as long as the run is near the history ([`Model.IsRunBy.c_le`](MicroSimulator/Convergence/NearColony.lean)). The residual of the solve for a signal must be at most the length of the step at each site, which need not be small. The engine tests the root of the mean square of the residual, and this bounds each site only by a multiple that grows with the number of sites, so its tolerance has to fall as the grid is refined. The theorem shows that the scheme converges and not that it does so faster than `upwind`, which is what the scheme is for. Where cells slow the diffusion, a side has the harmonic mean of the shares of its two sites. This is as near to the diffusivity of the model as the volumes that the run finds in the sites are to those of the model ([`Model.abs_faceShare_sub_spreadsAt_le`](MicroSimulator/Convergence/SignalLaws.lean)).

No concentration of a run is taken to be nonnegative after the first. Both schemes are solved by sweeps from the concentrations at the start of the step, and no sweep makes a concentration negative as long as it goes at most half of the way with `van_leer`, however early the solve stops ([`Relaxed`](MicroSimulator/Transport/Scheme/Relaxed.lean)). The cells must leave something of the signal at each site. What a cell takes up is at most a multiple of what it hears, so in a short step they do, and the concentrations stay nonnegative as long as the run is near the history ([`Model.IsRunBy.c_nonneg`](MicroSimulator/Convergence/NearColony.lean)). The engine refuses a step that ends with a negative concentration beyond rounding.

The cells of a run stay in the range for which the document was checked. The engine keeps every compression and every length from going negative. The amount of a species may fall in a step, but the check asks that a cell without a species does not use it up. So a cell uses up at most a multiple of what it has, and in a short step no more than half ([`Stocks`](MicroSimulator/Convergence/Stocks.lean)). An event leaves cells that are in range again, whether or not it comes at the right moment ([`Model.InRange.leaveFor`](MicroSimulator/WellPosedness/Continuity/NearLeave.lean)).

What the cells break down, and how they slow what diffuses, need not be taken anew in every step. A run may keep both for any fixed number of steps, as `degradation.interval` states, and so it computes with the cells as they were a few steps before. These are near the cells of the step, since the history has no jump between two events, and the difference goes to zero with the step ([`Model.IsRunBy.sounds`](MicroSimulator/Convergence/NearColony.lean)). After an event the run may go on for a few steps with what the old cells break down. That is off by more than a little, but only for a time that goes to zero, and a signal gains or loses little by amount in it ([`Hearing.converges`](MicroSimulator/Coupling/Colony/HeardConvergence.lean)).

The solve of the flow may likewise keep the drag and the push of the cells for any fixed number of steps, as `flow.resolveInterval` states, while the pressures at the ports go on. A positive `flowFeedback.couplingTolerance` only brings the next solve forward, so it is covered with the interval. A solve that keeps the drag of cells near those of the step still forgets a share of the error before it, and the errors of all solves stay below a bound that falls with every step, though more slowly the longer the interval is ([`exists_lagged_bound`](MicroSimulator/Foundations/LateError.lean), [`Stirring.exists_solve_errors`](MicroSimulator/Coupling/Colony/StirredFlow.lean)). In the first steps after an event a solve may have the drag of cells that are no longer there. A drag only takes energy from an error, so the velocities of such a solve have a bound that does not depend on the grid ([`KeptSolve`](MicroSimulator/Coupling/Exchange/KeptSolve.lean)), and the time in which they are used goes to zero.

| Package | Delivers | Size |
| --- | --- | --- |
| forces-of-a-run | That the drag and the forces in a run are as near those of the model as [`SolvedFlow`](MicroSimulator/Coupling/Colony/SolvedFlow.lean) asks, for a colony with signals in a smooth flow, as [`StirredFlow`](MicroSimulator/Coupling/Colony/StirredFlow.lean) proves it without signals. And that the weights by which a cell reads a flow that does not answer it, those of [`Sampling`](MicroSimulator/Flow/Drift/Sampling.lean), are near the model's | medium |
| events-in-a-solved-flow | The [`Stages`](MicroSimulator/Foundations/Stages.lean) of a colony whose signals and flow converge with it. The signals have to go through an event with it | large |
| mild-flows | That the flow in a rectangular channel is [`Mild`](MicroSimulator/Flow/Resolved/Convergence.lean) with a roughness that goes to zero with the spacing, from a bound on its second derivatives near the edges | large |
| leaky-solve | A bound on the pressure of a flow solve that does not depend on the spacing, so that a tolerance on the volume it loses is enough by itself, where [`WeakConvergence`](MicroSimulator/Flow/Resolved/WeakConvergence.lean) counts what is lost by that pressure. It needs a discrete inf-sup condition. And the same tolerance for a smooth flow, whose theorem asks that no volume be lost | large |
| order-of-the-limited-scheme | That `van_leer` is of second order where the signal is smooth and has no extremum | large |
| bound-across-events | That what a run has from before an event has a bound, as it has at a jump of what is stated. [`Model.Runs`](MicroSimulator/Convergence/Events.lean) asks it of each stretch between events | small |
| chance-in-the-engine | That a step of the engine is a [`StepRun`](MicroSimulator/Foundations/StepDraws.lean) that uses each wait once. If two random events come to a cell in one step, the engine applies one and draws the other again, where the model has both. The probability of this goes to zero with the step | medium |
| clean-histories | Conditions on a document under which almost all of its histories are clean, such as that every condition is on a length that grows at a positive rate | large |
| rounding-of-a-solve | That a binary32 solve reaches a residual near what [`Rounding`](MicroSimulator/Convergence/Rounding.lean) shows storage alone to leave, from the rounding of each operation of the solve, and the same for the solve of the flow | large |
| whole-step-error | That what the engine computes is a [`Runs`](MicroSimulator/Convergence/Events.lean), from its own steps and solves, with errors that go to zero | research |

### Worked examples

The flow solvers' operators, their assembly, the resolved solve, the wall shear of a solved field, the combination of ports, the drift of cells, a step of transport, growth and dilution, the binding of links, and a contact substep at given forces have worked examples. [The coverage list](../tests/conformance/README.md#coverage) names the quantities that have none, which are tested by other means.

| Package | Delivers | Size |
| --- | --- | --- |
| examples-of-contact | Examples of where cells touch each other and walls, and of a small contact problem by its conditions | medium |
| examples-of-rates | Examples of the reactions of species in cells, and of signals that cells take up and release | medium |
| examples-of-walls-in-a-solve | The resolved solve on a grid that states its wall distances, by its equations | small |
| examples-of-deposition | Examples of the tent weights, at the edge of a grid and beside a wall | small |

### Flow

The flow equations have one velocity where no wall stands between sites. What is missing is the system with walls between sites, where the continuity is weighted and the system is not symmetric.

| Package | Delivers | Size |
| --- | --- | --- |
| wall-weight-range | Whether the weighted form of `WeightedContinuity` is positive for the weights the engine allows: a proof on a model channel, or a grid on which it fails | research |
| wall-geometry | How a stated wall distance becomes a reach and a flux weight: the interpolation, the floor and the limit, and how the weights of two axes combine | medium |
| ports-with-weights | The port theorems for the weighted system, whose port fluxes are of weighted velocities | medium |
| depth-system | The shallow solver's operator as assembled: that a gap of one height needs one layer of sites, the sites that conduct nothing and drop their source, and the closed faces that carry no forced flux | medium |
| port-forcing | A port's forcing as the gradient of its indicator, and that the unit flows of all the ports of a device sum to zero | medium |

### The flow solves

An answer whose residual is small is close to the solution. Nothing is proved of how fast an iteration brings the residual down.

| Package | Delivers | Size |
| --- | --- | --- |
| iterated-preconditioner | The coupled flow solve with a preconditioner that is itself a loosely stopped iteration, as the engine's flexible outer solve uses | research |
| jacobi-smoother | Contraction of the multigrid smoother as built: the residual over the diagonal, damped by `0.8` | medium |
| two-grid-contraction | That one cycle of smoothing and coarse correction contracts, on the model problem in one dimension | research |
| conjugate-gradient-rate | The bound `2 ((√κ - 1) / (√κ + 1))^k` on the energy norm of the error | large |
| conjugate-directions | That the directions of conjugate gradients are conjugate, so that the iteration ends in as many steps as there are unknowns | medium |

### Transport

The schemes conserve and keep concentrations from going negative under their step conditions.

| Package | Delivers | Size |
| --- | --- | --- |
| grid-wide-step-bound | That one bound for the whole grid, from its spacing, fastest flow, and greatest loss, implies the condition on the step at every site | small |
| limited-implicit-sweeps | The implicit step of the limited scheme, and whether half-relaxed sweeps converge to it | research |

### Contact

The contact problem of a colony has exactly one solution, and the projected step rests only there. Nothing is proved of how an iteration of that step arrives, or of the error where it stops.

| Package | Delivers | Size |
| --- | --- | --- |
| contact-solve-convergence | Convergence of projected gradient descent on the contact energy, with a fixed step and with step lengths chosen by the Barzilai-Borwein rule | large |
| approximate-contact-solutions | A bound on the distance from the solution to multipliers within the bounds whose row residuals are at most a tolerance, in terms of the least compliance | medium |

### Links

The count of the links that survive a step is stated for independent trials.

| Package | Delivers | Size |
| --- | --- | --- |
| link-breaking-probability | The release and binding of links on a probability space, and the law of the count after a step in which the force on each link rises as others let go | large |

### Cells and fluid together

An exchange of momentum conserves and never expands an error, for one drag to a cell and weights on the solver's unknowns. The exchange on the faces of a staggered grid is not stated.

| Package | Delivers | Size |
| --- | --- | --- |
| exchange-on-faces | The exchange on a staggered grid: the drag and source of a site shared between its faces, at an open edge and beside a wall | medium |
| exchange-solution-exists | That a coupled solution of the exchange exists, so that the lagged exchange, which contracts, has a limit | medium |
| exchange-of-rods | The exchange with a rod's drag along and across its axis in place of their mean, for a rod at an angle to the flow | medium |
| pressure-rise-wall-shear | A bound on what a bed adds to the wall shear of a resolved channel, so that the rise in pressure is the force on the cells within a stated share | research |
| nutrient-balance-in-a-device | The balance of a nutrient over a device together with its cells, for kernels that lie inside the device | medium |
| clipped-tent-weights | The tent's weights where the row is clipped at the edge of the grid, as shares of what is kept | small |
| sampled-gradient | What field the central difference of sampled velocities is the gradient of | medium |
| sampled-velocity-bound | The bound on a sampled velocity as a vector: its length is at most the greatest of the sites' | small |

### Verified kernels

The worked examples test the kernels on chosen inputs. A proof would cover every input. [The decision record](../docs/development/decisions/0039-lean-mathematics.md#verifying-the-kernels) explains what such a proof consists of and which tools exist. These packages would show how far the tools reach.

| Package | Delivers | Size |
| --- | --- | --- |
| rounding-of-the-momentum-operator | The rounding bound that the test assumes, proved for the momentum operator in a formalization of floating-point arithmetic | medium |
| verified-momentum-in-cuda | Whether a verifier of PTX in Lean accepts the momentum kernel of the CUDA backend, and a proof against `A` if it does | research |
| verified-momentum-in-cpp | A route from the compiled C++ of the momentum operator at one face to a Lean statement, and a proof against `A` | research |

### The continuum model

Theorems about the equations before they are put on a grid. Most are research.

| Package | Delivers | Size |
| --- | --- | --- |
| solute-balance-on-a-box | The integrability and the derivative under the integral that `amount_balance` takes as hypotheses, proved for smooth fields on a box | medium |
| layout-boxes-share-faces | Two boxes that meet along a rectangle satisfy the hypotheses of `Device.IsRegular.glue`, so a device drawn as boxes is regular | large |
| pipe-flow-in-space | The pipe profile as a field on space that solves the Stokes equations | small |
| shallow-flow-error | A bound on the shallow flow against Stokes flow, in the thinness and slope of the gap | research |
| spheroid-drag-from-stokes | That the four resistances of a spheroid are the Stokes drag on it | research |
| curved-walls | The divergence theorem for a box with a round pillar removed | research |
