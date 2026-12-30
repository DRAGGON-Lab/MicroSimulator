# MicroSimulator documentation

MicroSimulator simulates bacteria growing in microfluidic devices. It follows every cell as it grows, divides, and pushes against its neighbors, and it solves the flow of medium through the device along with the nutrients and signals that the flow carries. You describe the cells and the device in a few lines of Python or C++, and MicroSimulator runs the experiment on a CPU or a GPU.

## An example

![A colony filling a trap beside a flowing channel, with streamlines of the flow and the nutrient concentration drawn over the device](assets/desktop-app-run.png)

The picture shows the model these pages return to most often: a colony of *E. coli* in a trap, a shallow dead-end chamber that opens onto a channel. Fresh medium flows down the channel and carries nutrient past the mouth of the trap, and the nutrient diffuses in from there. Cells near the mouth are well fed and grow quickly, while cells at the back grow slowly on what is left.

As the cells grow they push on each other and on the walls, and the colony expands toward the mouth. Cells that spill into the channel are swept downstream and lost. After a while the trap is full and in balance, with growth inside matched by washout at the mouth.

Nothing in that account can be left out. The shape of the trap decides where nutrient reaches, the nutrient decides where cells grow, and the growing colony in turn slows the medium passing through it. MicroSimulator exists for questions like these, where geometry, flow, and biology all affect the answer.

## What a model looks like

A model states what the cells do and where they live. This is the trap above:

```python
import microsimulator as ms

nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8))
)

# A channel 20 wide along y, and a trap 40 deep and 20 wide off its side.
# Media enters across the lower end at a mean speed of 20 and leaves across
# the upper end.
chip = (
    ms.Layout(
        boxes=[((0, 0, 0), (20, 120, 1.5)), ((20, 50, 0), (60, 70, 1.5))],
        size=(60, 120),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=20.0), ms.Port(ms.GridFace.Y_UPPER)],
    )
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
)
```

The first block describes the cells: they grow as fast as the nutrient around them allows, consume nutrient as they grow, and divide at a length of about 3.5 micrometers. The second describes the device: a trap beside a channel, with medium flowing through it and carrying the nutrient in. A few more lines place a first cell in the trap and run the model.

A model written this way is a description, and MicroSimulator does all of the computing. The same model therefore runs unchanged on a laptop CPU or a GPU, repeats exactly when run again with the same random seed, and can be saved partway and continued later.

## Where to start

The [quickstart](quickstart.md) installs the tools, runs the trap, shows it in the [desktop app](desktop-app.md), and resumes it from a checkpoint. [Write a model](writing-models.md) then covers the modeling API from the smallest colony to gene circuits and interacting strains.

The guides take one subject each, with models you can run:

- [Devices and flow](guides/devices-and-flow.md): walls, solved flow, inlet media, washout, and devices read from a chip design.
- [Growth and mechanics](guides/growth-and-mechanics.md): cell geometry, division rules, competing strains, and confinement.
- [Gene circuits](guides/gene-circuits.md): intracellular species, dilution by growth, and feedback.
- [Signaling](guides/signaling.md): diffusible signals, exchange across the membrane, and a quorum-sensing clock in a trap.
- [Swimming and chemotaxis](guides/motility.md): runs, tumbles, and cells that climb a gradient.
- [Plasmids and contacts](guides/plasmids-and-contacts.md): whole-number state, contact graphs, and conjugation.
- [Analysis](guides/analysis.md): from checkpoints to tables and fields you can measure.
- [Models in C++](guides/cpp.md): the same models from a program that links the library.

**How it works** explains the engine for readers who need to trust or extend it, beginning with [how the engine is built](engine/architecture.md) and continuing through [flow](engine/flow.md), [transport and signals](engine/transport.md), [cell mechanics](engine/mechanics.md), [growth and chemistry](engine/growth.md), and [numerical guarantees](engine/numerics.md).

**Mathematics** covers what is proved about the model, which is [stated in Lean](engine/formalization.md): every valid model is [well-posed](engine/well-posedness.md), and the numerical method [converges](engine/convergence.md) to its solution if its events are crossed cleanly.

**Reference** specifies the [command line](reference/command-line.md) and the formats a model is stored and exchanged in.

## What a result means

Lengths are in micrometers. Time is in the unit the model states, which is minutes unless it says seconds or hours: a strain that grows at rate 1 doubles its length in $\ln 2 \approx 0.69$ of those units. Pressures are in pascals. Concentrations are in whatever units the inlet values use. The example models choose these parameters to make a clear and affordable run, and none of them is calibrated to a particular experiment.

The numerical methods are also checked against analytic solutions and conservation budgets, and the engine chapters say what each check establishes. Comparing a model with a real device is a further step that belongs to the modeler: supply measured geometry, boundary conditions, and rates, then confirm that the quantity of interest holds steady as the grid and the time step are refined. The current status of each backend and the testing policy are in [testing and validation](development/validation.md).
