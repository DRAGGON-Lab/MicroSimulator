# Models in C++

MicroSimulator is a C++23 library. A model is declared from strains and a device, assembled by a builder, and run by the library on a CPU, Metal, or CUDA backend. The Python package binds the same types and verbs under the same names, so everything on this page reads the same in a Python model file with keyword arguments in place of designated initializers.

[Write a model](writing-models.md) is the same tour in Python. The complete programs quoted here are in [`examples/cpp`](../../examples/cpp). They are built with the library and run by `ctest`.

The `microsimulator` command runs the same models from Python model files; see [tutorial commands by backend and shell](commands.md#choose-a-shell).

## Build and link

```console
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DMICROSIMULATOR_BUILD_PYTHON=OFF
cmake --build build
cmake --install build --prefix /path/to/prefix
```

A project that uses the installed library needs two lines:

```cmake
find_package(microsimulator REQUIRED)
target_link_libraries(my_model PRIVATE microsimulator::core)
```

The same target is available without installing through `add_subdirectory` or `FetchContent`. One header declares everything a model uses:

```cpp
#include <microsimulator/microsimulator.hpp>
namespace ms = microsimulator;
```

## A colony in a dish

[`colony.cpp`](../../examples/cpp/colony.cpp) is the smallest model that does something:

```cpp
auto colony = ms::Strain{"colony"}.grows(1.0F).divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);

auto model = ms::Model::builder("colony")
                 .seed(1)
                 .inside(ms::Dish{.radius = 30.0F, .height = 2.0F})
                 .inoculate(colony, {{.position = {0, 0, 0}}})
                 .build();

const auto report = model.run({.steps = 400, .dt = 0.02F});
```

A `Strain` is a kind of cell. Each verb adds one thing it does and returns the strain. `grows` gives the elongation rate; `divides_at` draws a length for every cell and divides the cell in two when it reaches that length. A device says where the cells live. `ModelBuilder` puts the strain in the device with its founders, and `build` checks the whole declaration.

## A trap fed by a channel

[`trap.cpp`](../../examples/cpp/trap.cpp) adds a nutrient, a device with flow, and the colony's effect on that flow:

```cpp
const ms::Signal nutrient{"nutrient"};

auto ecoli = ms::Strain{"E. coli"}
                 .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
                 .consumes(nutrient, ms::growth_yield(0.5F))
                 .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);

auto chip = ms::TrapChannel{.trap = {40, 20, 1.5F}, .channel_width = 20}
                .flowing(20.0F)
                .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                .washing_out_beyond(50.0F);

auto model = ms::Model::builder("trap")
                 .seed(42)
                 .inside(chip)
                 .inoculate(ecoli, {{.position = {35, 0, 0}, .length = 3.5F}})
                 .mechanics({.flow_drift = true, .load = ms::linear_load(200.0F)})
                 .resolving_flow_every(
                     5, {.drag = 2.0F, .max_volume_fraction = 0.5F, .moving_biomass = true})
                 .build();
```

A `Signal` is a dissolved chemical, named once. `carrying` makes the device's medium carry it, and from then on the strain's rules can read it. The device lays out its own walls, obstacle mask, lattice, and boundaries, and solves its flow when the model is built.

## Symbols and expressions

Three kinds of symbol name what a model computes with:

| Symbol | What it is |
| --- | --- |
| `Signal` | a concentration in the medium, sampled at each cell |
| `Species` | a concentration inside each cell, which growth dilutes |
| `Property` | a number each cell carries that only rules change; daughters inherit it |

Symbols, numbers, and the terminals in `ms::cell` (`length`, `radius`, `x`, `y`, `z`, `volume`, `surface_area`, `growth_rate`, `volume_change_rate`) combine into an `ms::Expr` with ordinary operators and `min`, `max`, `abs`, `exp`, `log`, `pow`, and `select`. A comparison is one where it holds and zero elsewhere, and `&&`, `||`, and `!` combine conditions. The helpers are expressions too: `ms::monod(nutrient, {.rate = 1, .half = 5})` is `max(nutrient, 0) / (5 + max(nutrient, 0))`, and either can be passed to `grows`.

[`quorum_clock.cpp`](../../examples/cpp/quorum_clock.cpp) writes a gene circuit this way:

```cpp
const ms::Expr signal = max(ahl, 0.0F);
const ms::Expr hill = pow(signal, 3) / (std::pow(4.0F, 3.0F) + pow(signal, 3));
const ms::Expr on = 25.0F * (0.02F + 8.0F * hill);

auto clock = ms::Strain{"clock"}
                 .expresses(luxi, on - 30.0F * max(luxi, 0.0F))
                 .secretes(ahl, 200.0F * max(luxi, 0.0F) * ms::cell::volume)
                 .degrades(ahl, 25.0F * max(aiia, 0.0F))
                 .inheriting({luxi, aiia, gfp}, ms::noisy(0.9F, 1.1F));
```

`to_string(expression)` prints an expression as it would be written. The backend evaluates expressions for every cell, so a model costs the same to declare however many cells it grows to.

## What a strain can do

| Verb | Meaning |
| --- | --- |
| `grows(rate)` | elongation rate per unit time, as a fraction of length |
| `expresses(species, rate)` | rate of change of an intracellular concentration |
| `secretes(signal, rate)`, `consumes(signal, rate)` | amount per unit time each cell releases or takes up |
| `degrades(signal, rate)` | first-order removal of a signal where the cell's biomass is |
| `reports(species, value)` | holds a species at a value in place of a rate |
| `divides_at(length, jitter)` | divides on reaching a length drawn for each cell |
| `divides_after_adding(length, jitter)` | divides after growing by a drawn length |
| `divides_when(condition, jitter)` | divides when a condition holds |
| `inheriting(species, factor)` | each daughter takes the parent's level times a draw |
| `partitioning(counts)` | doubles whole counts and deals them between the daughters |
| `anchoring()` | a fixed lineage stays where it was fixed and releases its other daughters |
| `dies_when(condition)` | the cell leaves the model |
| `becomes(strain, trigger)` | the cell changes strain `on_contact_with` others or `when` a condition holds |
| `starting_with(symbol, level)`, `with_radius(radius)` | what a founder starts with |

A rate (`expresses`, `secretes`, `consumes`) may read `ms::cell::volume_change_rate` and may not read a `Property`. Every other rule may read a `Property` and may not read the volume change rate, which exists only inside a step.

## Devices

| Device | Geometry |
| --- | --- |
| `Dish` | a cylinder that holds the cells |
| `TrapChannel` | an open-sided trap beside a straight flow channel |
| `BiopixelTrap` | a shallow monolayer cavity beside a tall channel |
| `Layout` | fluid boxes on a common floor, with optional ports |
| `Chamber` | walls stated one by one around an optional lattice |

Every device takes `flowing(speed)`, `carrying(signal, medium)`, `removing_cells_where(condition)`, and `resolved_at(spacing)`. A `Medium` gives a signal's diffusion, the concentration at the inlet (a number, or an `InletSchedule` such as `ms::pulse(...)`), at the outlet, and at the start.

## Running, saving, and looking

```cpp
ms::RunReport report = model.run({.steps = 500, .dt = 0.02F, .output = "trap.json",
                                  .checkpoint_every = 100, .report_every = 100});
auto resumed = ms::Model::load("trap.json", ms::Backend::metal());

for (ms::CellRef cell : model.cells()) {
  cell.position();
  cell[gfp];
  cell.strain();
}
ms::FieldView field = model[nutrient];   // field(x, y, z), field.shape(), field.data()
ms::StepReport last = model.last_step(); // divisions, removals, transitions, solver reports
```

`run` advances the stated number of steps and can be called again, so progress, frames, and analysis happen between runs. A checkpoint holds the model's whole definition; `Model::load` continues it on any backend without the program that built it. `model_definition_to_json(model.definition())` is the model as a [document](../formats/model-v1alpha1.md), and `Model(resolve_document(document))` builds a model from one. `model.simulation()` is the engine underneath, for contact graphs, scenes, and direct solver calls.

Every random draw comes from the builder's `seed`. A model with the same seed repeats exactly on a backend, whatever the number of threads.

## When a declaration is wrong

`build` throws `ms::ModelError` and names what was written:

```text
strain 'E. coli' grows: it reads signal 'nutrient', which no device carries
```

The check happens once, before the first step.
