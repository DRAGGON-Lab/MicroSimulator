# Models in C++

MicroSimulator is a C++23 library, and the Python package is a binding of it. A C++ program declares strains and a device, assembles them with a builder, and runs the model on a CPU, Metal, or CUDA backend with no Python in the process. The types and verbs have the same names in both languages, so this page shows how the C++ reads and leaves the full list of verbs to [Write a model](../writing-models.md#the-verbs). The complete programs quoted here are in [`examples/cpp`](../../examples/cpp), and `ctest` builds and runs them.

## Build and link

```console
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DMICROSIMULATOR_BUILD_PYTHON=OFF
cmake --build build
cmake --install build --prefix /path/to/prefix
```

A project that uses the installed library needs two lines of CMake:

```cmake
find_package(microsimulator REQUIRED)
target_link_libraries(my_model PRIVATE microsimulator::core)
```

The same target is available without installing, through `add_subdirectory` or `FetchContent`. One header declares everything a model uses:

```cpp
#include <microsimulator/microsimulator.hpp>
namespace ms = microsimulator;
```

## A colony in a dish

[`colony.cpp`](../../examples/cpp/colony.cpp) is the smallest model:

```cpp
auto colony = ms::Strain{"colony"}.grows(1.0F).divides_at(ms::uniform(3.2F, 3.8F));

auto model = ms::Model::builder("colony")
                 .seed(1)
                 .inside(ms::Dish{.radius = 30.0F, .height = 2.0F})
                 .inoculate(colony, {{.position = {0, 0, 0}}})
                 .build();

const auto report = model.run({.steps = 400, .dt = 0.02F});
```

Where Python takes keyword arguments, C++ takes designated initializers: a `Dish`, a founder, and the options of `run` are aggregates whose members are named at the call.

## A trap fed by a channel

[`trap.cpp`](../../examples/cpp/trap.cpp) is the nutrient-fed trap:

```cpp
const ms::Signal nutrient{"nutrient"};

auto ecoli = ms::Strain{"E. coli"}
                 .grows(ms::monod(nutrient, {.half = 5.0F}))
                 .consumes(nutrient, ms::growth_yield(0.5F))
                 .divides_at(ms::uniform(3.2F, 3.8F));

// A channel 20 wide along y, and a trap 40 deep and 20 wide off its side.
auto chip = ms::Layout{.boxes = {{.low = {0, 0, 0}, .high = {20, 120, 1.5F}},
                                 {.low = {20, 50, 0}, .high = {60, 70, 1.5F}}},
                       .size = {60, 120},
                       .ports = {{.side = ms::GridFace::y_lower, .speed = 20.0F},
                                 {.side = ms::GridFace::y_upper}}}
                .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                .removing_cells_where(abs(ms::cell::y - 60.0F) > 50.0F);

auto model = ms::Model::builder("trap")
                 .seed(42)
                 .inside(chip)
                 .inoculate(ecoli, {{.position = {55, 60, 0.75F}}})
                 .mechanics({.load = ms::linear_load(200.0F)})
                 .resolving_flow_every(
                     5, {.max_volume_fraction = 0.5F})
                 .build();
```

## Expressions

`Signal`, `Species`, and `Property` combine with numbers and with the terminals in `ms::cell` into an `ms::Expr`, using ordinary operators and `min`, `max`, `abs`, `exp`, `log`, `pow`, and `select`. Conditions combine with `&&`, `||`, and `!`, where Python uses `&`, `|`, and `~`. [`quorum_clock.cpp`](../../examples/cpp/quorum_clock.cpp) writes a gene circuit this way:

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

`to_string(expression)` prints an expression as it would be written. An expression is data that the backend evaluates for every cell, which is why none of this C++ runs during a step.

## Running, saving, and reading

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

`run` advances the stated number of steps and can be called again, so a program reports progress, captures frames, or analyzes between runs. A checkpoint holds the model's whole definition, and `Model::load` continues it on any backend without the program that built it. Every random draw comes from the builder's `seed`, and a model with the same seed repeats exactly on a backend, whatever the number of threads.

A model converts to and from a [document](../reference/model-documents.md): `model_definition_to_json(model.definition())` writes one, and `Model(resolve_document(document))` builds a model from one. A model also gives its contact graphs with `find_cell_contacts()` and `find_external_contacts()`, its adhesion links with `links()`, and a frame of itself with `capture_scene(model)`.

## When a declaration is wrong

`build` checks the declaration once, before the first step, and throws `ms::ModelError` with a message that names what was written:

```text
strain 'E. coli' grows: it reads signal 'nutrient', which no device carries
```

Programs in other languages reach the engine through the [session interface in C](../reference/session-c-api.md), which runs a model from a document.
