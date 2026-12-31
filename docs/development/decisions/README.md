# Design decision records

These records state the reasoning behind each major interface of the engine at the time it was decided. They are kept for contributors and are not part of the published documentation. The chapters under [How it works](../../engine/architecture.md) describe the engine as it is, and the [numerical guarantees](../../engine/numerics.md) are the place to start for work that affects results across backends.

## Devices, flow, and transport

- [Axis-aligned box constraints](0016-box-constraints.md)
- [Axis-aligned cylinder constraints](0018-cylinder-constraints.md)
- [Signal grid obstacles](0017-grid-obstacles.md)
- [Face-staggered signal velocity fields](0019-velocity-fields.md)
- [Limited second-order advection](0028-limited-advection.md)
- [A signal step solves for the change of the levels](0044-solving-for-the-change.md)
- [Transport and flow over fluid sites](0029-transport-over-fluid-sites.md)
- [Reservoirs and what transport carries through a boundary](0038-reservoirs.md)
- [Shallow flow](0022-brinkman-flow.md)
- [Resolved MAC Stokes-Brinkman flow and benchmarks](0023-mac-stokes.md)
- [Inertia as steps of the resolved block solve](0035-inertial-flow.md) (withdrawn)
- [Momentum exchange between cells and the flow](0036-momentum-exchange.md)
- [Walls between the sites of the resolved flow](0037-walls-between-sites.md)
- [Finite-aspect flow drift on cells](0021-flow-drift.md)
- [Cell removal and washout](0020-cell-removal.md)

## Cell biology and mechanics

- [Typed dynamic contact mechanics](0002-contact-mechanics.md)
- [Contact dynamics with growth](0026-contact-dynamics.md)
- [A contact force without jumps](0043-contact-without-jumps.md)
- [Adhesion as links that hold a pole and are solved with contact](0033-adhesive-links.md)
- [A cell's length yields to its axial load](0034-yielding-length.md)
- [Explicit daughter fractions](0007-division.md)
- [Persistent fixed rod cells](0009-fixed-cells.md)
- [Biomass, growth, division, and uptake](0024-biomass-accounting.md)
- [Typed species rate plans](0003-species-rates.md)
- [Cell-occupied extracellular volume: design, CPU reference, and native GPU primitives](0025-cell-occupied-volume.md) (withdrawn)
- [Grid signaling and cell coupling](0006-grid-signaling.md)
- [Cells exchange signals over a fixed physical size](0041-exchange-footprint.md)
- [Crank-Nicolson signal transport](0008-crank-nicolson-signals.md) (in part)
- [Bounded SBML import](0011-sbml-import.md)
- [Affine grid reactions](0015-affine-grid-reactions.md)

## Execution, data, and presentation

- [Independent native Metal and CUDA backends](0001-native-backends.md)
- [The mathematics stated and proved in Lean](0039-lean-mathematics.md)
- [Provider interfaces](0030-provider-interfaces.md)
- [Contact dynamics steps held on the device](0031-resident-contact-steps.md)
- [Models declared as data and run natively](0032-native-model.md)
- [Well-posedness is proved about the Model type](0042-well-posed-models.md)
- [Threaded CPU execution](0027-cpu-threading.md)
- [Deterministic batch execution](0005-batch-execution.md)
- [Restartable native model controllers](0014-native-controllers.md) (superseded)
- [Versioned data-only checkpoints](0004-checkpoints.md)
- [Headless scene protocol and independent viewer](0012-viewer-boundary.md)
- [Versioned columnar analysis datasets](0013-analysis-datasets.md)
