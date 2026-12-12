module

public import MicroSimulator.Engine
public import MicroSimulator.Device
public import MicroSimulator.Cells
public import MicroSimulator.Growth
public import MicroSimulator.Transport
public import MicroSimulator.Flow
public import MicroSimulator.Mechanics
public import MicroSimulator.Coupling

/-!
# MicroSimulator

The mathematics of the engine, one subsystem a module, each importing only those before it:
`Engine`, `Device`, `Cells`, `Growth`, `Transport`, `Flow`, `Mechanics`, and `Coupling`. Within a
subsystem the modules under `Model` state the continuum equations, those under `Scheme` the
discrete equations the engine solves, and those under `Kernels` what the engine's code computes:
for each kernel a `Spec` that can be evaluated, a `Bridge` that proves it is the object of a
`Scheme` module, and a `Contract` that binds it to the kernels of the three backends.
-/
