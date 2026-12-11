module

public import MicroSimulator.Engine.Layout
public import MicroSimulator.Engine.Lattice
public import MicroSimulator.Engine.Arithmetic
public import MicroSimulator.Engine.Grid
public import MicroSimulator.Engine.Contract
public import MicroSimulator.Engine.Buffer

/-!
# Engine

The engine's representation of its own data, shared by every kernel: the layout of its buffers, the
grid a kernel is handed, the buffers a contract reads, the contract itself, and the lattice of
sites.
-/
