module

public import MicroSimulator.Foundations
public import MicroSimulator.Grid
public import MicroSimulator.Example
public import MicroSimulator.Device
public import MicroSimulator.Cells
public import MicroSimulator.Growth
public import MicroSimulator.Transport
public import MicroSimulator.Flow
public import MicroSimulator.Mechanics
public import MicroSimulator.Coupling
public import MicroSimulator.Document
public import MicroSimulator.WellPosedness
public import MicroSimulator.Convergence

/-!
# MicroSimulator

The mathematics of colonies of cells that grow in a fluid: what the quantities of the model are,
what is true of them, and worked examples of them. Each subsystem is a module that imports only
those before it.
-/
