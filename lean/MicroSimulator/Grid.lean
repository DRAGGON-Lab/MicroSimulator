module

public import MicroSimulator.Grid.Lattice
public import MicroSimulator.Grid.Differences
public import MicroSimulator.Grid.Faces
public import MicroSimulator.Grid.Fluid
public import MicroSimulator.Grid.Examples

/-!
# Grid

The grid the flow is computed on: its sites and faces, the fluid that fills it, and the small grids
of the worked examples. `Differences` says how near a difference between two places of a grid is to
a derivative.
-/
