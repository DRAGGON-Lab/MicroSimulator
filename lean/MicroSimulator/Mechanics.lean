module

public import MicroSimulator.Mechanics.Chains
public import MicroSimulator.Mechanics.Contact.Law
public import MicroSimulator.Mechanics.Contact.ColonyForce
public import MicroSimulator.Mechanics.Contact.Complementarity
public import MicroSimulator.Mechanics.Contact.TwoWalls
public import MicroSimulator.Mechanics.Links
public import MicroSimulator.Mechanics.Contact.ProjectedStep
public import MicroSimulator.Mechanics.Contact.Limits
public import MicroSimulator.Mechanics.Contact.Surface
public import MicroSimulator.Mechanics.Contact.SurfaceDistance
public import MicroSimulator.Mechanics.Contact.ParallelContacts
public import MicroSimulator.Mechanics.Contact.Normal
public import MicroSimulator.Mechanics.Contact.Crossing
public import MicroSimulator.Mechanics.Contact.ClosestPoints
public import MicroSimulator.Mechanics.Contact.PairForce
public import MicroSimulator.Mechanics.Contact.RodPlace
public import MicroSimulator.Mechanics.Contact.Nearness
public import MicroSimulator.Mechanics.Contact.WallForce
public import MicroSimulator.Mechanics.Contact.Bodies
public import MicroSimulator.Mechanics.Contact.Load
public import MicroSimulator.Mechanics.Contact.TwoLengths
public import MicroSimulator.Mechanics.Contact.Rows
public import MicroSimulator.Mechanics.Contact.Substep
public import MicroSimulator.Mechanics.Drag.Crowded
public import MicroSimulator.Mechanics.Drag.Law
public import MicroSimulator.Mechanics.Drag.Mobility
public import MicroSimulator.Mechanics.Drag.OpenFluid
public import MicroSimulator.Mechanics.Drag.Spheroid
public import MicroSimulator.Mechanics.PushedCell
public import MicroSimulator.Mechanics.PushedColony
public import MicroSimulator.Mechanics.Swimming

/-!
# Mechanics

The mechanics of cells in contact: the drag on a cell and the motion a force gives it, the contact
problem of a colony and its solution, the walls that confine it, the links that hold it, and the
joints that keep its cells in chains.

`Nearness` measures how near two cells are, which has no jump either. `Crossing` proves that a
contact whose normal is chosen where two centerlines meet gives the cells two motions, `PairForce`
that the force between two cells, which vanishes there, has no jump, `WallForce` and `Bodies` the
same of walls and obstacles, and `Load` the same of the load along a cell. `Surface` and
`ColonyForce` add up all that pushes on a cell of a colony. `OpenFluid` proves that the drag on a
cell has no jump either, down to the length of a sphere, and `PushedCell` that neither has the
motion of a cell that is pushed. `PushedColony` says so of all the cells of a colony at once, and
bounds how fast they move. `TwoLengths` shows that a length set by the load of the same instant can
have two values.
-/
