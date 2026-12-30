module

public import MicroSimulator.Mechanics.Drag.Answer
public import MicroSimulator.Mechanics.Drag.Crowded
public import MicroSimulator.Mechanics.Drag.InCrowd
public import MicroSimulator.Mechanics.Drag.Law
public import MicroSimulator.Mechanics.Drag.Mobility
public import MicroSimulator.Mechanics.Drag.OpenFluid
public import MicroSimulator.Mechanics.Drag.Spheroid
public import MicroSimulator.Mechanics.Contact.Law
public import MicroSimulator.Mechanics.Contact.Geometry.SurfaceDistance
public import MicroSimulator.Mechanics.Contact.Geometry.ParallelContacts
public import MicroSimulator.Mechanics.Contact.Geometry.Normal
public import MicroSimulator.Mechanics.Contact.Geometry.ClosestPoints
public import MicroSimulator.Mechanics.Contact.Geometry.RodPlace
public import MicroSimulator.Mechanics.Contact.Geometry.Nearness
public import MicroSimulator.Mechanics.Contact.Problem.Complementarity
public import MicroSimulator.Mechanics.Contact.Problem.TwoWalls
public import MicroSimulator.Mechanics.Contact.Problem.ProjectedStep
public import MicroSimulator.Mechanics.Contact.Problem.Limits
public import MicroSimulator.Mechanics.Contact.Problem.Rows
public import MicroSimulator.Mechanics.Contact.Problem.Substep
public import MicroSimulator.Mechanics.Contact.Problem.ShortStep
public import MicroSimulator.Mechanics.Contact.Problem.Answer
public import MicroSimulator.Mechanics.Contact.Problem.Stopping
public import MicroSimulator.Mechanics.Contact.Force.ColonyForce
public import MicroSimulator.Mechanics.Contact.Force.Touch
public import MicroSimulator.Mechanics.Contact.Force.Surface
public import MicroSimulator.Mechanics.Contact.Force.Crossing
public import MicroSimulator.Mechanics.Contact.Force.PairForce
public import MicroSimulator.Mechanics.Contact.Force.WallForce
public import MicroSimulator.Mechanics.Contact.Force.Bodies
public import MicroSimulator.Mechanics.Contact.Force.Load
public import MicroSimulator.Mechanics.Contact.Force.JointForce
public import MicroSimulator.Mechanics.Contact.Force.LinkForce
public import MicroSimulator.Mechanics.Contact.Force.TwoLengths
public import MicroSimulator.Mechanics.Chains
public import MicroSimulator.Mechanics.Convergence
public import MicroSimulator.Mechanics.HoldingBack
public import MicroSimulator.Mechanics.Links
public import MicroSimulator.Mechanics.PushedCell
public import MicroSimulator.Mechanics.PushedColony
public import MicroSimulator.Mechanics.SpringRows
public import MicroSimulator.Mechanics.NearRate
public import MicroSimulator.Mechanics.Swimming
public import MicroSimulator.Mechanics.Turned

/-!
# Mechanics

The mechanics of cells in contact: the drag on a cell and the motion a force gives it, the contact
problem of a colony and its solution, the walls that confine it, the links that hold it, and the
joints that keep its cells in chains.

`Nearness` measures how near two cells are, which has no jump either. `Crossing` proves that a
contact whose normal is chosen where two centerlines meet gives the cells two motions, `PairForce`
that the force between two cells, which vanishes there, has no jump, `WallForce` and `Bodies` the
same of walls and obstacles, `JointForce` and `LinkForce` the same of a joint and of the links that
hold a cell to a surface, and `Load` the same of the load along a cell. `Surface` and `ColonyForce`
add up all that pushes on a cell of a colony. `OpenFluid` proves
that the drag on a cell has no jump either, down to the length of a sphere, `InCrowd` the same of a
cell in a crowd, `Answer` that a cell takes energy from the fluid by what it resists of its
velocity, and `PushedCell` that the motion of a cell that is pushed has no jump. `PushedColony` says
so of all the cells of a colony at once, and bounds how fast they move. `HoldingBack` says it of
what those cells do to the fluid. `TwoLengths` shows that a length set by the load of the same
instant can have two values. `ShortStep` proves that the forces of a short substep are near those of
springs, `Stopping` that the test by which a solve stops is enough for this, and `Convergence` that
the places the substeps find approach those of the model between events. `SpringRows` states the
contact problem of a whole colony, and `NearRate` bounds how far a substep of it is from the rate of
the model. That there is always an answer that passes the test of a solve is shown beside the
problem, `Colony.exists_isStopped`. `Turned` turns an axis by an angle and keeps its length, which a
step along the rate of the axis does not.
-/
