module

public import Numerics.Notation
public import Numerics.Calculus
public import Numerics.Geometry.ClosestPoints
public import Numerics.VanLeer
public import Numerics.Scan
public import Numerics.Solve.Descent
public import Numerics.Solve.ProjectedDescent
public import Numerics.Solve.PreconditionedGradients
public import Numerics.Stepping
public import Numerics.FloatingPoint.Binary

/-!
# Numerics

Mathematics that the engine uses and that knows nothing of it: the notation of vector calculus and
the divergence of a field, the order of a time difference and the contraction of refinement, prefix
sums, the van Leer limiter, the descent of linear solves, the closest points of two segments, and
the numbers a binary format holds exactly.
-/
