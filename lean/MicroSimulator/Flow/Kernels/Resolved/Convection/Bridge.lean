module

public import MicroSimulator.Flow.Kernels.Resolved.Convection.Spec /- Flow.Kernels.convection -/
public import MicroSimulator.Flow.Scheme.Resolved.MomentumFlux /- VelocityGrid, convectionValue -/

/-!
# The convective term of the specification is the divergence of the momentum flux

`Flow.Kernels.convection` specifies the convective term over any arithmetic, as the kernels
evaluate it: from places of the face lattices, one comparison and one sum at a time.
`MomentumFlux` states the same term over `ℝ` for a `VelocityGrid`, the velocities and masks of
the faces named by their coordinates, as `convectionValue`, and proves what the solver relies on
it for: the increment of a side is van Leer's, so a side takes a value between its two faces';
a wall carries nothing; the fluxes telescope along a row, so a row across the component's axis
gains nothing and a row along it gains what its ends carry; and a uniform stream in the interior
of a flow with no divergence is not accelerated.

This module joins the two. The fields the kernel is handed, read at every place, make a
`VelocityGrid`, and over `ℝ` the specification is that grid's `convectionValue` at the place of
every face, with no condition on the inputs. Each piece of the specification is the piece of
`MomentumFlux` of the same name: the advecting velocity, the upwind, downwind, and far
velocities, the increment, the flux of a side, and the fluxes through the two sides of a control
volume. So the theorems of `MomentumFlux` hold of the specification the kernels are tested
against, and the last three theorems here restate the conservation and the uniform stream for
it.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine _root_.MicroSimulator.Lattice

variable (grid : Grid ℝ) (velocity : FaceField grid.shape ℝ)
  (active present : FaceField grid.shape Bool)

/-- **The velocity grid of the kernel's inputs**: the fields read at every place, zero velocity
and no face outside the lattices. -/
noncomputable def velocityGrid : VelocityGrid where
  dimensions := grid.shape.dim
  h := grid.spacing
  velocity := readFace velocity 0
  present component place := readFace present false component place = true
  active component place := readFace active false component place = true

/-- The velocity grid has the shape's sites. -/
@[simp]
theorem dimensions_velocityGrid :
    (velocityGrid grid velocity active present).dimensions = grid.shape.dim :=
  rfl

/-- The velocity grid has the grid's spacing. -/
@[simp]
theorem h_velocityGrid : (velocityGrid grid velocity active present).h = grid.spacing :=
  rfl

variable {grid velocity active present} (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3)

/-- The faces of a component along an axis are those of the shape. -/
@[simp]
theorem faceCount_velocityGrid :
    (velocityGrid grid velocity active present).faceCount component axis =
      grid.shape.faceDim component axis := by
  unfold VelocityGrid.faceCount Shape.faceDim
  by_cases own : axis = component <;> simp [own, velocityGrid]

/-- **The advecting velocity** of the specification is that of `MomentumFlux`. -/
theorem sideCarrier_eq :
    sideCarrier grid velocity component place axis =
      (velocityGrid grid velocity active present).carrier component place axis := by
  unfold sideCarrier VelocityGrid.carrier
  by_cases own : axis = component
  · simp only [own, ↓reduceIte, velocityGrid, stepUp]
  · simp only [own, ↓reduceIte, velocityGrid, stepUp, stepDown,
      decide_eq_true_eq]
    by_cases below : 0 < place component <;>
      by_cases above : place component < grid.shape.dim component <;>
      simp [below, above, one_add_one_eq_two]

/-- **The upwind velocity** of the specification is that of `MomentumFlux`. -/
theorem sideUpwind_eq :
    sideUpwind grid velocity component place axis =
      (velocityGrid grid velocity active present).upwindValue component place axis := by
  unfold sideUpwind VelocityGrid.upwindValue
  rw [sideCarrier_eq (active := active) (present := present)]
  rfl

/-- **The downwind velocity** of the specification is that of `MomentumFlux`. -/
theorem sideDownwind_eq :
    sideDownwind grid velocity component place axis =
      (velocityGrid grid velocity active present).downwindValue component place axis := by
  unfold sideDownwind VelocityGrid.downwindValue
  rw [sideCarrier_eq (active := active) (present := present)]
  rfl

/-- **The velocity beyond the upwind face** of the specification is that of `MomentumFlux`. -/
theorem sideFar_eq :
    sideFar grid velocity present component place axis =
      (velocityGrid grid velocity active present).farValue component place axis := by
  unfold sideFar VelocityGrid.farValue
  rw [sideCarrier_eq (active := active) (present := present),
    sideUpwind_eq (active := active) (present := present), faceCount_velocityGrid]
  by_cases forward : 0 ≤ (velocityGrid grid velocity active present).carrier component place axis
  · by_cases below : 0 < place axis
    · simp only [forward, below, true_and, ↓reduceIte]
      rfl
    · simp only [forward, below, false_and, ↓reduceIte]
  · by_cases beyond : place axis + 1 + 1 < grid.shape.faceDim component axis
    · simp only [forward, beyond, true_and, ↓reduceIte]
      rfl
    · simp only [forward, beyond, false_and, ↓reduceIte]

/-- **The increment** of the specification is the kernel's limited increment of
`MomentumFlux`, which is van Leer's. -/
theorem sideIncrement_eq (upwind downwind far : ℝ) :
    sideIncrement upwind downwind far = limitedIncrement upwind downwind far := by
  unfold sideIncrement limitedIncrement
  split_ifs <;> rfl

/-- **The flux of a side** of the specification is the momentum flux of `MomentumFlux`. -/
theorem sideFlux_eq :
    sideFlux grid velocity present component place axis =
      (velocityGrid grid velocity active present).momentumFlux component place axis := by
  unfold sideFlux VelocityGrid.momentumFlux VelocityGrid.sideValue sideOnWall
  rw [sideCarrier_eq (active := active) (present := present),
    sideUpwind_eq (active := active) (present := present),
    sideDownwind_eq (active := active) (present := present),
    sideFar_eq (active := active) (present := present), sideIncrement_eq]
  by_cases own : axis = component
  · simp [own]
  · simp only [own, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte,
      velocityGrid, stepUp, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    split_ifs <;> simp_all

/-- **The flux through the upper side** of the specification is that of `MomentumFlux`. -/
theorem upperFlux_eq :
    upperFlux grid velocity present component place axis =
      (velocityGrid grid velocity active present).upperFlux component place axis := by
  unfold upperFlux VelocityGrid.upperFlux endFlux VelocityGrid.throughEnd
  rw [faceCount_velocityGrid, sideFlux_eq (active := active)]
  rfl

/-- **The flux through the lower side** of the specification is that of `MomentumFlux`. -/
theorem lowerFlux_eq :
    lowerFlux grid velocity present component place axis =
      (velocityGrid grid velocity active present).lowerFlux component place axis := by
  unfold lowerFlux VelocityGrid.lowerFlux endFlux VelocityGrid.throughEnd
  rw [sideFlux_eq (active := active)]
  rfl

/-- **What an axis adds** in the specification is the difference of the fluxes of
`MomentumFlux` over the spacing. -/
theorem convectionAxis_eq :
    convectionAxis grid velocity present component place axis =
      ((velocityGrid grid velocity active present).upperFlux component place axis -
        (velocityGrid grid velocity active present).lowerFlux component place axis) /
        grid.spacing axis := by
  rw [convectionAxis, upperFlux_eq (active := active), lowerFlux_eq (active := active)]

/-- **The specification is the divergence of the momentum flux.** Over `ℝ`, at every face of
every component, the convective term the kernels are tested against is `convectionValue` of
`MomentumFlux` at the face's place. -/
theorem convection_eq_convectionValue (i : grid.shape.Faces component) :
    convection grid velocity active present component i =
      (velocityGrid grid velocity active present).convectionValue component
        (coordinate i) := by
  unfold convection VelocityGrid.convectionValue
  have same_active : (velocityGrid grid velocity active present).active component
      (coordinate i) ↔ active component i = true := by
    simp only [velocityGrid, readFace_coordinate]
  by_cases active_i : active component i = true
  · have grid_active := same_active.mpr active_i
    simp only [active_i, grid_active, ↓reduceIte, axes, List.foldl_cons, List.foldl_nil,
      Fin.sum_univ_three, VelocityGrid.axisTerm, convectionStep,
      convectionAxis_eq (active := active), dimensions_velocityGrid, h_velocityGrid]
    by_cases deep0 : grid.shape.dim 0 = 1 <;> by_cases deep1 : grid.shape.dim 1 = 1 <;>
      by_cases deep2 : grid.shape.dim 2 = 1 <;>
      simp only [deep0, deep1, deep2, ↓reduceIte] <;> ring
  · have grid_inactive : ¬ (velocityGrid grid velocity active present).active component
        (coordinate i) := fun held => active_i (same_active.mp held)
    simp only [active_i, grid_inactive, Bool.false_eq_true, ↓reduceIte]

/-- **The fluxes of the specification telescope.** Over a run of faces of a row along an axis
more than one site deep, what the axis adds sums to the flux through the two sides that bound
the run, over the spacing: the sides between its faces cancel. -/
theorem sum_Ico_convectionAxis {first last : ℕ} (ordered : first ≤ last)
    (inside : last < grid.shape.faceDim component axis) :
    ∑ k ∈ Finset.Ico first (last + 1),
        convectionAxis grid velocity present component (rowFace place axis k) axis =
      (upperFlux grid velocity present component (rowFace place axis last) axis -
        lowerFlux grid velocity present component (rowFace place axis first) axis) /
        grid.spacing axis := by
  simp only [convectionAxis_eq (active := present), upperFlux_eq (active := present),
    lowerFlux_eq (active := present)]
  rw [← Finset.sum_div, VelocityGrid.sum_Ico_fluxDifference ordered
    (by rwa [faceCount_velocityGrid])]

/-- **A row across the component's axis gains nothing**: over all of its faces, what the axis
adds sums to zero, the edge of the grid carrying nothing at both ends. -/
theorem sum_range_convectionAxis_of_crossing (crossing : axis ≠ component) :
    ∑ k ∈ Finset.range (grid.shape.faceDim component axis),
        convectionAxis grid velocity present component (rowFace place axis k) axis = 0 := by
  simp only [convectionAxis_eq (active := present)]
  rw [← Finset.sum_div, ← faceCount_velocityGrid (velocity := velocity) (active := present)
      (present := present),
    VelocityGrid.sum_range_fluxDifference_of_crossing crossing, zero_div]

/-- **A uniform stream in the interior of a flow with no divergence is not accelerated.** Where
a face is interior, holds the velocity of each neighbor of its component, and the two sites
beside it have no divergence, the specification returns zero. -/
theorem convection_eq_zero_of_isInterior (i : grid.shape.Faces component)
    (interior : (velocityGrid grid velocity active present).IsInterior component
      (coordinate i))
    (uniform_above : ∀ axis, readFace velocity 0 component (stepUp (coordinate i) axis) =
      velocity component i)
    (uniform_below : ∀ axis, readFace velocity 0 component (stepDown (coordinate i) axis) =
      velocity component i)
    (no_divergence_below : (velocityGrid grid velocity active present).siteDivergence
      (stepDown (coordinate i) component) = 0)
    (no_divergence_above :
      (velocityGrid grid velocity active present).siteDivergence (coordinate i) = 0) :
    convection grid velocity active present component i = 0 := by
  rw [convection_eq_convectionValue]
  refine VelocityGrid.convectionValue_eq_zero_of_isInterior interior (fun axis => ?_)
    (fun axis => ?_) no_divergence_below no_divergence_above
  · have uniform := uniform_above axis
    rw [← readFace_coordinate velocity 0] at uniform
    exact uniform
  · have uniform := uniform_below axis
    rw [← readFace_coordinate velocity 0] at uniform
    exact uniform

end Flow.Kernels

end MicroSimulator
