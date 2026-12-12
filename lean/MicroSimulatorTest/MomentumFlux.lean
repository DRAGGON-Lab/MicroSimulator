import MicroSimulator.Flow.Scheme.Resolved.MomentumFlux

/-!
# The momentum flux

The momentum flux of a flow with inertia, used from outside the library.
-/

open MicroSimulator Numerics VelocityGrid

/-- The kernel's increment is the van Leer increment. -/
example (upwind downwind far : ℝ) :
    limitedIncrement upwind downwind far = vanLeerIncrement upwind downwind far :=
  limitedIncrement_eq_vanLeerIncrement upwind downwind far

/-- The value of a side is a van Leer face value. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3) :
    grid.sideValue component face axis =
      vanLeerFaceValue (grid.upwindValue component face axis)
        (grid.downwindValue component face axis) (grid.farValue component face axis) :=
  sideValue_eq_vanLeerFaceValue

/-- The value of a side lies between the velocities of its two faces. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3) :
    grid.sideValue component face axis ∈
      Set.uIcc (grid.velocity component face) (grid.velocity component (stepUp face axis)) :=
  sideValue_mem_uIcc

/-- A wall carries nothing. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    (wall : grid.OnWall component face axis) : grid.momentumFlux component face axis = 0 :=
  momentumFlux_of_onWall wall

/-- The edge of the grid carries nothing across the component's axis. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    (crossing : axis ≠ component) (last : ¬ face axis + 1 < grid.faceCount component axis) :
    grid.upperFlux component face axis = 0 :=
  upperFlux_of_last crossing last

/-- The edge of the grid carries nothing across the component's axis. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    (crossing : axis ≠ component) (first : face axis = 0) :
    grid.lowerFlux component face axis = 0 :=
  lowerFlux_of_first crossing first

/-- A side has one flux. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    (inside : face axis + 1 < grid.faceCount component axis) :
    grid.lowerFlux component (stepUp face axis) axis = grid.upperFlux component face axis :=
  lowerFlux_stepUp inside

/-- The momentum flux telescopes over a run of faces. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    {first last : ℕ} (ordered : first ≤ last) (inside : last < grid.faceCount component axis) :
    ∑ i ∈ Finset.Ico first (last + 1),
        (grid.upperFlux component (rowFace face axis i) axis
          - grid.lowerFlux component (rowFace face axis i) axis) =
      grid.upperFlux component (rowFace face axis last) axis
        - grid.lowerFlux component (rowFace face axis first) axis :=
  sum_Ico_fluxDifference ordered inside

/-- A row across the component's axis gains nothing. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    (crossing : axis ≠ component) :
    ∑ i ∈ Finset.range (grid.faceCount component axis),
        (grid.upperFlux component (rowFace face axis i) axis
          - grid.lowerFlux component (rowFace face axis i) axis) = 0 :=
  sum_range_fluxDifference_of_crossing crossing

/-- A row along the component's axis gains what its two ends carry. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    (own : axis = component) :
    ∑ i ∈ Finset.range (grid.faceCount component axis),
        (grid.upperFlux component (rowFace face axis i) axis
          - grid.lowerFlux component (rowFace face axis i) axis) =
      grid.velocity component (rowFace face axis (grid.dimensions axis)) ^ 2
        - grid.velocity component (rowFace face axis 0) ^ 2 :=
  sum_range_fluxDifference_of_own own

/-- A run between two walls gains nothing. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)
    {first last : ℕ} (ordered : first ≤ last) (inside : last < grid.faceCount component axis)
    (closed_below : grid.lowerFlux component (rowFace face axis first) axis = 0)
    (closed_above : grid.upperFlux component (rowFace face axis last) axis = 0) :
    ∑ i ∈ Finset.Ico first (last + 1),
      grid.axisTerm component (rowFace face axis i) axis = 0 :=
  sum_Ico_axisTerm_of_closed ordered inside closed_below closed_above

/-- In a uniform stream the kernel returns the velocity times the divergence of the advecting
velocities. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ)
    (carries : grid.active component face)
    (uniform_above : ∀ axis, grid.dimensions axis ≠ 1 →
      face axis + 1 < grid.faceCount component axis →
      grid.velocity component (stepUp face axis) = grid.velocity component face)
    (uniform_below : ∀ axis, grid.dimensions axis ≠ 1 → 0 < face axis →
      grid.velocity component (stepDown face axis) = grid.velocity component face) :
    grid.convectionValue component face =
      grid.velocity component face * grid.carrierDivergence component face :=
  convectionValue_of_uniform carries uniform_above uniform_below

/-- A uniform stream is not accelerated where the advecting velocities have no divergence. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ)
    (uniform_above : ∀ axis, grid.dimensions axis ≠ 1 →
      face axis + 1 < grid.faceCount component axis →
      grid.velocity component (stepUp face axis) = grid.velocity component face)
    (uniform_below : ∀ axis, grid.dimensions axis ≠ 1 → 0 < face axis →
      grid.velocity component (stepDown face axis) = grid.velocity component face)
    (no_divergence : grid.carrierDivergence component face = 0) :
    grid.convectionValue component face = 0 :=
  convectionValue_eq_zero_of_uniform uniform_above uniform_below no_divergence

/-- In the interior, the advecting velocities diverge as the velocity does. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ)
    (interior : grid.IsInterior component face) :
    grid.carrierDivergence component face =
      1 / 2 * (grid.siteDivergence (stepDown face component) + grid.siteDivergence face) :=
  carrierDivergence_of_isInterior interior

/-- A uniform stream in the interior of a flow with no divergence is not accelerated. -/
example (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ)
    (interior : grid.IsInterior component face)
    (uniform_above : ∀ axis, grid.velocity component (stepUp face axis) =
      grid.velocity component face)
    (uniform_below : ∀ axis, grid.velocity component (stepDown face axis) =
      grid.velocity component face)
    (no_divergence_below : grid.siteDivergence (stepDown face component) = 0)
    (no_divergence_above : grid.siteDivergence face = 0) :
    grid.convectionValue component face = 0 :=
  convectionValue_eq_zero_of_isInterior interior uniform_above uniform_below no_divergence_below
    no_divergence_above
