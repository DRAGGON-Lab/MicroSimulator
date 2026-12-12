module

public import MicroSimulator.Flow.Kernels.Depth.Operator.Spec /- Flow.Kernels.depthOperator -/
public import MicroSimulator.Flow.Kernels.Depth.Velocity.Spec /- Flow.Kernels.depthVelocity -/
public import MicroSimulator.Flow.Scheme.Depth.FaceFlux /- shallowFaceFlux, harmonicMean -/

/-!
# The velocity of the specification conserves what the operator balances

`Flow.Kernels.depthVelocity` specifies the velocity the depth-averaged solver reconstructs on every
face, over any arithmetic, as the kernels evaluate it. The solver relies on two things of it,
which this module proves over `ℝ`.

On a face between two sites it is the flux of the shallow solver, `shallowFaceFlux` of
`Flow.Scheme.Depth.FaceFlux` with no force of cells,

  `depthVelocity c f = -m_f (p_above - p_below) / h`,   `m_f = 2 a b / (a + b)`,

so the momentum balance of a run of columns there holds of the specification.

What the velocity carries out of a site through its six faces, each over the spacing of its
axis, is the site's *outflow*, the discrete divergence of the velocity,

  `Σ_d s_d v(face of t in d) / h_d`,

with `s_d` one for the face above the site and minus one for the face below. Across a face to a
neighbor `j` a direction carries `m_f / h² (p_t - p_j)`, a slot of the operator. Across a face of
the grid's boundary it carries `β_d (p_t - p_d)`, for the pressure `p_d` beyond the face and its
*boundary coefficient* `β_d = -s_d c_d / h_d`. The assembly gives an open face below a site the
conductance `2 m_t / h_d` and one above it `-2 m_t / h_d`, so on either `β_d = 2 m_t / h_d²`, and
a closed face has none. So where the buffers are those the assembly
of `DepthAveragedFlowSystem` in `cpp/core/flow_depth_system.hpp` hands the solver, `IsAssembled`,
the outflow of every active site is

  `depthOperator p - Σ_d β_d p_d`,

the depth-averaged operator at the site less the part of the right side the boundary pressures
give. The velocity reconstructed from a pressure that solves the system therefore carries out of
each site exactly the source the right side states: it conserves volume where the solve does.

The conditions are what the assembly computes, in exact arithmetic; the conductances it hands the
solver are rounded to binary32, so the engine meets the two that fix them up to rounding. The
input is the pressure at each active site's site; a slot names the active site a step away, with
the harmonic mean of the two mobilities; a step to a site that is not active crosses a face of no
mobility; and each active site's boundary conductance is the sum of its boundary coefficients.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine _root_.MicroSimulator.Lattice

/-- **The face mobility is the harmonic mean** of `PressureGrid`. -/
theorem faceMobility_eq_harmonicMean (a b : ℝ) : faceMobility a b = harmonicMean a b :=
  rfl

variable {grid : Grid ℝ} (pressure mobility : SiteField grid.shape ℝ)
  (faceConductance facePressure : FaceField grid.shape ℝ)

/-- **Between two sites the velocity is the shallow flux**, `shallowFaceFlux` with no force of
cells. -/
theorem depthVelocity_eq_shallowFaceFlux {component : Fin 3} {i : grid.shape.Faces component}
    {lower upper : grid.shape.Sites} (below : grid.shape.lowerSite component i = some lower)
    (above : grid.shape.upperSite component i = some upper) :
    depthVelocity grid pressure mobility faceConductance facePressure component i =
      shallowFaceFlux (grid.spacing component) (mobility lower) (mobility upper)
        (pressure lower) (pressure upper) 0 0 := by
  simp only [depthVelocity, below, above, shallowFaceFlux, faceMobility_eq_harmonicMean]
  ring

/-- **The outward sign of a direction**: one for the face above a site, minus one for the face
below. -/
def outwardSign (d : Direction) : ℝ :=
  if d.2 then 1 else -1

/-- **The outflow of a site**: what the velocity carries out of it through its six faces, each
over the spacing of its axis. -/
noncomputable def depthOutflow (t : grid.shape.Sites) : ℝ :=
  ∑ d : Direction, outwardSign d *
    depthVelocity grid pressure mobility faceConductance facePressure d.1
      (grid.shape.siteFace d.1 t d.2) / grid.spacing d.1

/-- **The boundary coefficient of a direction** of a site: where the step leaves the grid,
`-s_d c_d / h_d` for the conductance `c_d` of the face, and zero where it reaches a site. -/
noncomputable def boundaryCoefficient (t : grid.shape.Sites) (d : Direction) : ℝ :=
  match shift t d.1 d.2 with
  | some _ => 0
  | none =>
    -outwardSign d * faceConductance d.1 (grid.shape.siteFace d.1 t d.2) / grid.spacing d.1

/-- **What one direction carries out of a site**: across a face to a neighbor, the face mobility
over the square of the spacing times the fall of the pressure; across a face of the grid's
boundary, the boundary coefficient times the fall to the pressure beyond it. -/
theorem outward_depthVelocity (t : grid.shape.Sites) (d : Direction) :
    outwardSign d *
        depthVelocity grid pressure mobility faceConductance facePressure d.1
          (grid.shape.siteFace d.1 t d.2) / grid.spacing d.1 =
      match shift t d.1 d.2 with
      | some j => harmonicMean (mobility t) (mobility j) * grid.inverseSpacingSquared d.1 *
          (pressure t - pressure j)
      | none => boundaryCoefficient faceConductance t d *
          (pressure t - facePressure d.1 (grid.shape.siteFace d.1 t d.2)) := by
  obtain ⟨component, up⟩ := d
  cases up
  · have below := grid.shape.lowerSite_lowerFace component t
    have above := grid.shape.upperSite_lowerFace component t
    simp only [Shape.siteFace, Bool.false_eq_true, ↓reduceIte] at below above ⊢
    simp only [boundaryCoefficient, Shape.siteFace, Bool.false_eq_true, ↓reduceIte]
    cases moved : shift t component false with
    | some j =>
      rw [moved] at below
      simp only [depthVelocity, below, above, outwardSign, Bool.false_eq_true, ↓reduceIte,
        faceMobility_eq_harmonicMean, harmonicMean_comm (a := mobility j),
        Grid.inverseSpacingSquared]
      ring
    | none =>
      rw [moved] at below
      simp only [depthVelocity, below, above, exteriorVelocity, outwardSign, Bool.false_eq_true,
        ↓reduceIte]
      ring
  · have below := grid.shape.lowerSite_upperFace component t
    have above := grid.shape.upperSite_upperFace component t
    simp only [Shape.siteFace, ↓reduceIte] at below above ⊢
    simp only [boundaryCoefficient, Shape.siteFace, ↓reduceIte]
    cases moved : shift t component true with
    | some j =>
      rw [moved] at above
      simp only [depthVelocity, below, above, outwardSign, ↓reduceIte,
        faceMobility_eq_harmonicMean, Grid.inverseSpacingSquared]
      ring
    | none =>
      rw [moved] at above
      simp only [depthVelocity, below, above, exteriorVelocity, outwardSign, ↓reduceIte]
      ring

/-- **The depth-averaged operator as a sum over the directions**, over `ℝ`: the boundary term,
and for each slot that names a neighbor, its conductance over the square of the spacing times
the difference. -/
theorem depthOperator_eq_sum {n : ℕ} (input : Fin n → ℝ)
    (neighbor : Fin n → Direction → Option (Fin n)) (conductance : Fin n → Direction → ℝ)
    (boundaryConductance : Fin n → ℝ) (i : Fin n) :
    depthOperator grid input neighbor conductance boundaryConductance i =
      boundaryConductance i * input i + ∑ d : Direction,
        match neighbor i d with
        | none => 0
        | some j => conductance i d * grid.inverseSpacingSquared d.1 * (input i - input j) := by
  have step : ∀ (value : ℝ) (d : Direction),
      depthStep grid input neighbor conductance i value d = value +
        match neighbor i d with
        | none => 0
        | some j => conductance i d * grid.inverseSpacingSquared d.1 * (input i - input j) := by
    intro value d
    unfold depthStep
    cases neighbor i d <;> simp
  simp only [depthOperator, directions, List.foldl_cons, List.foldl_nil, step,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  ring

/-- **The buffers the assembly hands the depth-averaged solver**, related to the grid: the input
is the pressure at each active site's site; a slot names the active site a step away, with the
harmonic mean of the two mobilities; a step to a site that is not active crosses a face of no
mobility; and the boundary conductance of an active site is the sum of its boundary
coefficients. -/
structure IsAssembled {n : ℕ} (site : Fin n → grid.shape.Sites) (input : Fin n → ℝ)
    (neighbor : Fin n → Direction → Option (Fin n)) (conductance : Fin n → Direction → ℝ)
    (boundaryConductance : Fin n → ℝ) : Prop where
  /-- the input is the pressure at each active site's site -/
  input_eq : ∀ i, input i = pressure (site i)
  /-- a slot names the active site a step away -/
  shift_of_neighbor : ∀ i d j, neighbor i d = some j → shift (site i) d.1 d.2 = some (site j)
  /-- with the harmonic mean of the two mobilities -/
  conductance_eq : ∀ i d j, neighbor i d = some j →
    conductance i d = harmonicMean (mobility (site i)) (mobility (site j))
  /-- a step to a site that is not active crosses a face of no mobility -/
  closed_of_inactive : ∀ i d t, neighbor i d = none → shift (site i) d.1 d.2 = some t →
    harmonicMean (mobility (site i)) (mobility t) = 0
  /-- the boundary conductance is the sum of the boundary coefficients -/
  boundary_eq : ∀ i, boundaryConductance i = ∑ d, boundaryCoefficient faceConductance (site i) d

include pressure mobility in
/-- **The velocity conserves what the operator balances.** Where the buffers are those the
assembly hands the solver, the outflow of the velocity from each active site is the
depth-averaged operator at it, less the boundary coefficients times the pressures beyond the
faces of the grid's boundary. -/
theorem depthOutflow_eq {n : ℕ} {site : Fin n → grid.shape.Sites} {input : Fin n → ℝ}
    {neighbor : Fin n → Direction → Option (Fin n)} {conductance : Fin n → Direction → ℝ}
    {boundaryConductance : Fin n → ℝ}
    (assembled : IsAssembled pressure mobility faceConductance site input neighbor conductance
      boundaryConductance)
    (i : Fin n) :
    depthOutflow pressure mobility faceConductance facePressure (site i) =
      depthOperator grid input neighbor conductance boundaryConductance i -
        ∑ d, boundaryCoefficient faceConductance (site i) d *
          facePressure d.1 (grid.shape.siteFace d.1 (site i) d.2) := by
  have term : ∀ d : Direction,
      outwardSign d *
          depthVelocity grid pressure mobility faceConductance facePressure d.1
            (grid.shape.siteFace d.1 (site i) d.2) / grid.spacing d.1 =
        (match neighbor i d with
          | none => 0
          | some j => conductance i d * grid.inverseSpacingSquared d.1 * (input i - input j)) +
          boundaryCoefficient faceConductance (site i) d *
            (pressure (site i) - facePressure d.1 (grid.shape.siteFace d.1 (site i) d.2)) := by
    intro d
    rw [outward_depthVelocity]
    cases named : neighbor i d with
    | some j =>
      have moved := assembled.shift_of_neighbor i d j named
      simp only [moved, boundaryCoefficient, assembled.conductance_eq i d j named,
        assembled.input_eq]
      ring
    | none =>
      cases moved : shift (site i) d.1 d.2 with
      | some t =>
        simp only [assembled.closed_of_inactive i d t named moved, boundaryCoefficient, moved]
        ring
      | none =>
        simp only [boundaryCoefficient, moved]
        ring
  unfold depthOutflow
  rw [Finset.sum_congr rfl fun d _ => term d, Finset.sum_add_distrib, depthOperator_eq_sum,
    assembled.boundary_eq, assembled.input_eq]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

end Flow.Kernels

end MicroSimulator
