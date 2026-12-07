module

public import MicroSimulator.Scheme.Transport.VanLeer /- vanLeerFaceValue -/
public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_Ico_succ_top -/
public import Mathlib.Algebra.BigOperators.Ring.Finset /- Finset.mul_sum -/

/-!
# The momentum flux of a flow with inertia

A fluid that has density carries its own momentum, and a step of a flow with inertia inherits
the divergence of that flux, `∇·(u u)`, from velocities already known. The resolved solver holds
one velocity on each face of the grid, so the flux is evaluated face by face. Each face has a
*control volume*, the grid's shifted half a site along the face's axis, and the control volumes
of two faces of one velocity component that are neighbors along an axis share a *side*.

Through the side above a face along an axis the kernel carries

  `F = a φ`,

the product of an *advecting velocity* `a` and the *value* `φ` the side takes.

* Along the component's own axis, `a` is the mean of the two faces' velocities. Across it, `a`
  is the mean of the velocities, along the crossing axis, of the faces that span the side: those
  above the two sites beside the face, or above the one site an exterior face has.
* `φ` is the velocity of the upwind face with the van Leer increment of `VanLeer`, built from
  the upwind face, the downwind face, and the face one beyond the upwind one. Where there is no
  face beyond, or across the component's axis no face that exists, the upwind face stands for
  it and the increment is zero.
* Across the component's axis, a side between two faces of which one does not exist lies on a
  wall and carries nothing, and so does a side at the edge of the grid. Along the component's
  axis, the side beyond the last face is an open end, and it carries the face's own velocity,
  `u²`.

On a face that carries flow the kernel returns the sum, over the axes along which the grid is
more than one site deep, of

  `(F_upper - F_lower) / h`,

and on every other face zero.

## What is proved

* *The increment is van Leer's.* The kernel forms the ratio `r = behind / ahead` and
  `½ (2 r / (1 + r)) ahead`, where `VanLeer` has `behind · ahead / (behind + ahead)`. They are
  equal over the reals, so the value of a side lies between the velocities of its two faces.
* *A wall carries nothing*, by the kernel's own branches.
* *Conservation.* The side above a face is the side below the next, and the kernel reads the
  same flux for both. The differences `F_upper - F_lower` over any run of faces of a row
  therefore sum to the flux through the two sides that bound the run. Over a whole row across
  the component's axis that is zero, and along it it is `u²` at the last face less `u²` at the
  first.
* *A uniform stream is not accelerated.* Where the velocity of a face equals that of its
  neighbors of the same component, every side carries `a u`, and the kernel returns `u` times
  the divergence of the advecting velocities. In the interior of the fluid, on a grid more than
  one site deep along every axis, that divergence is
  the mean of the divergences of the two sites beside the face, so the kernel returns zero
  where the field has no divergence.

## What is idealized, and what is not proved

Velocities are real numbers, not floating-point ones, and a face is named by its three
coordinates in place of its index in the engine's array. All three axes, the masks and the ends
of the grid are as the kernel has them.

Conservation is stated for the differences of the fluxes. The kernel returns zero on a face
that carries no flow, so a side between a face that carries flow and one that does not gives
its flux to one control volume only, unless it lies on a wall. Along the component's own axis
such a side carries `½ u φ`, which is not zero.

The divergence of the advecting velocities is the plain divergence of the faces. The solver
holds the divergence weighted by what each face passes, as `WeightedContinuity` states it, and
the two agree where every weight is one.

The engine computes the flux of a side in `momentum_flux` and the divergence in
`resolved_flow_convection`, in `cpp/cuda/kernels/flow.cu` and `cpp/metal/kernels/flow.metal`,
and in `momentum_flux` and `convection` in `cpp/core/flow_resolved_system.hpp`.
-/

@[expose] public section

namespace MicroSimulator

/-- **The kernel's limited increment.** What the momentum flux adds to the upwind velocity at a
side, formed from the ratio of the two differences. The engine computes it inside
`momentum_flux`, in `cpp/core/flow_resolved_system.hpp`, `cpp/cuda/kernels/flow.cu`, and
`cpp/metal/kernels/flow.metal`. -/
noncomputable def limitedIncrement (upwind downwind far : ℝ) : ℝ :=
  if downwind - upwind ≠ 0 ∧ 0 < (upwind - far) * (downwind - upwind) then
    1 / 2 * (2 * ((upwind - far) / (downwind - upwind))
      / (1 + (upwind - far) / (downwind - upwind))) * (downwind - upwind)
  else 0

/-- **The kernel's increment is the van Leer increment.** The lemmas of `VanLeer` therefore hold
for the value a side of a control volume takes. -/
theorem limitedIncrement_eq_vanLeerIncrement (upwind downwind far : ℝ) :
    limitedIncrement upwind downwind far = vanLeerIncrement upwind downwind far := by
  unfold limitedIncrement
  by_cases same_sign : 0 < (upwind - far) * (downwind - upwind)
  · rw [vanLeerIncrement_of_same_sign same_sign]
    set behind := upwind - far with behind_def
    set ahead := downwind - upwind with ahead_def
    have ahead_ne_zero : ahead ≠ 0 := by
      rintro ahead_zero
      rw [ahead_zero, mul_zero] at same_sign
      exact lt_irrefl _ same_sign
    have sum_ne_zero : ahead + behind ≠ 0 := by
      rcases mul_pos_iff.mp same_sign with ⟨behind_pos, ahead_pos⟩ | ⟨behind_neg, ahead_neg⟩
      · exact (by linarith : (0 : ℝ) < ahead + behind).ne'
      · exact (by linarith : ahead + behind < 0).ne
    have sum_ne_zero' : behind + ahead ≠ 0 := by rwa [add_comm]
    rw [ite_eq_left ⟨ahead_ne_zero, same_sign⟩]
    field_simp
    ring
  · rw [vanLeerIncrement_of_extremum (not_lt.mp same_sign),
      ite_eq_right (fun both => same_sign both.2)]

/-- A side between two faces of equal velocity adds nothing to the upwind one. -/
theorem limitedIncrement_self (upwind far : ℝ) : limitedIncrement upwind upwind far = 0 := by
  simp [limitedIncrement]

/-- **A step up** from a face or a site, to the next along an axis. -/
def stepUp (face : Fin 3 → ℕ) (axis : Fin 3) : Fin 3 → ℕ :=
  Function.update face axis (face axis + 1)

/-- **A step down** from a face or a site, to the one before it along an axis. -/
def stepDown (face : Fin 3 → ℕ) (axis : Fin 3) : Fin 3 → ℕ :=
  Function.update face axis (face axis - 1)

/-- **The face of a row.** The face that stands at `i` along an axis, in the row through a
given face. -/
def rowFace (face : Fin 3 → ℕ) (axis : Fin 3) (i : ℕ) : Fin 3 → ℕ :=
  Function.update face axis i

section Steps

variable (face : Fin 3 → ℕ) (axis : Fin 3)

/-- A step up raises the coordinate of its axis by one. -/
@[simp]
theorem stepUp_apply_self : stepUp face axis axis = face axis + 1 := by
  simp [stepUp]

/-- A step leaves the coordinates of the other axes alone. -/
@[simp]
theorem stepUp_apply_of_ne {other : Fin 3} (differ : other ≠ axis) :
    stepUp face axis other = face other := by
  simp [stepUp, differ]

/-- A step down lowers the coordinate of its axis by one. -/
@[simp]
theorem stepDown_apply_self : stepDown face axis axis = face axis - 1 := by
  simp [stepDown]

/-- A step leaves the coordinates of the other axes alone. -/
@[simp]
theorem stepDown_apply_of_ne {other : Fin 3} (differ : other ≠ axis) :
    stepDown face axis other = face other := by
  simp [stepDown, differ]

/-- A step up is undone by a step down. -/
@[simp]
theorem stepDown_stepUp : stepDown (stepUp face axis) axis = face := by
  simp [stepUp, stepDown]

variable {face axis} in
/-- A step down is undone by a step up, where there is a face below. -/
theorem stepUp_stepDown (below : 0 < face axis) : stepUp (stepDown face axis) axis = face := by
  simp [stepUp, stepDown, Nat.sub_add_cancel below]

variable {face axis} in
/-- Steps along two axes commute: down one, down another and up the first is down the other. -/
theorem stepUp_stepDown_stepDown {other : Fin 3} (differ : axis ≠ other) (below : 0 < face axis) :
    stepUp (stepDown (stepDown face axis) other) axis = stepDown face other := by
  funext k
  by_cases at_axis : k = axis
  · subst at_axis
    rw [stepUp_apply_self, stepDown_apply_of_ne _ _ differ, stepDown_apply_self,
      stepDown_apply_of_ne _ _ differ, Nat.sub_add_cancel below]
  · rw [stepUp_apply_of_ne _ _ at_axis]
    by_cases at_other : k = other
    · subst at_other
      rw [stepDown_apply_self, stepDown_apply_self, stepDown_apply_of_ne _ _ at_axis]
    · rw [stepDown_apply_of_ne _ _ at_other, stepDown_apply_of_ne _ _ at_other,
        stepDown_apply_of_ne _ _ at_axis]

/-- The face of a row at `i` stands at `i` along the row's axis. -/
@[simp]
theorem rowFace_apply_self (i : ℕ) : rowFace face axis i axis = i := by
  simp [rowFace]

/-- A step up along a row is the row's next face. -/
@[simp]
theorem stepUp_rowFace (i : ℕ) :
    stepUp (rowFace face axis i) axis = rowFace face axis (i + 1) := by
  simp [stepUp, rowFace]

/-- A face is the face of its own row at its own coordinate. -/
@[simp]
theorem rowFace_self : rowFace face axis (face axis) = face := by
  simp [rowFace]

end Steps

/-- **The velocities of a staggered grid**, as the momentum flux reads them: one velocity for
each face of each of the three components, with a face named by its component and its three
coordinates, and the two masks of the faces. -/
structure VelocityGrid where
  /-- the number of sites of the grid along each axis -/
  dimensions : Fin 3 → ℕ
  /-- `h`, the grid spacing along each axis -/
  h : Fin 3 → ℝ
  /-- the velocity on each face of each component -/
  velocity : Fin 3 → (Fin 3 → ℕ) → ℝ
  /-- the faces that exist: those that fluid touches -/
  present : Fin 3 → (Fin 3 → ℕ) → Prop
  /-- the faces that carry flow -/
  active : Fin 3 → (Fin 3 → ℕ) → Prop
  /-- whether a face exists can be decided -/
  [decidablePresent : ∀ component, DecidablePred (present component)]
  /-- whether a face carries flow can be decided -/
  [decidableActive : ∀ component, DecidablePred (active component)]

namespace VelocityGrid

attribute [instance] VelocityGrid.decidablePresent VelocityGrid.decidableActive

variable (grid : VelocityGrid) (component : Fin 3) (face : Fin 3 → ℕ) (axis : Fin 3)

/-- **The faces of a component along an axis**: one more than the sites along the component's
own axis, and as many as the sites across it. -/
def faceCount : ℕ :=
  if axis = component then grid.dimensions axis + 1 else grid.dimensions axis

/-- **The advecting velocity** through the side above a face. Along the component's own axis,
the mean of the velocities of the two faces. Across it, the mean of the velocities along the
crossing axis of the faces that span the side: those above the two sites beside the face, or
above the one site an exterior face has. The engine computes it as `carrier` inside
`momentum_flux`, in `cpp/core/flow_resolved_system.hpp`, `cpp/cuda/kernels/flow.cu`, and
`cpp/metal/kernels/flow.metal`. -/
noncomputable def carrier : ℝ :=
  if axis = component then
    1 / 2 * (grid.velocity component face + grid.velocity component (stepUp face axis))
  else
    ((if 0 < face component then grid.velocity axis (stepUp (stepDown face component) axis)
        else 0)
      + (if face component < grid.dimensions component then grid.velocity axis (stepUp face axis)
        else 0))
      / ((if 0 < face component then 1 else 0)
        + (if face component < grid.dimensions component then 1 else 0))

/-- **The upwind velocity** of the side above a face: the face's own where the advecting
velocity is not negative, and the next face's otherwise. -/
noncomputable def upwindValue : ℝ :=
  if 0 ≤ grid.carrier component face axis then grid.velocity component face
  else grid.velocity component (stepUp face axis)

/-- **The downwind velocity** of the side above a face. -/
noncomputable def downwindValue : ℝ :=
  if 0 ≤ grid.carrier component face axis then grid.velocity component (stepUp face axis)
  else grid.velocity component face

/-- **The velocity beyond the upwind face**, one face further against the advecting velocity.
Where the row has no such face, or across the component's axis no such face that exists, the
upwind velocity stands for it. -/
noncomputable def farValue : ℝ :=
  if 0 ≤ grid.carrier component face axis then
    if 0 < face axis then
      if axis = component ∨ grid.present component (stepDown face axis) then
        grid.velocity component (stepDown face axis)
      else grid.upwindValue component face axis
    else grid.upwindValue component face axis
  else
    if face axis + 1 + 1 < grid.faceCount component axis then
      if axis = component ∨ grid.present component (stepUp (stepUp face axis) axis) then
        grid.velocity component (stepUp (stepUp face axis) axis)
      else grid.upwindValue component face axis
    else grid.upwindValue component face axis

/-- **The value a side takes**: the upwind velocity with the kernel's limited increment. -/
noncomputable def sideValue : ℝ :=
  grid.upwindValue component face axis
    + limitedIncrement (grid.upwindValue component face axis)
        (grid.downwindValue component face axis) (grid.farValue component face axis)

/-- **A side on a wall.** Across the component's axis, a wall lies between two faces unless
fluid touches both. -/
def OnWall : Prop :=
  axis ≠ component ∧
    (¬ grid.present component face ∨ ¬ grid.present component (stepUp face axis))

instance : Decidable (grid.OnWall component face axis) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The momentum flux** through the side that the control volume of a face shares with that
of the next face along an axis: what the velocity of the component carries of itself. The
engine computes it as `momentum_flux`, in `cpp/core/flow_resolved_system.hpp`,
`cpp/cuda/kernels/flow.cu`, and `cpp/metal/kernels/flow.metal`. -/
noncomputable def momentumFlux : ℝ :=
  if axis = component then
    grid.carrier component face axis * grid.sideValue component face axis
  else if ¬ grid.present component face ∨ ¬ grid.present component (stepUp face axis) then 0
  else grid.carrier component face axis * grid.sideValue component face axis

/-- **What the end of a row carries**: along the component's own axis, an open face carries its
own velocity in or out, and across it the edge of the grid carries nothing. -/
def throughEnd : ℝ :=
  if axis = component then grid.velocity component face * grid.velocity component face else 0

/-- **The flux through the upper side** of a face's control volume along an axis. -/
noncomputable def upperFlux : ℝ :=
  if face axis + 1 < grid.faceCount component axis then grid.momentumFlux component face axis
  else grid.throughEnd component face axis

/-- **The flux through the lower side** of a face's control volume along an axis. -/
noncomputable def lowerFlux : ℝ :=
  if 0 < face axis then grid.momentumFlux component (stepDown face axis) axis
  else grid.throughEnd component face axis

/-- **What an axis adds to the divergence of the momentum flux** at a face: the difference of
the fluxes through the two sides over the spacing, and nothing along an axis one site deep. -/
noncomputable def axisTerm : ℝ :=
  if grid.dimensions axis = 1 then 0
  else (grid.upperFlux component face axis - grid.lowerFlux component face axis) / grid.h axis

/-- **The divergence of the momentum flux**, `∇·(u u)`, at a face: the sum of what each axis
adds on a face that carries flow, and zero on any other face. The engine computes it as
`resolved_flow_convection`, in `cpp/cuda/kernels/flow.cu` and `cpp/metal/kernels/flow.metal`,
and as `convection`, over the fluxes of `momentum_flux`, in
`cpp/core/flow_resolved_system.hpp`. -/
noncomputable def convectionValue : ℝ :=
  if grid.active component face then ∑ axis : Fin 3, grid.axisTerm component face axis else 0

/-- **The advecting velocity of a side as the flux uses it**: the advecting velocity, and zero
on a wall. -/
noncomputable def sideCarrier : ℝ :=
  if grid.OnWall component face axis then 0 else grid.carrier component face axis

/-- **The advecting velocity through the upper side** of a face's control volume, with what the
end of a row carries: the face's own velocity along the component's axis, and nothing across
it. -/
noncomputable def upperCarrier : ℝ :=
  if face axis + 1 < grid.faceCount component axis then grid.sideCarrier component face axis
  else if axis = component then grid.velocity component face else 0

/-- **The advecting velocity through the lower side** of a face's control volume. -/
noncomputable def lowerCarrier : ℝ :=
  if 0 < face axis then grid.sideCarrier component (stepDown face axis) axis
  else if axis = component then grid.velocity component face else 0

/-- **The divergence of the advecting velocities** over a face's control volume, along the axes
the kernel sums over. -/
noncomputable def carrierDivergence : ℝ :=
  ∑ axis : Fin 3,
    if grid.dimensions axis = 1 then 0
    else (grid.upperCarrier component face axis - grid.lowerCarrier component face axis)
      / grid.h axis

/-- **The divergence of the velocity at a site**: what its six faces carry out of it. -/
noncomputable def siteDivergence (site : Fin 3 → ℕ) : ℝ :=
  ∑ axis : Fin 3,
    (grid.velocity axis (stepUp site axis) - grid.velocity axis site) / grid.h axis

/-- **A face in the interior of the fluid**: every axis is more than one site deep, the face
has a site on both sides, and across its axis it has a neighbor on both sides that exists and
is no exterior face. -/
structure IsInterior : Prop where
  /-- every axis is more than one site deep -/
  deep : ∀ axis, grid.dimensions axis ≠ 1
  /-- the face has a site below it -/
  site_below : 0 < face component
  /-- the face has a site above it -/
  site_above : face component < grid.dimensions component
  /-- the face exists -/
  present_self : grid.present component face
  /-- across its axis the face has a face below it -/
  face_below : ∀ axis, axis ≠ component → 0 < face axis
  /-- across its axis the face has a face above it -/
  face_above : ∀ axis, axis ≠ component → face axis + 1 < grid.dimensions axis
  /-- the face below it exists -/
  present_below : ∀ axis, axis ≠ component → grid.present component (stepDown face axis)
  /-- the face above it exists -/
  present_above : ∀ axis, axis ≠ component → grid.present component (stepUp face axis)

variable {grid component face axis}

/-! ### The value of a side -/

/-- **The value of a side is a van Leer face value**, of the upwind velocity, the downwind
velocity and the velocity beyond the upwind face. It carries every lemma of `VanLeer` over to
the momentum flux. -/
theorem sideValue_eq_vanLeerFaceValue :
    grid.sideValue component face axis =
      vanLeerFaceValue (grid.upwindValue component face axis)
        (grid.downwindValue component face axis) (grid.farValue component face axis) := by
  rw [sideValue, limitedIncrement_eq_vanLeerIncrement, vanLeerFaceValue]

/-- **No new extremum.** The value a side takes lies between the velocities of the two faces
whose control volumes share it, so the flux carries no velocity that neither face holds. -/
theorem sideValue_mem_uIcc :
    grid.sideValue component face axis ∈
      Set.uIcc (grid.velocity component face) (grid.velocity component (stepUp face axis)) := by
  rw [sideValue_eq_vanLeerFaceValue]
  unfold upwindValue downwindValue
  by_cases forward : 0 ≤ grid.carrier component face axis
  · simp only [forward, ↓reduceIte]
    exact vanLeerFaceValue_mem_uIcc
  · simp only [forward, ↓reduceIte]
    rw [Set.uIcc_comm]
    exact vanLeerFaceValue_mem_uIcc

/-- **Between two faces of equal velocity a side takes that velocity.** It is why a uniform
stream is carried unchanged. -/
theorem sideValue_of_eq
    (uniform : grid.velocity component (stepUp face axis) = grid.velocity component face) :
    grid.sideValue component face axis = grid.velocity component face := by
  have upwind_eq : grid.upwindValue component face axis = grid.velocity component face := by
    unfold upwindValue
    split_ifs
    · rfl
    · exact uniform
  have downwind_eq : grid.downwindValue component face axis = grid.velocity component face := by
    unfold downwindValue
    split_ifs
    · exact uniform
    · rfl
  rw [sideValue, upwind_eq, downwind_eq, limitedIncrement_self, add_zero]

/-! ### Walls -/

/-- **The flux is the advecting velocity times the value of the side**, with no advecting
velocity on a wall. -/
theorem momentumFlux_eq_sideCarrier_mul :
    grid.momentumFlux component face axis =
      grid.sideCarrier component face axis * grid.sideValue component face axis := by
  unfold momentumFlux sideCarrier OnWall
  by_cases own : axis = component
  · simp [own]
  · by_cases wall : ¬ grid.present component face ∨ ¬ grid.present component (stepUp face axis)
    · simp [own, wall]
    · simp [own, wall]

/-- **A wall carries nothing.** Across the component's axis, the flux through a side between
two faces of which one does not exist is zero, whatever the velocities are. -/
theorem momentumFlux_of_onWall (wall : grid.OnWall component face axis) :
    grid.momentumFlux component face axis = 0 := by
  rw [momentumFlux_eq_sideCarrier_mul, sideCarrier, ite_eq_left wall, zero_mul]

/-- **The edge of the grid carries nothing** across the component's axis: the upper side of the
last face of a row. -/
theorem upperFlux_of_last (crossing : axis ≠ component)
    (last : ¬ face axis + 1 < grid.faceCount component axis) :
    grid.upperFlux component face axis = 0 := by
  rw [upperFlux, ite_eq_right last, throughEnd, ite_eq_right crossing]

/-- **The edge of the grid carries nothing** across the component's axis: the lower side of the
first face of a row. -/
theorem lowerFlux_of_first (crossing : axis ≠ component) (first : face axis = 0) :
    grid.lowerFlux component face axis = 0 := by
  rw [lowerFlux, ite_eq_right (by omega), throughEnd, ite_eq_right crossing]

/-- **A wall above a face carries nothing** into or out of its control volume. -/
theorem upperFlux_of_onWall (wall : grid.OnWall component face axis) :
    grid.upperFlux component face axis = 0 := by
  unfold upperFlux
  split_ifs
  · exact momentumFlux_of_onWall wall
  · rw [throughEnd, ite_eq_right wall.1]

/-- **A wall below a face carries nothing** into or out of its control volume. -/
theorem lowerFlux_of_onWall (wall : grid.OnWall component (stepDown face axis) axis) :
    grid.lowerFlux component face axis = 0 := by
  unfold lowerFlux
  split_ifs
  · exact momentumFlux_of_onWall wall
  · rw [throughEnd, ite_eq_right wall.1]

/-! ### Conservation -/

/-- **A side has one flux.** The lower side of the next face is the upper side of this one, and
the kernel reads the same flux for both: what leaves one control volume enters the other. -/
theorem lowerFlux_stepUp (inside : face axis + 1 < grid.faceCount component axis) :
    grid.lowerFlux component (stepUp face axis) axis = grid.upperFlux component face axis := by
  rw [lowerFlux, upperFlux, ite_eq_left inside, ite_eq_left (by simp), stepDown_stepUp]

/-- **The momentum flux telescopes.** Over a run of faces of a row, the differences of the
fluxes through the upper and lower sides sum to the flux through the two sides that bound the
run: the sides between its faces cancel. The sum is over the flux differences themselves. The
kernel's caller returns zero on a face that carries no flow, so on a grid with such faces this
is not a statement about the sum of what the kernel returns. -/
theorem sum_Ico_fluxDifference {first last : ℕ} (ordered : first ≤ last)
    (inside : last < grid.faceCount component axis) :
    ∑ i ∈ Finset.Ico first (last + 1),
        (grid.upperFlux component (rowFace face axis i) axis
          - grid.lowerFlux component (rowFace face axis i) axis) =
      grid.upperFlux component (rowFace face axis last) axis
        - grid.lowerFlux component (rowFace face axis first) axis := by
  induction last, ordered using Nat.le_induction with
  | base => simp
  | succ last ordered sum_to_last =>
    have shared := lowerFlux_stepUp (grid := grid) (component := component)
      (face := rowFace face axis last) (axis := axis) (by simpa using inside)
    rw [stepUp_rowFace] at shared
    rw [Finset.sum_Ico_succ_top (by omega), sum_to_last (by omega), shared]
    ring

/-- **A whole row gains only what its ends carry.** The differences of the fluxes over every
face of a row sum to what the end of the row carries at the last face less what it carries at
the first. -/
theorem sum_range_fluxDifference (nonempty : 0 < grid.faceCount component axis) :
    ∑ i ∈ Finset.range (grid.faceCount component axis),
        (grid.upperFlux component (rowFace face axis i) axis
          - grid.lowerFlux component (rowFace face axis i) axis) =
      grid.throughEnd component (rowFace face axis (grid.faceCount component axis - 1)) axis
        - grid.throughEnd component (rowFace face axis 0) axis := by
  have whole := sum_Ico_fluxDifference (grid := grid) (component := component) (face := face)
    (axis := axis) (first := 0) (last := grid.faceCount component axis - 1) (Nat.zero_le _)
    (by omega)
  rw [Nat.sub_add_cancel nonempty, ← Finset.range_eq_Ico] at whole
  rw [whole, upperFlux, lowerFlux, ite_eq_right (by simp; omega), ite_eq_right (by simp)]

/-- **A row across the component's axis gains nothing.** With the edge of the grid at both
ends, the differences of the fluxes over every face of the row sum to zero: the flux moves
momentum between the faces of the row and makes none. -/
theorem sum_range_fluxDifference_of_crossing (crossing : axis ≠ component) :
    ∑ i ∈ Finset.range (grid.faceCount component axis),
        (grid.upperFlux component (rowFace face axis i) axis
          - grid.lowerFlux component (rowFace face axis i) axis) = 0 := by
  rcases Nat.eq_zero_or_pos (grid.faceCount component axis) with empty | nonempty
  · rw [empty, Finset.range_zero, Finset.sum_empty]
  · rw [sum_range_fluxDifference nonempty, throughEnd, throughEnd, ite_eq_right crossing,
      ite_eq_right crossing, sub_zero]

/-- **A row along the component's axis gains what its two ends carry**, the square of the
velocity at the last face less that at the first. Where both end faces are closed and hold
zero, the row gains nothing. -/
theorem sum_range_fluxDifference_of_own (own : axis = component) :
    ∑ i ∈ Finset.range (grid.faceCount component axis),
        (grid.upperFlux component (rowFace face axis i) axis
          - grid.lowerFlux component (rowFace face axis i) axis) =
      grid.velocity component (rowFace face axis (grid.dimensions axis)) ^ 2
        - grid.velocity component (rowFace face axis 0) ^ 2 := by
  have count : grid.faceCount component axis = grid.dimensions axis + 1 := by
    rw [faceCount, ite_eq_left own]
  rw [sum_range_fluxDifference (by omega), throughEnd, throughEnd, ite_eq_left own,
    ite_eq_left own, count, Nat.add_sub_cancel]
  ring

/-- **A run between two walls gains nothing.** Across the component's axis, where the side
below the first face of a run and the side above its last carry nothing, because each is a wall
or the edge of the grid, the divergence that the axis adds sums to zero over the run. -/
theorem sum_Ico_axisTerm_of_closed {first last : ℕ} (ordered : first ≤ last)
    (inside : last < grid.faceCount component axis)
    (closed_below : grid.lowerFlux component (rowFace face axis first) axis = 0)
    (closed_above : grid.upperFlux component (rowFace face axis last) axis = 0) :
    ∑ i ∈ Finset.Ico first (last + 1),
      grid.axisTerm component (rowFace face axis i) axis = 0 := by
  unfold axisTerm
  by_cases shallow : grid.dimensions axis = 1
  · simp [shallow]
  · simp only [shallow, ↓reduceIte]
    rw [← Finset.sum_div, sum_Ico_fluxDifference ordered inside, closed_below, closed_above,
      sub_zero, zero_div]

/-- **The divergence an axis adds, summed over a run**, is the flux through the two sides that
bound the run over the spacing, along an axis more than one site deep. -/
theorem sum_Ico_axisTerm {first last : ℕ} (ordered : first ≤ last)
    (inside : last < grid.faceCount component axis) (deep : grid.dimensions axis ≠ 1) :
    ∑ i ∈ Finset.Ico first (last + 1), grid.axisTerm component (rowFace face axis i) axis =
      (grid.upperFlux component (rowFace face axis last) axis
        - grid.lowerFlux component (rowFace face axis first) axis) / grid.h axis := by
  unfold axisTerm
  simp only [deep, ↓reduceIte]
  rw [← Finset.sum_div, sum_Ico_fluxDifference ordered inside]

/-! ### A uniform stream -/

/-- Where the face above holds the same velocity, the upper side carries the advecting velocity
times it. -/
theorem upperFlux_of_uniform
    (uniform : face axis + 1 < grid.faceCount component axis →
      grid.velocity component (stepUp face axis) = grid.velocity component face) :
    grid.upperFlux component face axis =
      grid.upperCarrier component face axis * grid.velocity component face := by
  unfold upperFlux upperCarrier throughEnd
  by_cases inside : face axis + 1 < grid.faceCount component axis
  · rw [ite_eq_left inside, ite_eq_left inside, momentumFlux_eq_sideCarrier_mul,
      sideValue_of_eq (uniform inside)]
  · rw [ite_eq_right inside, ite_eq_right inside]
    split_ifs
    · rfl
    · rw [zero_mul]

/-- Where the face below holds the same velocity, the lower side carries the advecting velocity
times it. -/
theorem lowerFlux_of_uniform
    (uniform : 0 < face axis →
      grid.velocity component (stepDown face axis) = grid.velocity component face) :
    grid.lowerFlux component face axis =
      grid.lowerCarrier component face axis * grid.velocity component face := by
  unfold lowerFlux lowerCarrier throughEnd
  by_cases below : 0 < face axis
  · have same : grid.velocity component (stepUp (stepDown face axis) axis) =
        grid.velocity component (stepDown face axis) := by
      rw [stepUp_stepDown below, uniform below]
    rw [ite_eq_left below, ite_eq_left below, momentumFlux_eq_sideCarrier_mul, sideValue_of_eq same,
      uniform below]
  · rw [ite_eq_right below, ite_eq_right below]
    split_ifs
    · rfl
    · rw [zero_mul]

/-- **In a uniform stream the kernel returns the velocity times the divergence of the advecting
velocities.** Where a face that carries flow holds the velocity of each neighbor of its
component, along every axis more than one site deep, nothing but the advecting velocities can
accelerate it. -/
theorem convectionValue_of_uniform (carries : grid.active component face)
    (uniform_above : ∀ axis, grid.dimensions axis ≠ 1 →
      face axis + 1 < grid.faceCount component axis →
      grid.velocity component (stepUp face axis) = grid.velocity component face)
    (uniform_below : ∀ axis, grid.dimensions axis ≠ 1 → 0 < face axis →
      grid.velocity component (stepDown face axis) = grid.velocity component face) :
    grid.convectionValue component face =
      grid.velocity component face * grid.carrierDivergence component face := by
  rw [convectionValue, ite_eq_left carries, carrierDivergence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun axis _ => ?_
  unfold axisTerm
  by_cases shallow : grid.dimensions axis = 1
  · rw [ite_eq_left shallow, ite_eq_left shallow, mul_zero]
  · rw [ite_eq_right shallow, ite_eq_right shallow,
      upperFlux_of_uniform (uniform_above axis shallow),
      lowerFlux_of_uniform (uniform_below axis shallow)]
    ring

/-- **A uniform stream is not accelerated** where the advecting velocities have no divergence:
the kernel returns zero. -/
theorem convectionValue_eq_zero_of_uniform
    (uniform_above : ∀ axis, grid.dimensions axis ≠ 1 →
      face axis + 1 < grid.faceCount component axis →
      grid.velocity component (stepUp face axis) = grid.velocity component face)
    (uniform_below : ∀ axis, grid.dimensions axis ≠ 1 → 0 < face axis →
      grid.velocity component (stepDown face axis) = grid.velocity component face)
    (no_divergence : grid.carrierDivergence component face = 0) :
    grid.convectionValue component face = 0 := by
  by_cases carries : grid.active component face
  · rw [convectionValue_of_uniform carries uniform_above uniform_below, no_divergence, mul_zero]
  · rw [convectionValue, ite_eq_right carries]

/-- **In the interior, the advecting velocities diverge as the velocity does.** Their divergence
over a face's control volume is the mean of the divergences of the two sites beside the face,
so it vanishes where the velocity field has no divergence. -/
theorem carrierDivergence_of_isInterior (interior : grid.IsInterior component face) :
    grid.carrierDivergence component face =
      1 / 2 * (grid.siteDivergence (stepDown face component) + grid.siteDivergence face) := by
  have site_below := interior.site_below
  have site_above := interior.site_above
  unfold carrierDivergence siteDivergence
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun axis _ => ?_
  rw [ite_eq_right (interior.deep axis)]
  by_cases own : axis = component
  · subst own
    have count : grid.faceCount axis axis = grid.dimensions axis + 1 := by
      rw [faceCount, ite_eq_left rfl]
    have no_wall : ∀ other, ¬ grid.OnWall axis other axis := fun other wall => wall.1 rfl
    rw [upperCarrier, lowerCarrier, ite_eq_left (by omega), ite_eq_left site_below, sideCarrier,
      sideCarrier, ite_eq_right (no_wall _), ite_eq_right (no_wall _), carrier, carrier,
      ite_eq_left rfl, ite_eq_left rfl, stepUp_stepDown site_below]
    ring
  · have face_below := interior.face_below axis own
    have face_above := interior.face_above axis own
    have count : grid.faceCount component axis = grid.dimensions axis := by
      rw [faceCount, ite_eq_right own]
    have open_above : ¬ grid.OnWall component face axis := by
      rintro ⟨-, absent | absent⟩
      · exact absent interior.present_self
      · exact absent (interior.present_above axis own)
    have open_below : ¬ grid.OnWall component (stepDown face axis) axis := by
      rintro ⟨-, absent | absent⟩
      · exact absent (interior.present_below axis own)
      · rw [stepUp_stepDown face_below] at absent
        exact absent interior.present_self
    have same_row : stepDown face axis component = face component :=
      stepDown_apply_of_ne _ _ (Ne.symm own)
    rw [upperCarrier, lowerCarrier, ite_eq_left (by omega), ite_eq_left face_below, sideCarrier,
      sideCarrier, ite_eq_right open_above, ite_eq_right open_below, carrier, carrier,
      ite_eq_right own, ite_eq_right own, same_row]
    simp only [site_below, site_above, ↓reduceIte]
    rw [stepUp_stepDown_stepDown own face_below, stepUp_stepDown face_below]
    ring

/-- **A uniform stream in the interior of a flow with no divergence is not accelerated.** Where
the two sites beside a face have no divergence and the face holds the velocity of each neighbor
of its component, the kernel returns zero. -/
theorem convectionValue_eq_zero_of_isInterior (interior : grid.IsInterior component face)
    (uniform_above : ∀ axis, grid.velocity component (stepUp face axis) =
      grid.velocity component face)
    (uniform_below : ∀ axis, grid.velocity component (stepDown face axis) =
      grid.velocity component face)
    (no_divergence_below : grid.siteDivergence (stepDown face component) = 0)
    (no_divergence_above : grid.siteDivergence face = 0) :
    grid.convectionValue component face = 0 := by
  refine convectionValue_eq_zero_of_uniform (fun axis _ _ => uniform_above axis)
    (fun axis _ _ => uniform_below axis) ?_
  rw [carrierDivergence_of_isInterior interior, no_divergence_below, no_divergence_above]
  ring

end VelocityGrid

end MicroSimulator
