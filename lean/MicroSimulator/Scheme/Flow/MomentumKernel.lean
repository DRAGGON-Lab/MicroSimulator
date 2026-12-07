module

public import MicroSimulator.Scheme.Flow.Stencil /- stencil, wallCoefficient -/
public import MicroSimulator.Scheme.Lattice /- Lattice -/

/-!
# The momentum kernel of the resolved solver

`Stencil` shows that an operator of the form `L + diag(e)` is positive definite. This module
shows that the kernel the resolved solver runs on every face is an operator of that form, so that
the theorems of `StaggeredGrid` and `Solvability` are about the engine's own arithmetic.

The faces of one velocity component form a lattice, with one more face than the grid has sites
along the component's own axis and as many as it has sites across it. Some faces *carry flow* and
are the unknowns; the rest hold zero. On a face that carries flow, the kernel returns

  `drag_i x_i - Σ_d (n_d - x_i) / h_d²`,

a sum over the directions `d` of every axis along which the grid has more than one site, where
`n_d` is the value it reads in that direction:

* along the face's own axis, the next face, or the face's own value at the end of the grid;
* across it, the next face where one exists, and otherwise the opposite of the face's own value,
  which is a reflected ghost value that holds a wall's zero half a spacing away.

An axis along which the grid is a single site deep is passed over, and adds nothing.

A face that carries no flow holds zero, so a field the solver works with vanishes there. For such
a field each direction contributes one of two things. Where the kernel reads a face that carries
flow, it contributes `(x_i - x_j) / h²`, a difference between two joined faces. Everywhere else it
contributes a multiple of the face's own value, the *hold* of that direction over `h²`: one for a
held zero one spacing away, two for a wall, and nothing at the end of the grid along the face's
own axis.

So the kernel is `Σ_j w_ij (x_i - x_j) + e_i x_i`, with weights `w` that are symmetric because a
step on the lattice can be retraced, and a face's own coefficient

  `e_i = drag_i + Σ_d hold_d / h_d²`.

The drag is the array the kernel is handed, and it can be negative. Where the grid states no
distance to its walls, it is the mean drag of the fluid sites beside the face and the inertia of a
step, neither of them negative. Where the grid states the distance, a wall that stands `θ`
spacings from the face's center is to add `1 / (θ h²)`, the `wallCoefficient` of `Stencil`, and
the kernel has already added the hold of that direction; so the array is given the difference,

  `(1 / θ - hold_d) / h_d²`,

which is negative for a wall farther than the kernel's own. What is never negative is the sum:
`e_i` is the mean drag, the inertia, `1 / (θ h²)` for every wall whose distance is stated, and
the kernel's hold for every other direction. That is the one condition a `FaceLattice` places on
its drag, `ofWalls` builds the lattice of an array assembled this way, and `e_ofWalls` is the
sum.

The operator is then the stencil of `Stencil`. It is positive definite as soon as every face that
carries flow is joined, through faces that carry flow, to one with drag or a wall, which fails
only for fluid that nothing holds.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **A step along a line** of `n` sites, up or down, where there is a site to step to. -/
def finShift {n : ℕ} (i : Fin n) (up : Bool) : Option (Fin n) :=
  if up then (if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none)
  else (if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none)

/-- A step up lands one site higher, and a step down one site lower. -/
theorem finShift_eq_some {n : ℕ} {i j : Fin n} {up : Bool} :
    finShift i up = some j ↔ if up then j.val = i.val + 1 else j.val + 1 = i.val := by
  unfold finShift
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [false_iff]
      omega
  · simp only [↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [false_iff]
      have := j.isLt
      omega

/-- A step can be retraced: stepping up from `i` reaches `j` exactly when stepping down from `j`
reaches `i`. -/
theorem finShift_symm {n : ℕ} {i j : Fin n} {up : Bool} :
    finShift i up = some j ↔ finShift j (!up) = some i := by
  rw [finShift_eq_some, finShift_eq_some]
  cases up <;> simp <;> omega

namespace Lattice

variable {nx ny nz : ℕ}

/-- **A step on the lattice** along an axis, up or down, where there is a site to step to. -/
def shift (i : Lattice nx ny nz) (axis : Fin 3) (up : Bool) : Option (Lattice nx ny nz) :=
  match axis with
  | 0 => (finShift i.1 up).map fun k => (k, i.2.1, i.2.2)
  | 1 => (finShift i.2.1 up).map fun k => (i.1, k, i.2.2)
  | 2 => (finShift i.2.2 up).map fun k => (i.1, i.2.1, k)

/-- A step on the lattice can be retraced. -/
theorem shift_symm {i j : Lattice nx ny nz} {axis : Fin 3} {up : Bool} :
    shift i axis up = some j ↔ shift j axis (!up) = some i := by
  obtain ⟨i0, i1, i2⟩ := i
  obtain ⟨j0, j1, j2⟩ := j
  fin_cases axis <;>
    simp only [shift, Option.map_eq_some_iff, Prod.mk.injEq] <;>
    constructor
  all_goals first
    | (rintro ⟨k, moved, rfl, rfl, rfl⟩
       exact ⟨_, finShift_symm.mp moved, rfl, rfl, rfl⟩)
    | (rintro ⟨k, moved, rfl, rfl, rfl⟩
       exact ⟨_, finShift_symm.mpr moved, rfl, rfl, rfl⟩)

/-- **The six directions** of a step: an axis, and up or down. -/
abbrev Direction : Type := Fin 3 × Bool

/-- **The sites of the grid along an axis**, for the lattice of the faces of one velocity
component: one fewer than the faces along the component's own axis, and as many as the faces
across it. -/
def siteCount (nx ny nz : ℕ) (component axis : Fin 3) : ℕ :=
  let faceCount : ℕ := match axis with
    | 0 => nx
    | 1 => ny
    | 2 => nz
  if axis = component then faceCount - 1 else faceCount

section Walls

variable (h : Fin 3 → ℝ) (component : Fin 3) (active present : Lattice nx ny nz → Prop)
  [DecidablePred active] [DecidablePred present]

/-- **The hold of a direction**: what the kernel's own arithmetic adds to a face's coefficient in
that direction, as a multiple of `1 / h²`. Nothing along an axis one site deep, which the kernel
passes over, and nothing where the kernel reads a face that carries flow. Otherwise one for a held
zero one spacing away, two for a wall half a spacing away, and nothing at the end of the grid
along the face's own axis. The engine computes it as `face_hold`, in
`cpp/core/flow_resolved_system.hpp`, for the directions its assembly of the drag does not pass
over. -/
def hold (i : Lattice nx ny nz) (d : Direction) : ℝ :=
  if siteCount nx ny nz component d.1 = 1 then 0
  else
    match shift i d.1 d.2 with
    | some j =>
      if active j then 0 else if d.1 = component then 1 else if present j then 1 else 2
    | none => if d.1 = component then 0 else 2

/-- **The part of a face's drag that places its walls where the grid states them.** For each
direction in which a wall's distance `θ` is stated, in spacings, the difference between what the
wall is to add, `1 / (θ h²)`, and what the kernel adds in that direction. The engine computes it
as `wall_drag`, in `cpp/core/flow_resolved_system.hpp`, with `wall_hold` the `1 / θ`; a distance
is stated only toward a face that carries no flow, along an axis more than one site deep. -/
noncomputable def wallDrag (reach : Lattice nx ny nz → Direction → Option ℝ)
    (i : Lattice nx ny nz) : ℝ :=
  ∑ d : Direction,
    match reach i d with
    | some θ => (1 / θ - hold component active present i d) / h d.1 ^ 2
    | none => 0

variable {h component active present}

/-- The kernel's own arithmetic never lowers a face's coefficient. -/
theorem hold_nonneg (i : Lattice nx ny nz) (d : Direction) :
    0 ≤ hold component active present i d := by
  unfold hold
  cases shift i d.1 d.2 with
  | none =>
    dsimp only
    split_ifs <;> norm_num
  | some j =>
    dsimp only
    split_ifs <;> norm_num

/-- A grid that states no distance to its walls adds nothing to the drag. -/
theorem wallDrag_none (i : Lattice nx ny nz) :
    wallDrag h component active present (fun _ _ => none) i = 0 := by
  simp [wallDrag]

/-- **The walls of a face, as stated and as the kernel holds them, add up to the stated ones**:
`1 / (θ h²)` for each wall whose distance is stated, and the kernel's hold for every other
direction. -/
theorem wallDrag_add_sum_hold (reach : Lattice nx ny nz → Direction → Option ℝ)
    (i : Lattice nx ny nz) :
    wallDrag h component active present reach i
        + ∑ d : Direction, hold component active present i d / h d.1 ^ 2 =
      ∑ d : Direction,
        match reach i d with
        | some θ => wallCoefficient θ (h d.1)
        | none => hold component active present i d / h d.1 ^ 2 := by
  unfold wallDrag
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  cases reach i d with
  | none => simp
  | some θ =>
    simp only [wallCoefficient]
    rw [← add_div, sub_add_cancel, div_div]

/-- **A face's whole coefficient is not negative** where its drag is assembled from a mean drag
and an inertia that are not negative and from walls at positive stated distances. -/
theorem coefficient_nonneg_of_wallDrag {base : ℝ} (base_nonneg : 0 ≤ base)
    (h_pos : ∀ axis, 0 < h axis) (reach : Lattice nx ny nz → Direction → Option ℝ)
    (i : Lattice nx ny nz) (reach_pos : ∀ d θ, reach i d = some θ → 0 < θ) :
    0 ≤ base + wallDrag h component active present reach i
      + ∑ d : Direction, hold component active present i d / h d.1 ^ 2 := by
  rw [add_assoc, wallDrag_add_sum_hold]
  refine add_nonneg base_nonneg (Finset.sum_nonneg fun d _ => ?_)
  have h_d := h_pos d.1
  cases stated : reach i d with
  | none => exact div_nonneg (hold_nonneg i d) (by positivity)
  | some θ => exact (wallCoefficient_pos (reach_pos d θ stated) h_d.ne').le

end Walls

end Lattice

/-- **The faces of one velocity component**, as the momentum kernel reads them: which faces carry
flow, which exist, the drag the kernel is handed for each, and the spacing of each axis. -/
structure FaceLattice (nx ny nz : ℕ) where
  /-- the axis of the velocity component these faces hold -/
  component : Fin 3
  /-- `h`, the grid spacing along each axis -/
  h : Fin 3 → ℝ
  /-- the faces that carry flow, which are the unknowns -/
  active : Lattice nx ny nz → Prop
  /-- the faces that exist, of which those that carry no flow hold zero -/
  present : Lattice nx ny nz → Prop
  /-- the drag the kernel multiplies each face's velocity by: the mean drag of the sites beside
  it, the inertia of a step, and the correction that places its walls where the grid states
  them -/
  drag : Lattice nx ny nz → ℝ
  /-- whether a face carries flow can be decided -/
  [decidableActive : DecidablePred active]
  /-- whether a face exists can be decided -/
  [decidablePresent : DecidablePred present]
  /-- the spacings are positive -/
  h_pos : ∀ axis, 0 < h axis
  /-- the whole coefficient of a face that carries flow, its drag and what the kernel's own
  arithmetic adds, is not negative -/
  coefficient_nonneg : ∀ i, active i →
    0 ≤ drag i + ∑ d : Lattice.Direction, Lattice.hold component active present i d / h d.1 ^ 2
  /-- a face that carries flow exists -/
  present_of_active : ∀ i, active i → present i

namespace FaceLattice

open _root_.MicroSimulator.Lattice

variable {nx ny nz : ℕ} (faces : FaceLattice nx ny nz)

attribute [instance] FaceLattice.decidableActive FaceLattice.decidablePresent

/-- **The value the kernel reads in a direction.** Along the face's own axis, the next face, or the
face's own value at the end of the grid. Across it, the next face if it exists, and otherwise the
opposite of the face's own value, which holds a wall's zero half a spacing away. -/
def neighborValue (x : Lattice nx ny nz → ℝ) (i : Lattice nx ny nz)
    (d : Direction) : ℝ :=
  match shift i d.1 d.2 with
  | some j => if d.1 = faces.component then x j else if faces.present j then x j else -x i
  | none => if d.1 = faces.component then x i else -x i

/-- **The momentum kernel.** On a face that carries flow, the drag times the velocity less the
centered second difference along each axis that is more than one site deep; zero on any other
face. The engine computes it as `momentum_value`, in `cpp/metal/kernels/flow.metal` and
`cpp/cuda/kernels/flow.cu`, and as `apply_momentum` in `cpp/core/flow_resolved_system.hpp`. -/
noncomputable def momentumValue (x : Lattice nx ny nz → ℝ) (i : Lattice nx ny nz) : ℝ :=
  if faces.active i then
    faces.drag i * x i - ∑ d : Direction,
      if siteCount nx ny nz faces.component d.1 = 1 then 0
      else (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2
  else 0

/-- **The weight between two faces**: `1 / h²` for each direction, along an axis more than one
site deep, in which one is the other's neighbor and both carry flow. -/
noncomputable def w (i j : Lattice nx ny nz) : ℝ :=
  ∑ d : Direction,
    if siteCount nx ny nz faces.component d.1 ≠ 1 ∧ shift i d.1 d.2 = some j ∧
        faces.active i ∧ faces.active j then 1 / faces.h d.1 ^ 2 else 0

/-- **What a direction adds to a face's own coefficient** where the kernel reads no face that
carries flow: its hold over `h²`. -/
noncomputable def wallTerm (i : Lattice nx ny nz) (d : Direction) : ℝ :=
  hold faces.component faces.active faces.present i d / faces.h d.1 ^ 2

/-- **A face's own coefficient**: its drag and what the kernel's own arithmetic adds. A face that
carries no flow is given one, so that it holds its zero. -/
noncomputable def e (i : Lattice nx ny nz) : ℝ :=
  if faces.active i then faces.drag i + ∑ d : Direction, faces.wallTerm i d else 1

variable {faces} {x : Lattice nx ny nz → ℝ} {i : Lattice nx ny nz}

/-- One direction of the kernel's stencil is a joined face or a wall term. -/
theorem direction_term (vanishes : ∀ j, ¬ faces.active j → x j = 0) (active_i : faces.active i)
    (d : Direction) :
    -(if siteCount nx ny nz faces.component d.1 = 1 then 0
        else (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2) =
      (∑ j, (if siteCount nx ny nz faces.component d.1 ≠ 1 ∧ shift i d.1 d.2 = some j ∧
          faces.active i ∧ faces.active j then 1 / faces.h d.1 ^ 2 else 0) * (x i - x j))
        + faces.wallTerm i d * x i := by
  unfold neighborValue wallTerm hold
  by_cases shallow : siteCount nx ny nz faces.component d.1 = 1
  · simp [shallow]
  simp only [shallow, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
  cases moved : shift i d.1 d.2 with
  | none =>
    simp only [reduceCtorEq, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    split_ifs <;> ring
  | some j =>
    have only_j : ∀ k, (some j = some k ∧ faces.active i ∧ faces.active k) ↔
        (k = j ∧ faces.active j) := by
      intro k
      constructor
      · rintro ⟨same, -, active_k⟩
        have equal : j = k := Option.some.inj same
        exact ⟨equal.symm, equal ▸ active_k⟩
      · rintro ⟨rfl, active_j⟩
        exact ⟨rfl, active_i, active_j⟩
    simp only [only_j]
    by_cases active_j : faces.active j
    · have present_j := faces.present_of_active j active_j
      simp only [active_j, and_true, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, present_j, ite_self, zero_div, add_zero]
      ring
    · have x_j := vanishes j active_j
      simp only [active_j, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, x_j]
      split_ifs <;> ring

/-- The weights are not negative. -/
theorem w_nonneg (i j : Lattice nx ny nz) : 0 ≤ faces.w i j := by
  unfold w
  refine Finset.sum_nonneg fun d _ => ?_
  have h_pos := faces.h_pos d.1
  split_ifs
  · positivity
  · exact le_rfl

/-- **The weights are symmetric**, because a step can be retraced. -/
theorem w_symm (i j : Lattice nx ny nz) : faces.w i j = faces.w j i := by
  unfold w
  let reverse : Direction ≃ Direction :=
    ⟨fun d => (d.1, !d.2), fun d => (d.1, !d.2), fun d => by simp, fun d => by simp⟩
  refine Fintype.sum_equiv reverse _ _ fun d => ?_
  have flipped : (siteCount nx ny nz faces.component d.1 ≠ 1 ∧ shift i d.1 d.2 = some j ∧
        faces.active i ∧ faces.active j) ↔
      (siteCount nx ny nz faces.component d.1 ≠ 1 ∧ shift j d.1 (!d.2) = some i ∧
        faces.active j ∧ faces.active i) := by
    rw [shift_symm]
    tauto
  simp only [reverse, Equiv.coe_fn_mk, flipped]

/-- The kernel's own arithmetic never lowers a face's coefficient. -/
theorem wallTerm_nonneg (i : Lattice nx ny nz) (d : Direction) : 0 ≤ faces.wallTerm i d :=
  div_nonneg (hold_nonneg i d) (sq_nonneg _)

/-- A face's own coefficient is not negative. -/
theorem e_nonneg (i : Lattice nx ny nz) : 0 ≤ faces.e i := by
  unfold e
  split_ifs with active_i
  · exact faces.coefficient_nonneg i active_i
  · exact zero_le_one

/-- **On a face that carries flow, the kernel is the joined faces and the face's own
coefficient**, `Σ_j w_ij (x_i - x_j) + e_i x_i`. -/
theorem momentumValue_of_active (vanishes : ∀ j, ¬ faces.active j → x j = 0)
    (active_i : faces.active i) :
    faces.momentumValue x i = ∑ j, faces.w i j * (x i - x j) + faces.e i * x i := by
  have terms : -∑ d : Direction,
      (if siteCount nx ny nz faces.component d.1 = 1 then 0
        else (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2) =
      ∑ j, faces.w i j * (x i - x j) + (∑ d : Direction, faces.wallTerm i d) * x i := by
    rw [← Finset.sum_neg_distrib,
      Finset.sum_congr rfl fun d _ => direction_term vanishes active_i d,
      Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w
    rw [Finset.sum_mul]
  unfold momentumValue e
  simp only [active_i, ↓reduceIte]
  linarith

/-- **The pressure grid of the faces**: the faces that carry flow, joined by the kernel's
weights. -/
noncomputable def pressureGrid (faces : FaceLattice nx ny nz) :
    PressureGrid (Lattice nx ny nz) where
  w := faces.w
  w_symm := w_symm
  w_nonneg := w_nonneg

/-- **The kernel is the stencil.** On a field that vanishes on the faces that carry no flow, the
momentum kernel is the operator `L + diag(e)` of `Stencil`. -/
theorem momentumValue_eq_stencil (vanishes : ∀ j, ¬ faces.active j → x j = 0)
    (i : Lattice nx ny nz) :
    faces.momentumValue x i = (faces.pressureGrid.stencil faces.e *ᵥ x) i := by
  have applied : (faces.pressureGrid.stencil faces.e *ᵥ x) i =
      ∑ j, faces.w i j * (x i - x j) + faces.e i * x i := by
    rw [PressureGrid.stencil, add_mulVec, Pi.add_apply, PressureGrid.laplacian_mulVec,
      mulVec_diagonal]
    rfl
  rw [applied]
  by_cases active_i : faces.active i
  · exact momentumValue_of_active vanishes active_i
  · have no_weight : ∀ j, faces.w i j = 0 := by
      intro j
      unfold w
      exact Finset.sum_eq_zero fun d _ => by simp [active_i]
    simp only [momentumValue, active_i, ↓reduceIte, no_weight, zero_mul, Finset.sum_const_zero,
      vanishes i active_i, mul_zero, add_zero]

/-- **The engine's momentum operator is positive definite**, where every face is joined, through
faces that carry flow, to one whose own coefficient is positive. A face that carries no flow has
the coefficient one. -/
theorem posDef_stencil
    (reaches : ∀ i, ∃ k,
      Relation.ReflTransGen (fun a b => 0 < faces.w a b) i k ∧ 0 < faces.e k) :
    (faces.pressureGrid.stencil faces.e).PosDef :=
  PressureGrid.posDef_stencil_of_reaches e_nonneg reaches

/-- **The flow system of the engine's stencil.** With any divergence, it has exactly one velocity
for every forcing. -/
noncomputable def staggeredGrid {ι : Type*} [Fintype ι] (faces : FaceLattice nx ny nz)
    (D : Matrix ι (Lattice nx ny nz) ℝ)
    (reaches : ∀ i, ∃ k,
      Relation.ReflTransGen (fun a b => 0 < faces.w a b) i k ∧ 0 < faces.e k) :
    StaggeredGrid (Lattice nx ny nz) ι where
  A := faces.pressureGrid.stencil faces.e
  D := D
  posDef_A := posDef_stencil reaches

/-- **The lattice of a drag assembled from stated walls.** The drag the kernel is handed is a
base that is not negative, the mean drag of the fluid sites beside the face and the inertia of a
step, and the correction for the walls whose distance the grid states. The engine assembles it as
`face_drag_`, in the constructor of `ResolvedFlowSystem` in `cpp/core/flow_resolved_system.hpp`,
with `wall_drag` the correction. -/
noncomputable def ofWalls (component : Fin 3) (h : Fin 3 → ℝ)
    (active present : Lattice nx ny nz → Prop) [DecidablePred active] [DecidablePred present]
    (base : Lattice nx ny nz → ℝ) (reach : Lattice nx ny nz → Direction → Option ℝ)
    (h_pos : ∀ axis, 0 < h axis) (base_nonneg : ∀ i, 0 ≤ base i)
    (reach_pos : ∀ i d θ, reach i d = some θ → 0 < θ)
    (present_of_active : ∀ i, active i → present i) : FaceLattice nx ny nz where
  component := component
  h := h
  active := active
  present := present
  drag i := base i + wallDrag h component active present reach i
  h_pos := h_pos
  coefficient_nonneg i _ :=
    coefficient_nonneg_of_wallDrag (base_nonneg i) h_pos reach i (reach_pos i)
  present_of_active := present_of_active

section OfWalls

variable {component : Fin 3} {h : Fin 3 → ℝ} {active present : Lattice nx ny nz → Prop}
  [DecidablePred active] [DecidablePred present] {base : Lattice nx ny nz → ℝ}
  {reach : Lattice nx ny nz → Direction → Option ℝ} {h_pos : ∀ axis, 0 < h axis}
  {base_nonneg : ∀ i, 0 ≤ base i} {reach_pos : ∀ i d θ, reach i d = some θ → 0 < θ}
  {present_of_active : ∀ i, active i → present i}

/-- **The coefficient of a face with stated walls** is its base drag, `1 / (θ h²)` for each wall
whose distance is stated, and the kernel's hold for every other direction. -/
theorem e_ofWalls {i : Lattice nx ny nz} (active_i : active i) :
    (ofWalls component h active present base reach h_pos base_nonneg reach_pos
        present_of_active).e i =
      base i + ∑ d : Direction,
        match reach i d with
        | some θ => wallCoefficient θ (h d.1)
        | none => hold component active present i d / h d.1 ^ 2 := by
  have assembled := wallDrag_add_sum_hold (h := h) (component := component) (active := active)
    (present := present) reach i
  change (if active i then base i + wallDrag h component active present reach i
    + ∑ d : Direction, hold component active present i d / h d.1 ^ 2 else 1) = _
  simp only [active_i, ↓reduceIte]
  rw [add_assoc, assembled]

/-- **With no stated walls, the drag is the base**: the mean drag of the fluid sites beside the
face and the inertia of a step, which are not negative. -/
theorem drag_ofWalls_of_no_reach (i : Lattice nx ny nz) :
    (ofWalls component h active present base (fun _ _ => none) h_pos base_nonneg
        (fun _ _ _ stated => nomatch stated)
        present_of_active).drag i = base i := by
  change base i + wallDrag h component active present (fun _ _ => none) i = base i
  rw [wallDrag_none, add_zero]

end OfWalls

section Deep

variable {faces : FaceLattice nx ny nz}

/-- **On a grid more than one site deep along every axis, the kernel sums over all six
directions.** -/
theorem momentumValue_of_deep (deep : ∀ axis, siteCount nx ny nz faces.component axis ≠ 1)
    (x : Lattice nx ny nz → ℝ) (i : Lattice nx ny nz) :
    faces.momentumValue x i =
      if faces.active i then
        faces.drag i * x i - ∑ d : Direction, (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2
      else 0 := by
  simp only [momentumValue, deep, ↓reduceIte]

/-- On a grid more than one site deep along every axis, two faces are joined in each direction in
which one is the other's neighbor and both carry flow. -/
theorem w_of_deep (deep : ∀ axis, siteCount nx ny nz faces.component axis ≠ 1)
    (i j : Lattice nx ny nz) :
    faces.w i j = ∑ d : Direction,
      if shift i d.1 d.2 = some j ∧ faces.active i ∧ faces.active j
        then 1 / faces.h d.1 ^ 2 else 0 := by
  simp only [w, ne_eq, deep, not_false_eq_true, true_and]

/-- On a grid more than one site deep along every axis, a direction in which the kernel reads no
face that carries flow adds `1 / h²` for a held zero one spacing away, `2 / h²` for a wall half a
spacing away, and nothing at the end of the grid along the face's own axis. -/
theorem wallTerm_of_deep (deep : ∀ axis, siteCount nx ny nz faces.component axis ≠ 1)
    (i : Lattice nx ny nz) (d : Direction) :
    faces.wallTerm i d =
      match shift i d.1 d.2 with
      | some j =>
        if faces.active j then 0
        else (if d.1 = faces.component then 1 else if faces.present j then 1 else 2)
          / faces.h d.1 ^ 2
      | none => if d.1 = faces.component then 0 else 2 / faces.h d.1 ^ 2 := by
  unfold wallTerm hold
  simp only [deep, ↓reduceIte]
  cases shift i d.1 d.2 with
  | none =>
    dsimp only
    split_ifs <;> simp
  | some j =>
    dsimp only
    split_ifs <;> simp

/-- **A drag that is not negative is one the kernel can be handed**, since the kernel's own
arithmetic never lowers a face's coefficient. -/
theorem coefficient_nonneg_of_drag_nonneg (i : Lattice nx ny nz) (drag_nonneg : 0 ≤ faces.drag i) :
    0 ≤ faces.drag i + ∑ d : Direction, faces.wallTerm i d :=
  add_nonneg drag_nonneg (Finset.sum_nonneg fun d _ => wallTerm_nonneg i d)

end Deep

end FaceLattice

end MicroSimulator
