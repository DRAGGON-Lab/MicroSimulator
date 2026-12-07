module

public import MicroSimulator.Scheme.Flow.Stencil /- PressureGrid.stencil, posDef_stencil_of_reaches -/
public import MicroSimulator.Scheme.Lattice /- Lattice -/

/-!
# The momentum kernel of the resolved solver

`Stencil` shows that an operator of the form `L + diag(e)` is positive definite. This module
shows that the kernel the resolved solver runs on every face is an operator of that form, so that
the theorems of `StaggeredGrid` and `Solvability` are about the engine's own arithmetic.

The faces of one velocity component form a lattice. Some of them *carry flow* and are the
unknowns; the rest hold zero. On a face that carries flow, the kernel returns

  `drag_i x_i - Σ_d (n_d - x_i) / h_d²`,

a sum over the six directions `d`, where `n_d` is the value it reads in that direction:

* along the face's own axis, the next face, or the face's own value at the end of the grid;
* across it, the next face where one exists, and otherwise the opposite of the face's own value,
  which is a reflected ghost value that holds a wall's zero half a spacing away.

A face that carries no flow holds zero, so a field the solver works with vanishes there. For such
a field each direction contributes one of two things. Where the kernel reads a face that carries
flow, it contributes `(x_i - x_j) / h²`, a difference between two joined faces. Everywhere else it
contributes a multiple of the face's own value: `1 / h²` for a held zero one spacing away,
`2 / h²` for a wall, and nothing at the end of the grid along the face's own axis.

So the kernel is `Σ_j w_ij (x_i - x_j) + e_i x_i`, with weights `w` that are symmetric because a
step on the lattice can be retraced, and a coefficient `e` that is not negative. That is the
stencil of `Stencil`. It is positive definite as soon as every face that carries flow is joined,
through faces that carry flow, to one with drag or a wall, which fails only for fluid that
nothing holds.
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

end Lattice

/-- **The faces of one velocity component**, as the momentum kernel reads them: which faces carry
flow, which exist, the drag of each, and the spacing of each axis. -/
structure FaceLattice (nx ny nz : ℕ) where
  /-- the axis of the velocity component these faces hold -/
  component : Fin 3
  /-- `h`, the grid spacing along each axis -/
  h : Fin 3 → ℝ
  /-- the faces that carry flow, which are the unknowns -/
  active : Lattice nx ny nz → Prop
  /-- the faces that exist, of which those that carry no flow hold zero -/
  present : Lattice nx ny nz → Prop
  /-- the drag on each face: the cells', the walls between sites, and the inertia of a step -/
  drag : Lattice nx ny nz → ℝ
  /-- whether a face carries flow can be decided -/
  decidableActive : DecidablePred active
  /-- whether a face exists can be decided -/
  decidablePresent : DecidablePred present
  /-- the spacings are positive -/
  h_pos : ∀ axis, 0 < h axis
  /-- drag resists -/
  drag_nonneg : ∀ i, 0 ≤ drag i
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
centered second difference along each axis; zero on any other face. The engine computes it as
`momentum_value`, in `cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, and as
`apply_momentum` in `cpp/core/flow_resolved_system.hpp`. -/
noncomputable def momentumValue (x : Lattice nx ny nz → ℝ) (i : Lattice nx ny nz) : ℝ :=
  if faces.active i then
    faces.drag i * x i - ∑ d : Direction, (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2
  else 0

/-- **The weight between two faces**: `1 / h²` for each direction in which one is the other's
neighbor and both carry flow. -/
noncomputable def w (i j : Lattice nx ny nz) : ℝ :=
  ∑ d : Direction,
    if shift i d.1 d.2 = some j ∧ faces.active i ∧ faces.active j then 1 / faces.h d.1 ^ 2 else 0

/-- **What a direction adds to a face's own coefficient** where the kernel reads no face that
carries flow: `1 / h²` for a held zero one spacing away, `2 / h²` for a wall half a spacing away,
and nothing at the end of the grid along the face's own axis. -/
noncomputable def wallTerm (i : Lattice nx ny nz) (d : Direction) : ℝ :=
  match shift i d.1 d.2 with
  | some j =>
    if faces.active j then 0
    else (if d.1 = faces.component then 1 else if faces.present j then 1 else 2) / faces.h d.1 ^ 2
  | none => if d.1 = faces.component then 0 else 2 / faces.h d.1 ^ 2

/-- **A face's own coefficient**: its drag and what its walls add. A face that carries no flow is
given one, so that it holds its zero. -/
noncomputable def e (i : Lattice nx ny nz) : ℝ :=
  if faces.active i then faces.drag i + ∑ d : Direction, faces.wallTerm i d else 1

variable {faces} {x : Lattice nx ny nz → ℝ} {i : Lattice nx ny nz}

/-- One direction of the kernel's stencil is a joined face or a wall term. -/
theorem direction_term (vanishes : ∀ j, ¬ faces.active j → x j = 0) (active_i : faces.active i)
    (d : Direction) :
    -((faces.neighborValue x i d - x i) / faces.h d.1 ^ 2) =
      (∑ j, (if shift i d.1 d.2 = some j ∧ faces.active i ∧ faces.active j
          then 1 / faces.h d.1 ^ 2 else 0) * (x i - x j))
        + faces.wallTerm i d * x i := by
  unfold neighborValue wallTerm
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
        ↓reduceIte, present_j, ite_self, add_zero]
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
  have flipped : (shift i d.1 d.2 = some j ∧ faces.active i ∧ faces.active j) ↔
      (shift j d.1 (!d.2) = some i ∧ faces.active j ∧ faces.active i) := by
    rw [shift_symm]
    tauto
  simp only [reverse, Equiv.coe_fn_mk, flipped]

/-- A wall never lowers a face's coefficient. -/
theorem wallTerm_nonneg (i : Lattice nx ny nz) (d : Direction) : 0 ≤ faces.wallTerm i d := by
  have h_pos := faces.h_pos d.1
  unfold wallTerm
  cases shift i d.1 d.2 with
  | none => split_ifs <;> positivity
  | some j => split_ifs <;> positivity

/-- A face's own coefficient is not negative. -/
theorem e_nonneg (i : Lattice nx ny nz) : 0 ≤ faces.e i := by
  unfold e
  split_ifs
  · exact add_nonneg (faces.drag_nonneg i) (Finset.sum_nonneg fun d _ => wallTerm_nonneg i d)
  · exact zero_le_one

/-- **On a face that carries flow, the kernel is the joined faces and the face's own
coefficient**, `Σ_j w_ij (x_i - x_j) + e_i x_i`. -/
theorem momentumValue_of_active (vanishes : ∀ j, ¬ faces.active j → x j = 0)
    (active_i : faces.active i) :
    faces.momentumValue x i = ∑ j, faces.w i j * (x i - x j) + faces.e i * x i := by
  have terms : -∑ d : Direction, (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2 =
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

end FaceLattice

end MicroSimulator
