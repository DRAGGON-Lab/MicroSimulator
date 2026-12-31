module

public import MicroSimulator.Mechanics.Contact.Problem.Limits /- allowedForces -/
public import MicroSimulator.Mechanics.Drag.Mobility /- Resistance, moved, turned -/
public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.continuous_exp -/
public import Mathlib.LinearAlgebra.CrossProduct /- ⨯₃ -/

/-!
# The contact problem of a colony

`Complementarity` states a contact problem for any separation `A` that is symmetric and positive
semidefinite, and proves that it has a solution, that with springs it has exactly one, and that
the solution is the minimum of a convex energy. This module shows that the contacts and links of
a colony give such a problem.

## Rows and cells

A *row* is one condition on the cells: a contact between two of them, a contact with a wall, or
one axis of a group of links that holds a pole to a surface. A unit multiplier on row `j` puts a
force `F_jb`, a torque `T_jb`, and a force `Λ_jb` along the axis of cell `b`. The multipliers `g`
together put

  `F_b = Σ_j g_j F_jb`,   `T_b = Σ_j g_j T_jb`,   `load_b = max(Σ_j g_j Λ_jb, 0)`

on it, and the cell answers with the velocity `moved_b F_b + V_b` and the angular velocity
`turned_b T_b + Ω_b`, where `V_b` and `Ω_b` are its motion without contact, and with a change of
length at the rate `ρ_b f(load_b) - e_b (load_b - held_b)`. A cell that is held in place answers
with no motion, but its length changes as that of any other.

The rate at which a row opens is the power of its unit force and torque against the motion of the
cells, less what their change of length closes. So the gap of a row after a substep of length `h`
is

  `offset_j + h Σ_b (⟪F_jb, v_b⟫ + ⟪T_jb, ω_b⟫ - Λ_jb length rate_b) + c_j g_j`.

## The separation

The part of the opening that the multipliers cause is `A g`, for

  `A_jk = Σ_b (⟪F_jb, moved_b F_kb⟫ + ⟪T_jb, turned_b T_kb⟫)`.

The work of the multipliers against it is the power of each cell's force and torque against the
motion they give the cell, which is never negative. So `A` is positive semidefinite, and with it
the colony has a contact problem (`Colony.problem`), whose gap is the gap above.

## The rows of a contact and of a link

A contact with unit normal `n` out of the first cell pushes that cell along `-n` and the second
along `n`. Its *lever* on a cell is the share of the cell's elongation that closes it: for a
contact at the place `s` along a centerline of length `l`, `|s| ≤ l/2`, with outward normal `m`, it
is `max(0, s ⟪p, m⟫) / l`. It is one half at a cap pushed along the axis and zero for a contact on
the side. Both ends of a sphere's centerline are at its center, and of the two it is the one that
elongation moves toward the contact that closes it, so the lever of a sphere is `|⟪p, m⟫| / 2`.

On a cell of almost no length the first of these jumps by up to the second as the place passes from
one end to the other. A cell shorter than `short`, a tenth of its radius, therefore has a lever
between the two (`contactLever`), which is that of a rod from the length `short` on
(`contactLever_rod`) and that of a sphere at the length zero (`contactLever_sphere`). At an end that
elongation moves toward the contact all three agree (`contactLever_end`).

An overlap is closed over several substeps, at most `D` in each: the offset is held to `-D`. The
compliance is raised in proportion, so the force of the overlap, offset over compliance, is the
one it would have without the limit.

A contact between cells has a weight, the share of a full contact's force that it pushes with
(`PairForce`). Its row is scaled by the root of the weight (`scaled_row_force`).

A group of links holds the end of a pole at its anchor with one row along each axis `e`. Its unit
force is `-e` at the end of the centerline, which lies at `σ L / 2` along the axis `p` from the
center, with `σ = 1` at one pole and `-1` at the other. The lever is `σ p_e / 2`, whose sign says
whether the force presses on the cell or pulls at it. With that lever the row opens exactly as fast
as the end of the pole falls behind its anchor (`linkRow_opening`): elongation moves the end too,
and it is resisted by the links like any other motion of the end.

A joint of a chain holds the upper tip of one cell and the lower tip of the next together in the
same way (`jointRow`). Its unit force is `-e` on the first and `e` on the second, and it opens as
fast as the two tips part (`jointRow_opening`). The two forces add to nothing, and while the tips
meet so do their torques about that point, so a joint moves no chain as a whole.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ## Rows -/

/-- **A row of the contact problem**, over the cells `κ`. -/
structure ContactRow (κ : Type*) where
  /-- `F_jb`, the force on each cell per unit multiplier -/
  force : κ → ℝ³
  /-- `T_jb`, the torque on each cell per unit multiplier -/
  torque : κ → ℝ³
  /-- `Λ_jb`, the force along the axis of each cell per unit multiplier, positive where it
  presses -/
  lever : κ → ℝ
  /-- the gap the row has with no force and no motion -/
  offset : ℝ
  /-- `c`, the gap the row gains per unit multiplier -/
  compliance : ℝ
  /-- a row is a spring or a rigid constraint -/
  compliance_nonneg : 0 ≤ compliance

/-- **The torque of a force** `F` applied at `arm` from a center, `arm × F`. -/
noncomputable def torqueOf (arm F : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (WithLp.ofLp arm ⨯₃ WithLp.ofLp F)

section Definitions

variable {K : Type*} [Neg K] [Mul K] [Div K]

/-- **The lever of a contact** at the place `s` along the centerline of a cell of length `l`, for
the part `a` of its outward normal along the axis: the share of the cell's elongation that closes
it. -/
def contactLever [Zero K] [One K] [Add K] [Sub K] [Max K] [Min K] [OfNat K 2]
    (a s l short : K) : K :=
  max 0 (s * a) / max l short + (1 - min 1 (l / short)) * max (a / 2) (-(a / 2))

/-- **The offset of a contact**: its signed distance `φ`, held to the most `D` that a substep
closes. -/
def recoveredOffset [Max K] (φ D : K) : K :=
  max φ (-D)

/-- **The compliance of a contact** of compliance `c`, raised where the overlap is deeper than
the most `D` that a substep closes. -/
def recoveredCompliance [LT K] [DecidableLT K] (c φ D : K) : K :=
  if φ < -D then c * D / -φ else c

end Definitions

section Lever

variable {a s l short : ℝ}

/-- **The lever of a rod** is the place of the contact as a share of the length, times `a`. -/
theorem contactLever_rod (short_pos : 0 < short) (long : short ≤ l) :
    contactLever a s l short = max 0 (s * a) / l := by
  rw [contactLever, max_eq_left long, min_eq_left ((one_le_div short_pos).mpr long)]
  ring

/-- **The lever of a sphere** is `|a| / 2`, that of the end which elongation moves toward the
contact. -/
theorem contactLever_sphere :
    contactLever a 0 0 short = |a| / 2 := by
  rw [contactLever, zero_mul, zero_div, min_eq_right zero_le_one, max_self, zero_div, sub_zero,
    one_mul, zero_add, ← abs_eq_max_neg, abs_div, abs_two]

/-- **At an end that elongation moves toward the contact** the lever is `|a| / 2` for a cell of any
length. -/
theorem contactLever_end (l_nonneg : 0 ≤ l) (short_pos : 0 < short) (toward : s * a = l / 2 * |a|) :
    contactLever a s l short = |a| / 2 := by
  have half : max (a / 2) (-(a / 2)) = |a| / 2 := by rw [← abs_eq_max_neg, abs_div, abs_two]
  rw [contactLever, half, toward, max_eq_right (by positivity)]
  rcases le_total l short with near | far
  · rw [max_eq_right near, min_eq_right ((div_le_one short_pos).mpr near)]
    field_simp
    ring
  · have l_pos := short_pos.trans_le far
    rw [max_eq_left far, min_eq_left ((one_le_div short_pos).mpr far)]
    field_simp
    ring

/-- **A contact on the side of a rod has no lever**, as elongation slides past it. -/
theorem contactLever_side : contactLever 0 s l short = 0 := by
  simp [contactLever]

/-- **A lever is never negative.** -/
theorem contactLever_nonneg (short_pos : 0 < short) : 0 ≤ contactLever a s l short := by
  have half : max (a / 2) (-(a / 2)) = |a| / 2 := by rw [← abs_eq_max_neg, abs_div, abs_two]
  have share : 0 ≤ 1 - min 1 (l / short) := sub_nonneg.mpr (min_le_left _ _)
  have longer : 0 < max l short := lt_max_of_lt_right short_pos
  rw [contactLever, half]
  positivity

/-- **A lever is at most one half**, that of a cap pushed along the axis. -/
theorem contactLever_le_half (short_pos : 0 < short) (unit : |a| ≤ 1) (on_cell : |s| ≤ l / 2) :
    contactLever a s l short ≤ 1 / 2 := by
  have l_nonneg : 0 ≤ l := by linarith [abs_nonneg s]
  have bound : max 0 (s * a) ≤ l / 2 * |a| :=
    max_le (by positivity) ((le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right on_cell (abs_nonneg _))))
  have longer : 0 < max l short := lt_max_of_lt_right short_pos
  obtain ⟨tip, toward⟩ : ∃ tip, tip * a = l / 2 * |a| := by
    rcases abs_choice a with eq | eq
    · exact ⟨l / 2, by rw [eq]⟩
    · exact ⟨-(l / 2), by rw [eq]; ring⟩
  have at_end := contactLever_end l_nonneg short_pos toward
  rw [contactLever, toward, max_eq_right (by positivity)] at at_end
  have : contactLever a s l short ≤ |a| / 2 := by
    rw [← at_end, contactLever]
    gcongr
  linarith

end Lever

/-- **The limit on recovery leaves the force of an overlap as it is.** -/
theorem recoveredOffset_div_recoveredCompliance {c φ D : ℝ} (D_pos : 0 < D) :
    recoveredOffset φ D / recoveredCompliance c φ D = φ / c := by
  unfold recoveredOffset recoveredCompliance
  split_ifs with deep
  · rw [max_eq_right deep.le, div_div_eq_mul_div, mul_comm c D, neg_mul_neg,
      mul_div_mul_left _ _ D_pos.ne']
  · rw [max_eq_left (not_lt.mp deep)]

/-- **A row scaled by the root of a weight pushes with that share of the force.** A contact of
weight `w` has its unit force and its offset scaled by `√w`. A multiplier `m` then exerts the force
`√w m`, and where the row's gap closes that is `w` times the force `-φ / c` of a full contact. -/
theorem scaled_row_force {w c φ m : ℝ} (w_nonneg : 0 ≤ w) (c_pos : 0 < c)
    (closed : √w * φ + c * m = 0) : √w * m = w * (-φ / c) := by
  have multiplier : m = √w * (-φ / c) := by
    field_simp
    linarith
  rw [multiplier, ← mul_assoc, Real.mul_self_sqrt w_nonneg]

/-- **The raised compliance is that of a spring.** -/
theorem recoveredCompliance_pos {c φ D : ℝ} (c_pos : 0 < c) (D_pos : 0 < D) :
    0 < recoveredCompliance c φ D := by
  unfold recoveredCompliance
  split_ifs with deep
  · exact div_pos (mul_pos c_pos D_pos) (by linarith)
  · exact c_pos

/-- **One axis of a group of links** on a cell of axis `p` and length `L`, at the pole on the side
`σ`. The end of the pole is `offset` short of its anchor along the axis. -/
noncomputable def linkRow {κ : Type*} [DecidableEq κ] (cell : κ) (p : ℝ³) (L σ : ℝ) (axis : Fin 3)
    (offset compliance : ℝ) (compliance_nonneg : 0 ≤ compliance) : ContactRow κ where
  force b := if b = cell then -EuclideanSpace.single axis 1 else 0
  torque b := if b = cell then torqueOf ((σ * L / 2) • p) (-EuclideanSpace.single axis 1) else 0
  lever b := if b = cell then σ / 2 * p axis else 0
  offset := offset
  compliance := compliance
  compliance_nonneg := compliance_nonneg

/-- **A row of links opens as fast as the end of the pole falls behind.** In the velocity `v`, the
turning `ω`, and the elongation `rate` of the cell, the row opens at the rate at which the end of
the centerline moves against the axis, `-(v + ω × (σL/2) p + (σ/2) rate p)`. -/
theorem linkRow_opening {κ : Type*} [DecidableEq κ] (cell : κ) (p v ω : ℝ³) (L σ rate : ℝ)
    (axis : Fin 3) (offset compliance : ℝ) (compliance_nonneg : 0 ≤ compliance) :
    let row := linkRow cell p L σ axis offset compliance compliance_nonneg
    ⟪row.force cell, v⟫ + ⟪row.torque cell, ω⟫ - row.lever cell * rate =
      -(v + torqueOf ω ((σ * L / 2) • p) + (σ / 2 * rate) • p) axis := by
  simp only [linkRow, ite_true, torqueOf, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, cross_apply]
  fin_cases axis <;> simp <;> ring

/-- **One axis of a joint** between the upper tip of the cell `cell`, of axis `p`, full length `L`,
and the lower tip of the cell `next`, of axis `p'` and full length `L'`. The second tip is `offset`
ahead of the first along the axis. -/
noncomputable def jointRow {κ : Type*} [DecidableEq κ] (cell next : κ) (p p' : ℝ³) (L L' : ℝ)
    (axis : Fin 3) (offset compliance : ℝ) (compliance_nonneg : 0 ≤ compliance) :
    ContactRow κ where
  force b := (if b = cell then -EuclideanSpace.single axis 1 else 0) +
    if b = next then EuclideanSpace.single axis 1 else 0
  torque b := (if b = cell then torqueOf ((L / 2) • p) (-EuclideanSpace.single axis 1) else 0) +
    if b = next then torqueOf (-(L' / 2) • p') (EuclideanSpace.single axis 1) else 0
  lever b := (if b = cell then p axis / 2 else 0) + if b = next then p' axis / 2 else 0
  offset := offset
  compliance := compliance
  compliance_nonneg := compliance_nonneg

/-- **A joint opens as fast as its tips part.** In the velocities `v` and `v'`, the turnings `ω` and
`ω'`, and the elongations `rate` and `rate'` of the two cells, the row opens at the velocity of the
second tip, `v' - ω' × (L'/2) p' - (rate'/2) p'`, less that of the first, `v + ω × (L/2) p +
(rate/2) p`, along the axis. -/
theorem jointRow_opening {κ : Type*} [DecidableEq κ] {cell next : κ} (apart : next ≠ cell)
    (p p' v v' ω ω' : ℝ³) (L L' rate rate' : ℝ) (axis : Fin 3) (offset compliance : ℝ)
    (compliance_nonneg : 0 ≤ compliance) :
    let row := jointRow cell next p p' L L' axis offset compliance compliance_nonneg
    (⟪row.force cell, v⟫ + ⟪row.torque cell, ω⟫ - row.lever cell * rate) +
        (⟪row.force next, v'⟫ + ⟪row.torque next, ω'⟫ - row.lever next * rate') =
      ((v' - torqueOf ω' ((L' / 2) • p') - (rate' / 2) • p') -
        (v + torqueOf ω ((L / 2) • p) + (rate / 2) • p)) axis := by
  simp only [jointRow, ite_true, apart, apart.symm, ite_false, add_zero, zero_add, torqueOf,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, cross_apply]
  fin_cases axis <;> simp <;> ring

/-- **A joint pulls its two cells with opposite forces.** -/
theorem jointRow_force_add {κ : Type*} [DecidableEq κ] {cell next : κ} (apart : next ≠ cell)
    (p p' : ℝ³) (L L' : ℝ) (axis : Fin 3) (offset compliance : ℝ)
    (compliance_nonneg : 0 ≤ compliance) :
    let row := jointRow cell next p p' L L' axis offset compliance compliance_nonneg
    row.force cell + row.force next = 0 := by
  simp [jointRow, apart, apart.symm]

/-! ## The load responses are continuous -/

namespace LoadResponse

/-- No response is continuous. -/
theorem continuous_none : Continuous LoadResponse.none :=
  continuous_const

/-- The linear response is continuous. -/
theorem continuous_linear {F_free F_stall : ℝ} (free_lt_stall : F_free < F_stall) :
    Continuous (linear F_free F_stall free_lt_stall) :=
  continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

/-- The exponential response is continuous. -/
theorem continuous_exponential {s : ℝ} (s_nonneg : 0 ≤ s) :
    Continuous (exponential s s_nonneg) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id).neg

end LoadResponse

/-! ## The problem -/

/-- **A colony in contact**: contacts `ι` and groups of links `l`, with one row along each axis, on
cells `κ`, over a substep of length `h`. -/
structure Colony (ι l κ : Type*) where
  /-- `h`, the length of the substep -/
  h : ℝ
  /-- the contacts and the axes of the links -/
  row : ι ⊕ l × Fin 3 → ContactRow κ
  /-- `H`, the most each contact pulls -/
  hold : ι → ℝ
  /-- the most the links of each group carry together -/
  capacity : l → ℝ
  /-- what resists each cell -/
  resistance : κ → Resistance
  /-- the cells that are held in place, which no force moves -/
  fixed : κ → Bool
  /-- `V`, the velocity each cell has without contact -/
  V : κ → ℝ³
  /-- `Ω`, the angular velocity each cell has without contact -/
  Ω : κ → ℝ³
  /-- `ρ`, the nominal elongation rate of each cell -/
  ρ : κ → ℝ
  /-- `f`, the load response of each cell -/
  f : κ → LoadResponse
  /-- `e`, the rate at which each cell's length yields per unit of axial load -/
  elastic : κ → ℝ
  /-- the axial load each cell's compression holds as the substep begins -/
  held : κ → ℝ
  /-- the substep has a length -/
  h_pos : 0 < h
  /-- cells elongate -/
  ρ_nonneg : ∀ b, 0 ≤ ρ b
  /-- a load never lengthens a cell -/
  elastic_nonneg : ∀ b, 0 ≤ elastic b
  /-- a hold pulls the cells together -/
  hold_nonneg : ∀ j, 0 ≤ hold j
  /-- links carry force -/
  capacity_nonneg : ∀ group, 0 ≤ capacity group

namespace Colony

variable {ι l κ : Type*} [Fintype ι] [Fintype l] (colony : Colony ι l κ)
  (g g' : ι ⊕ l × Fin 3 → ℝ)

/-- **The force of the rows on a cell**, `Σ_j g_j F_jb`. -/
noncomputable def force (b : κ) : ℝ³ :=
  ∑ j, g j • (colony.row j).force b

/-- **The torque of the rows on a cell**, `Σ_j g_j T_jb`. -/
noncomputable def torque (b : κ) : ℝ³ :=
  ∑ j, g j • (colony.row j).torque b

/-- **The axial load of the rows on a cell**, `max(Σ_j Λ_jb g_j, 0)`. -/
noncomputable def load (b : κ) : ℝ :=
  max (∑ j, (colony.row j).lever b * g j) 0

omit [Fintype ι] [Fintype l] in
/-- **The velocity a force gives a cell**, zero for one that is held in place. -/
noncomputable def moved (b : κ) : ℝ³ →ₗ[ℝ] ℝ³ :=
  if colony.fixed b then 0 else (colony.resistance b).moved

omit [Fintype ι] [Fintype l] in
/-- **The angular velocity a torque gives a cell**, zero for one that is held in place. -/
noncomputable def turned (b : κ) : ℝ³ →ₗ[ℝ] ℝ³ :=
  if colony.fixed b then 0 else (colony.resistance b).turned

omit [Fintype ι] [Fintype l] in
/-- The motion that forces give the cells is symmetric in the forces. -/
theorem inner_moved_comm (b : κ) (F G : ℝ³) :
    ⟪F, colony.moved b G⟫ = ⟪G, colony.moved b F⟫ := by
  unfold moved
  split_ifs
  exacts [by simp, inner_axial_comm]

omit [Fintype ι] [Fintype l] in
/-- And so is the turning that torques give them. -/
theorem inner_turned_comm (b : κ) (F G : ℝ³) :
    ⟪F, colony.turned b G⟫ = ⟪G, colony.turned b F⟫ := by
  unfold turned
  split_ifs
  exacts [by simp, inner_axial_comm]

omit [Fintype ι] [Fintype l] in
/-- No force moves a cell against itself, whether the cell is held or not. -/
theorem inner_moved_self_nonneg (b : κ) (F : ℝ³) : 0 ≤ ⟪F, colony.moved b F⟫ := by
  unfold moved
  split_ifs
  exacts [by simp, (colony.resistance b).inner_moved_self_nonneg F]

omit [Fintype ι] [Fintype l] in
/-- And no torque turns it against itself. -/
theorem inner_turned_self_nonneg (b : κ) (T : ℝ³) : 0 ≤ ⟪T, colony.turned b T⟫ := by
  unfold turned
  split_ifs
  exacts [by simp, (colony.resistance b).inner_turned_self_nonneg T]

/-- **The velocity of a cell** under the multipliers `g`. -/
noncomputable def velocity (b : κ) : ℝ³ :=
  colony.moved b (colony.force g b) + colony.V b

/-- **The angular velocity of a cell** under the multipliers `g`. -/
noncomputable def angularVelocity (b : κ) : ℝ³ :=
  colony.turned b (colony.torque g b) + colony.Ω b

/-- **The rate at which a cell's length changes** under the multipliers `g`. -/
noncomputable def lengthRate (b : κ) : ℝ :=
  colony.ρ b * colony.f b (colony.load g b)
    - colony.elastic b * (colony.load g b - colony.held b)

variable [Fintype κ]

/-- **The separation**: the rate at which row `j` opens under a unit multiplier on row `k`. -/
noncomputable def separation : Matrix (ι ⊕ l × Fin 3) (ι ⊕ l × Fin 3) ℝ :=
  Matrix.of fun j k => ∑ b,
    (⟪(colony.row j).force b, colony.moved b ((colony.row k).force b)⟫
      + ⟪(colony.row j).torque b, colony.turned b ((colony.row k).torque b)⟫)

/-- A row of the separation, applied to the multipliers. -/
theorem separation_mulVec (j : ι ⊕ l × Fin 3) :
    (colony.separation *ᵥ g) j = ∑ b,
      (⟪(colony.row j).force b, colony.moved b (colony.force g b)⟫
        + ⟪(colony.row j).torque b, colony.turned b (colony.torque g b)⟫) := by
  simp only [mulVec, dotProduct, separation, Matrix.of_apply, force, torque, map_sum, map_smul,
    inner_sum, real_inner_smul_right, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The work of the multipliers against the separation** is the power of each cell's force and
torque against the motion they give it. -/
theorem dotProduct_separation_mulVec :
    g' ⬝ᵥ colony.separation *ᵥ g = ∑ b,
      (⟪colony.force g' b, colony.moved b (colony.force g b)⟫
        + ⟪colony.torque g' b, colony.turned b (colony.torque g b)⟫) := by
  have scattered : ∀ b, ⟪colony.force g' b, colony.moved b (colony.force g b)⟫
      + ⟪colony.torque g' b, colony.turned b (colony.torque g b)⟫ =
      ∑ j, g' j * (⟪(colony.row j).force b, colony.moved b (colony.force g b)⟫
        + ⟪(colony.row j).torque b, colony.turned b (colony.torque g b)⟫) := by
    intro b
    rw [show colony.force g' b = ∑ j, g' j • (colony.row j).force b from rfl,
      show colony.torque g' b = ∑ j, g' j • (colony.row j).torque b from rfl,
      sum_inner, sum_inner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, real_inner_smul_left, mul_add]
  simp only [dotProduct, separation_mulVec, Finset.mul_sum, scattered]
  exact Finset.sum_comm

omit [Fintype ι] [Fintype l] in
/-- **The separation is symmetric.** -/
theorem transpose_separation : colony.separationᵀ = colony.separation := by
  ext j k
  exact Finset.sum_congr rfl fun b _ => congrArg₂ (· + ·)
    (colony.inner_moved_comm b _ _) (colony.inner_turned_comm b _ _)

omit [Fintype ι] [Fintype l] in
/-- **Forces never bring the cells closer together**: the separation is positive semidefinite. -/
theorem posSemidef_separation [Finite ι] [Finite l] : colony.separation.PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite l
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((conjTranspose_eq_transpose_of_trivial _).trans colony.transpose_separation) fun g => ?_
  rw [star_trivial, dotProduct_separation_mulVec]
  exact Finset.sum_nonneg fun b _ =>
    add_nonneg (colony.inner_moved_self_nonneg b _) (colony.inner_turned_self_nonneg b _)

/-- **The contact problem of a colony.** The gap as the substep begins is the offset of each row
and what the motion its cells have without contact opens. -/
noncomputable def problem : ContactProblem (ι ⊕ l × Fin 3) κ where
  h := colony.h
  φ j := (colony.row j).offset + colony.h * ∑ b,
    (⟪(colony.row j).force b, colony.V b⟫ + ⟪(colony.row j).torque b, colony.Ω b⟫)
  A := colony.separation
  Λ := Matrix.of fun b j => (colony.row j).lever b
  ρ := colony.ρ
  f := colony.f
  elastic := colony.elastic
  held := colony.held
  c j := (colony.row j).compliance
  allowed := allowedForces colony.hold colony.capacity
  h_pos := colony.h_pos
  posSemidef_A := colony.posSemidef_separation
  ρ_nonneg := colony.ρ_nonneg
  elastic_nonneg := colony.elastic_nonneg
  c_nonneg j := (colony.row j).compliance_nonneg
  convex_allowed := convex_allowedForces
  isClosed_allowed := isClosed_allowedForces
  nonempty_allowed := ⟨0, zero_mem_allowedForces colony.hold_nonneg colony.capacity_nonneg⟩

/-- **The gap of the problem is the gap the motion leaves**: the offset of a row, what the motion
of the cells opens over the substep, what their change of length closes, and what the row's
spring allows. -/
theorem gap_problem (j : ι ⊕ l × Fin 3) :
    colony.problem.gap g j = (colony.row j).offset
      + colony.h * ∑ b, (⟪(colony.row j).force b, colony.velocity g b⟫
        + ⟪(colony.row j).torque b, colony.angularVelocity g b⟫
        - (colony.row j).lever b * colony.lengthRate g b)
      + (colony.row j).compliance * g j := by
  have opening := colony.separation_mulVec g j
  have motion : ∑ b, (⟪(colony.row j).force b, colony.velocity g b⟫
        + ⟪(colony.row j).torque b, colony.angularVelocity g b⟫
        - (colony.row j).lever b * colony.lengthRate g b) =
      (colony.separation *ᵥ g) j
        + ∑ b, (⟪(colony.row j).force b, colony.V b⟫ + ⟪(colony.row j).torque b, colony.Ω b⟫)
        - ∑ b, (colony.row j).lever b * (colony.ρ b * colony.f b (colony.load g b))
        + ∑ b, (colony.row j).lever b
          * (colony.elastic b * (colony.load g b - colony.held b)) := by
    rw [opening, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold velocity angularVelocity lengthRate
    rw [inner_add_right, inner_add_right]
    ring
  rw [motion]
  change (colony.row j).offset + colony.h * _ + colony.h * (colony.separation *ᵥ g) j
    - colony.h * ∑ b, (colony.row j).lever b * (colony.ρ b * colony.f b (colony.load g b))
    + colony.h * ∑ b, (colony.row j).lever b
      * (colony.elastic b * (colony.load g b - colony.held b))
    + (colony.row j).compliance * g j = _
  ring

/-- **A colony in contact has one motion.** Where every row is a spring and the load responses
are continuous, exactly one vector of multipliers solves its contact problem, however full the
space is. -/
theorem existsUnique_isSolution (springs : ∀ j, 0 < (colony.row j).compliance)
    (continuous : ∀ b, ContinuousOn (colony.f b) (Set.Ici 0)) :
    ∃! g, colony.problem.IsSolution g :=
  ContactProblem.existsUnique_isSolution continuous springs

end Colony

end MicroSimulator
