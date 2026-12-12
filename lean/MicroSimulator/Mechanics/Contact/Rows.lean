module

public import MicroSimulator.Mechanics.Contact.Complementarity /- ContactProblem -/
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
one axis of a link that holds a pole to a surface. A unit multiplier on row `j` puts a force
`F_jb`, a torque `T_jb`, and an axial load `Λ_jb` on cell `b`. The multipliers `g` together put

  `F_b = Σ_j g_j F_jb`,   `T_b = Σ_j g_j T_jb`,   `load_b = Σ_j g_j Λ_jb`

on it, and the cell answers with the velocity `moved_b F_b + V_b` and the angular velocity
`turned_b T_b + Ω_b`, where `V_b` and `Ω_b` are its motion without contact, and with a change of
length at the rate `ρ_b f(load_b) - e_b (load_b - held_b)`.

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
contact at `t l` along a centerline of length `l`, `|t| ≤ 1/2`, with outward normal `m`, it is
`max(0, t ⟪p, m⟫)`. It is one half at a cap pushed along the axis and zero for a contact on the
side.

An overlap is closed over several substeps, at most `D` in each: the offset is held to `-D`. The
compliance is raised in proportion, so the force of the overlap, offset over compliance, is the
one it would have without the limit.

A link pulls as well as pushes, so it has bounds on both sides and no lever: the structure asks
that a row with a lever only pushes, which is what keeps every axial load from being negative.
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
  /-- `Λ_jb`, the axial load on each cell per unit multiplier -/
  lever : κ → ℝ
  /-- the gap the row has with no force and no motion -/
  offset : ℝ
  /-- `c`, the gap the row gains per unit multiplier -/
  compliance : ℝ
  /-- the least the multiplier may be -/
  lower : EReal
  /-- the most the multiplier may be -/
  upper : EReal
  /-- a row never lowers a load -/
  lever_nonneg : ∀ b, 0 ≤ lever b
  /-- a row is a spring or a rigid constraint -/
  compliance_nonneg : 0 ≤ compliance
  /-- no force is within the bounds, from below -/
  lower_nonpos : lower ≤ 0
  /-- no force is within the bounds, from above -/
  upper_nonneg : 0 ≤ upper
  /-- a row with a lever only pushes -/
  pushes : ∀ b, lever b ≠ 0 → 0 ≤ lower

/-- **The torque of a force** `F` applied at `arm` from a center, `arm × F`. -/
noncomputable def torqueOf (arm F : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (WithLp.ofLp arm ⨯₃ WithLp.ofLp F)

/-- **The lever of a contact** at `t l` along the centerline of a cell of axis `p` and length
`l`, with the normal `m` out of the cell: the share of the cell's elongation that closes it. -/
noncomputable def contactLever (p m : ℝ³) (t : ℝ) : ℝ :=
  max 0 (t * ⟪p, m⟫)

/-- **A lever is at most one half.** -/
theorem contactLever_le_half {p m : ℝ³} {t : ℝ} (unit_p : ‖p‖ = 1) (unit_m : ‖m‖ = 1)
    (on_cell : |t| ≤ 1 / 2) : contactLever p m t ≤ 1 / 2 := by
  have aligned : |⟪p, m⟫| ≤ 1 := by
    simpa [unit_p, unit_m] using abs_real_inner_le_norm p m
  refine max_le (by norm_num) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  nlinarith [abs_nonneg t, abs_nonneg ⟪p, m⟫]

/-- **A cap pushed along the axis has the lever one half.** -/
theorem contactLever_cap {p : ℝ³} (unit_p : ‖p‖ = 1) : contactLever p p (1 / 2) = 1 / 2 := by
  unfold contactLever
  rw [real_inner_self_eq_norm_sq, unit_p]
  norm_num

/-- **A contact on the side has no lever**, as elongation slides past it. -/
theorem contactLever_side {p m : ℝ³} {t : ℝ} (side : ⟪p, m⟫ = 0) : contactLever p m t = 0 := by
  simp [contactLever, side]

/-- **The offset of a contact**: its signed distance `φ`, held to the most `D` that a substep
closes. -/
noncomputable def recoveredOffset (φ D : ℝ) : ℝ :=
  max φ (-D)

/-- **The compliance of a contact** of compliance `c`, raised where the overlap is deeper than
the most `D` that a substep closes. -/
noncomputable def recoveredCompliance (c φ D : ℝ) : ℝ :=
  if φ < -D then c * D / -φ else c

/-- **The limit on recovery leaves the force of an overlap as it is.** -/
theorem recoveredOffset_div_recoveredCompliance {c φ D : ℝ} (D_pos : 0 < D) :
    recoveredOffset φ D / recoveredCompliance c φ D = φ / c := by
  unfold recoveredOffset recoveredCompliance
  split_ifs with deep
  · rw [max_eq_right deep.le, div_div_eq_mul_div, mul_comm c D, neg_mul_neg,
      mul_div_mul_left _ _ D_pos.ne']
  · rw [max_eq_left (not_lt.mp deep)]

/-- **The raised compliance is that of a spring.** -/
theorem recoveredCompliance_pos {c φ D : ℝ} (c_pos : 0 < c) (D_pos : 0 < D) :
    0 < recoveredCompliance c φ D := by
  unfold recoveredCompliance
  split_ifs with deep
  · exact div_pos (mul_pos c_pos D_pos) (by linarith)
  · exact c_pos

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

/-- **A colony in contact**: rows `ι` on cells `κ`, over a substep of length `h`. -/
structure Colony (ι κ : Type*) where
  /-- `h`, the length of the substep -/
  h : ℝ
  /-- the contacts and links -/
  row : ι → ContactRow κ
  /-- what resists each cell -/
  resistance : κ → Resistance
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

namespace Colony

variable {ι κ : Type*} [Fintype ι] (colony : Colony ι κ) (g g' : ι → ℝ)

/-- **The force of the rows on a cell**, `Σ_j g_j F_jb`. -/
noncomputable def force (b : κ) : ℝ³ :=
  ∑ j, g j • (colony.row j).force b

/-- **The torque of the rows on a cell**, `Σ_j g_j T_jb`. -/
noncomputable def torque (b : κ) : ℝ³ :=
  ∑ j, g j • (colony.row j).torque b

/-- **The axial load of the rows on a cell**, `Σ_j Λ_jb g_j`. -/
noncomputable def load (b : κ) : ℝ :=
  ∑ j, (colony.row j).lever b * g j

/-- **The velocity of a cell** under the multipliers `g`. -/
noncomputable def velocity (b : κ) : ℝ³ :=
  (colony.resistance b).moved (colony.force g b) + colony.V b

/-- **The angular velocity of a cell** under the multipliers `g`. -/
noncomputable def angularVelocity (b : κ) : ℝ³ :=
  (colony.resistance b).turned (colony.torque g b) + colony.Ω b

/-- **The rate at which a cell's length changes** under the multipliers `g`. -/
noncomputable def lengthRate (b : κ) : ℝ :=
  colony.ρ b * colony.f b (colony.load g b)
    - colony.elastic b * (colony.load g b - colony.held b)

variable [Fintype κ]

/-- **The separation**: the rate at which row `j` opens under a unit multiplier on row `k`. -/
noncomputable def separation : Matrix ι ι ℝ :=
  Matrix.of fun j k => ∑ b,
    (⟪(colony.row j).force b, (colony.resistance b).moved ((colony.row k).force b)⟫
      + ⟪(colony.row j).torque b, (colony.resistance b).turned ((colony.row k).torque b)⟫)

/-- A row of the separation, applied to the multipliers. -/
theorem separation_mulVec (j : ι) :
    (colony.separation *ᵥ g) j = ∑ b,
      (⟪(colony.row j).force b, (colony.resistance b).moved (colony.force g b)⟫
        + ⟪(colony.row j).torque b, (colony.resistance b).turned (colony.torque g b)⟫) := by
  simp only [mulVec, dotProduct, separation, Matrix.of_apply, force, torque, map_sum, map_smul,
    inner_sum, real_inner_smul_right, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The work of the multipliers against the separation** is the power of each cell's force and
torque against the motion they give it. -/
theorem dotProduct_separation_mulVec :
    g' ⬝ᵥ colony.separation *ᵥ g = ∑ b,
      (⟪colony.force g' b, (colony.resistance b).moved (colony.force g b)⟫
        + ⟪colony.torque g' b, (colony.resistance b).turned (colony.torque g b)⟫) := by
  have scattered : ∀ b, ⟪colony.force g' b, (colony.resistance b).moved (colony.force g b)⟫
      + ⟪colony.torque g' b, (colony.resistance b).turned (colony.torque g b)⟫ =
      ∑ j, g' j * (⟪(colony.row j).force b, (colony.resistance b).moved (colony.force g b)⟫
        + ⟪(colony.row j).torque b, (colony.resistance b).turned (colony.torque g b)⟫) := by
    intro b
    rw [show colony.force g' b = ∑ j, g' j • (colony.row j).force b from rfl,
      show colony.torque g' b = ∑ j, g' j • (colony.row j).torque b from rfl,
      sum_inner, sum_inner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, real_inner_smul_left, mul_add]
  simp only [dotProduct, separation_mulVec, Finset.mul_sum, scattered]
  exact Finset.sum_comm

omit [Fintype ι] in
/-- **The separation is symmetric.** -/
theorem transpose_separation : colony.separationᵀ = colony.separation := by
  ext j k
  exact Finset.sum_congr rfl fun b _ => congrArg₂ (· + ·) inner_axial_comm inner_axial_comm

omit [Fintype ι] in
/-- **Forces never bring the cells closer together**: the separation is positive semidefinite. -/
theorem posSemidef_separation [Finite ι] : colony.separation.PosSemidef := by
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((conjTranspose_eq_transpose_of_trivial _).trans colony.transpose_separation) fun g => ?_
  rw [star_trivial, dotProduct_separation_mulVec]
  exact Finset.sum_nonneg fun b _ =>
    add_nonneg ((colony.resistance b).inner_moved_self_nonneg _)
      ((colony.resistance b).inner_turned_self_nonneg _)

/-- **The contact problem of a colony.** The gap as the substep begins is the offset of each row
and what the motion its cells have without contact opens. -/
noncomputable def problem : ContactProblem ι κ where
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
  lower j := (colony.row j).lower
  upper j := (colony.row j).upper
  h_pos := colony.h_pos
  posSemidef_A := colony.posSemidef_separation
  Λ_nonneg b j := (colony.row j).lever_nonneg b
  ρ_nonneg := colony.ρ_nonneg
  elastic_nonneg := colony.elastic_nonneg
  c_nonneg j := (colony.row j).compliance_nonneg
  within_bounds :=
    ⟨fun _ => 0, fun j => ⟨(colony.row j).lower_nonpos, (colony.row j).upper_nonneg⟩⟩
  pushes b j := (colony.row j).pushes b

/-- **The gap of the problem is the gap the motion leaves**: the offset of a row, what the motion
of the cells opens over the substep, what their change of length closes, and what the row's
spring allows. -/
theorem gap_problem (j : ι) :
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
