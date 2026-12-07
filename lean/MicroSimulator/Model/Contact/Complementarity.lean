module

public import MicroSimulator.Model.Growth.LoadResponse /- LoadResponse, W -/
public import Mathlib.Analysis.Convex.Function /- ConvexOn -/
public import Mathlib.Data.EReal.Basic /- EReal -/
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse /- M⁻¹ -/
public import Mathlib.LinearAlgebra.Matrix.PosDef /- Matrix.PosSemidef, Matrix.PosDef -/
public import Mathlib.Order.Filter.Extr /- IsMinOn -/
public import Mathlib.Topology.Instances.EReal.Lemmas /- continuity of ℝ → EReal -/

/-!
# Contact with growth

Growing rods in contact must stay apart, and a space that is full must be able to stop the growth
that fills it. Both are met by solving growth and contact as one problem over a substep of length
`h`, following the complementarity formulation of Yan, Zhang, and Shelley (2019) with growth that
responds to load as in Weady and colleagues (2024).

## The problem

Each candidate contact is a *row* `j` with a *multiplier* `g_j`, the magnitude of its force along
its normal. The data are

* `φ`, the signed gaps as the substep begins;
* `A`, the *separation*: under the multipliers `g` the rows open at the rate `A g`. It is
  symmetric and positive semidefinite, which says that forces never bring the cells closer
  together;
* `Λ`, the *levers*: row `j` adds `Λ_ij g_j` to the axial load of cell `i`, with a lever of one
  half for a contact on a cap along the axis and zero for a contact on the side;
* `ρ`, the nominal elongation rate of each cell, and `f`, its load response;
* `e`, the rate at which the length of each cell *yields* per unit of its axial load, and the
  load `held` that its compression carries as the substep begins;
* `c`, the compliance of each row, the inverse of its stiffness.

The *axial load* on the cells is `F = Λ g`. The length of a cell changes at the rate
`ρ f(F) - e (F - held)`, and the gap predicted at the end of the substep is

  `gap(g) = φ + h A g - h Λᵀ (ρ ∘ f(Λ g)) + h Λᵀ (e ∘ (Λ g - held)) + c ∘ g`.

The second term is the separation the forces produce, the third is the gap that growth closes,
the fourth is the gap that the yield of the cells opens, and the fifth is the overlap a spring of
stiffness `1/c` allows under force `g`.

## The separation

The engine's documentation writes the separation as `Jᵀ M⁻¹ J`, for `J`, which turns multipliers
into forces and torques on the cells, and `M`, what resists each motion, so that the cells move
at `M⁻¹ J g`. The problem is stated over `A` because the theorems use only that it is symmetric
and positive semidefinite, and because the engine holds the mobility `M⁻¹` and not `M`: a cell
that is fixed has no mobility, and a mobility that vanishes is the inverse of no resistance.
`ContactProblem.ofResistance` is the problem of the documentation, with `A = Jᵀ M⁻¹ J` for a
positive definite `M` and cells that do not yield, so every theorem of the module holds for it.

## The conditions

Each row holds its multiplier between a lower and an upper bound. A contact pushes and never
pulls, so its bounds are `0` and `∞`. The row of a link that holds a pole to a surface has the
bounds `±` the most its links carry. A multiplier `g` *solves* the problem when, for every row,

1. `g_j` lies within its bounds,
2. `gap_j ≥ 0` unless `g_j` is at its upper bound, and
3. `gap_j ≤ 0` unless `g_j` is at its lower bound.

For a contact these are the three classical conditions

  `g_j ≥ 0`,   `gap_j ≥ 0`,   `g_j gap_j = 0`:

a force acts only where a gap is closed, and forces only push.

## The energy

Because a load response never increases, its potential `W` is concave, and the conditions are
those for a minimum, over the bounds, of the convex *energy*

  `E(g) = φ · g + (h/2) gᵀ A g - h Σ_i ρ_i W_i((Λ g)_i) + (h/2) Σ_i e_i ((Λ g)_i - held_i)²`
    `+ ½ Σ_j c_j g_j²`,

whose gradient is `gap(g)`. The yield of a cell is a spring in series with its contacts, and it
adds to the energy what that spring stores. The module proves this in four steps.

1. *The energy lies above its tangents*: `E(g) + gap(g) · (g' - g) ≤ E(g')` for multipliers
   within the bounds, with what the separation and the springs add on the left. This uses that a
   potential lies below its own tangents, and that the yield adds a square that is not negative.
2. *The energy is convex*, because a function above each of its tangents is convex.
3. *Solutions are the minimizers.* A solution's gap does no negative work toward any multiplier
   within the bounds, so by step 1 a solution is a minimizer. Conversely, moving one row of a
   minimizer a little way inside its bounds cannot lower the energy, which by step 1 fixes the
   sign of the gap along the way, and the gap is continuous where the responses are.
4. *Compliance gives exactly one solution.* Where every row is a spring, the energy grows at
   least as a quadratic in every row, so the multipliers of low energy form a compact set and
   the energy has a minimizer on it. Two solutions each lie below the other by what the springs
   store in their difference, so that difference is zero.

So the problem has a solution however full the space is, and the solve of every backend is after
the same one. The convexity rests on facts the structure records: the separation is positive
semidefinite, the levers, the elongation rates, and the rates of yield are not negative, and a
row with a lever has a lower bound that is not negative, so that every load is one a response is
defined for.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **The contact problem of one substep** (Yan, Zhang, and Shelley 2019; Weady et al. 2024).
Rows are indexed by `ι` and the cells by `κ`. -/
structure ContactProblem (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- `h`, the length of the substep -/
  h : ℝ
  /-- `φ`, the signed gap of each row as the substep begins -/
  φ : ι → ℝ
  /-- `A`, the separation: the rate at which the rows open per unit multiplier -/
  A : Matrix ι ι ℝ
  /-- `Λ`, the levers: row `j` adds `Λ i j * g j` to the axial load of cell `i` -/
  Λ : Matrix κ ι ℝ
  /-- `ρ`, the nominal elongation rate of each cell -/
  ρ : κ → ℝ
  /-- `f`, the load response of each cell -/
  f : κ → LoadResponse
  /-- `e`, the rate at which the length of each cell yields per unit of its axial load -/
  elastic : κ → ℝ
  /-- the axial load the compression of each cell holds as the substep begins -/
  held : κ → ℝ
  /-- `c`, the compliance of each row -/
  c : ι → ℝ
  /-- the least each multiplier may be: `0` for a contact -/
  lower : ι → EReal
  /-- the most each multiplier may be: `⊤` for a contact -/
  upper : ι → EReal
  /-- the substep has a length -/
  h_pos : 0 < h
  /-- the separation is symmetric, and forces never bring the cells closer together -/
  posSemidef_A : A.PosSemidef
  /-- a row never lowers a load -/
  Λ_nonneg : ∀ i j, 0 ≤ Λ i j
  /-- cells elongate; a cell that shrinks is not a row of this problem -/
  ρ_nonneg : ∀ i, 0 ≤ ρ i
  /-- a load never lengthens a cell: the yield is that of a spring -/
  elastic_nonneg : ∀ i, 0 ≤ elastic i
  /-- a row is a spring or a rigid constraint -/
  c_nonneg : ∀ j, 0 ≤ c j
  /-- some multiplier lies within the bounds of every row -/
  within_bounds : ∃ g : ι → ℝ, ∀ j, lower j ≤ g j ∧ g j ≤ upper j
  /-- a row with a lever only pushes, so every axial load is at least zero -/
  pushes : ∀ i j, Λ i j ≠ 0 → 0 ≤ lower j

namespace ContactProblem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (problem : ContactProblem ι κ) (g : ι → ℝ)

/-- **The axial load** on each cell, `Λ g`. -/
def load : κ → ℝ :=
  problem.Λ *ᵥ g

/-- **The elongation rate under load** of each cell, `ρ ∘ f(Λ g)`. -/
def elongation : κ → ℝ :=
  fun i => problem.ρ i * problem.f i (problem.load g i)

/-- **The rate of yield** of each cell, `e ∘ (Λ g - held)`: how fast its length gives way to the
load it carries beyond the load its compression holds. -/
def yieldRate : κ → ℝ :=
  fun i => problem.elastic i * (problem.load g i - problem.held i)

/-- **The predicted gap**,
`gap(g) = φ + h A g - h Λᵀ (ρ ∘ f(Λ g)) + h Λᵀ (e ∘ (Λ g - held)) + c ∘ g`. -/
def gap : ι → ℝ :=
  fun j => problem.φ j + problem.h * (problem.A *ᵥ g) j
    - problem.h * (problem.Λᵀ *ᵥ problem.elongation g) j
    + problem.h * (problem.Λᵀ *ᵥ problem.yieldRate g) j + problem.c j * g j

/-- **The multipliers within their bounds.** -/
def feasible : Set (ι → ℝ) :=
  {g | ∀ j, problem.lower j ≤ g j ∧ g j ≤ problem.upper j}

/-- **Solutions.** A multiplier within its bounds whose gap is at least zero unless the row is at
its upper bound, and at most zero unless the row is at its lower bound. -/
structure IsSolution : Prop where
  /-- every multiplier lies within its bounds -/
  within : g ∈ problem.feasible
  /-- a gap is at least zero unless its row is at its upper bound -/
  gap_nonneg : ∀ j, g j < problem.upper j → 0 ≤ problem.gap g j
  /-- a gap is at most zero unless its row is at its lower bound -/
  gap_nonpos : ∀ j, problem.lower j < g j → problem.gap g j ≤ 0

/-- **The energy**, `E(g) = φ · g + (h/2) gᵀ A g - h Σ_i ρ_i W_i((Λ g)_i)`
`+ (h/2) Σ_i e_i ((Λ g)_i - held_i)² + ½ Σ_j c_j g_j²`. -/
noncomputable def energy : ℝ :=
  problem.φ ⬝ᵥ g + problem.h / 2 * (g ⬝ᵥ problem.A *ᵥ g)
    - problem.h * ∑ i, problem.ρ i * (problem.f i).W (problem.load g i)
    + problem.h / 2 * ∑ i, problem.elastic i * (problem.load g i - problem.held i) ^ 2
    + 1 / 2 * ∑ j, problem.c j * g j ^ 2

variable {problem g}

/-- **The classical conditions.** Where every row is a contact, with bounds `0` and `∞`, a
solution is a multiplier with `g ≥ 0`, `gap ≥ 0`, and `g_j gap_j = 0` on every row. -/
theorem isSolution_iff_classical
    (contacts : ∀ j, problem.lower j = 0 ∧ problem.upper j = ⊤) :
    problem.IsSolution g ↔
      (∀ j, 0 ≤ g j) ∧ (∀ j, 0 ≤ problem.gap g j) ∧ ∀ j, g j * problem.gap g j = 0 := by
  constructor
  · intro solution
    have g_nonneg : ∀ j, 0 ≤ g j := by
      intro j
      have lower_le := (solution.within j).1
      rw [(contacts j).1] at lower_le
      exact EReal.coe_nonneg.mp lower_le
    have gap_nonneg : ∀ j, 0 ≤ problem.gap g j := by
      intro j
      apply solution.gap_nonneg j
      rw [(contacts j).2]
      exact EReal.coe_lt_top (g j)
    refine ⟨g_nonneg, gap_nonneg, ?_⟩
    intro j
    rcases (g_nonneg j).eq_or_lt with g_zero | g_pos
    · rw [← g_zero, zero_mul]
    · have gap_nonpos : problem.gap g j ≤ 0 := by
        apply solution.gap_nonpos j
        rw [(contacts j).1]
        exact EReal.coe_pos.mpr g_pos
      rw [le_antisymm gap_nonpos (gap_nonneg j), mul_zero]
  · rintro ⟨g_nonneg, gap_nonneg, complementary⟩
    refine { within := ?_, gap_nonneg := ?_, gap_nonpos := ?_ }
    · intro j
      rw [(contacts j).1, (contacts j).2]
      exact ⟨EReal.coe_nonneg.mpr (g_nonneg j), le_top⟩
    · intro j _
      exact gap_nonneg j
    · intro j lower_lt
      rw [(contacts j).1] at lower_lt
      have g_pos : 0 < g j := EReal.coe_pos.mp lower_lt
      have gap_zero : problem.gap g j = 0 :=
        (mul_eq_zero.mp (complementary j)).resolve_left g_pos.ne'
      exact gap_zero.le

/-- **Every load is one a response is defined for.** Within the bounds, no axial load is
negative. -/
theorem load_nonneg (within : g ∈ problem.feasible) (i : κ) : 0 ≤ problem.load g i := by
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ problem.Λ i j * g j
  by_cases lever_zero : problem.Λ i j = 0
  · rw [lever_zero, zero_mul]
  · have lower_nonneg := problem.pushes i j lever_zero
    have g_nonneg : 0 ≤ g j := EReal.coe_nonneg.mp (lower_nonneg.trans (within j).1)
    exact mul_nonneg (problem.Λ_nonneg i j) g_nonneg

/-- The separation matrix is symmetric. -/
theorem transpose_A : problem.Aᵀ = problem.A := by
  have hermitian := problem.posSemidef_A.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hermitian

/-- The separation matrix acts symmetrically, `x · A y = y · A x`. -/
theorem dotProduct_A_comm (x y : ι → ℝ) : x ⬝ᵥ problem.A *ᵥ y = y ⬝ᵥ problem.A *ᵥ x := by
  rw [dotProduct_mulVec, ← vecMul_transpose, problem.transpose_A, dotProduct_comm]

/-- Forces never bring the cells closer together, `0 ≤ x · A x`. -/
theorem dotProduct_A_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ problem.A *ᵥ x := by
  have nonneg := problem.posSemidef_A.dotProduct_mulVec_nonneg x
  simpa only [star_trivial] using nonneg

/-- The gap as one expression in vectors. -/
theorem gap_eq :
    problem.gap g = problem.φ + problem.h • problem.A *ᵥ g
      - problem.h • problem.Λᵀ *ᵥ problem.elongation g
      + problem.h • problem.Λᵀ *ᵥ problem.yieldRate g + problem.c * g := by
  funext j
  simp [gap]

/-- The work of the growth term over a change of multipliers is the elongation times the change
of load. -/
theorem growth_work (g' : ι → ℝ) :
    (problem.Λᵀ *ᵥ problem.elongation g) ⬝ᵥ (g' - g) =
      ∑ i, problem.ρ i * problem.f i (problem.load g i) *
        (problem.load g' i - problem.load g i) := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_sub]
  rfl

/-- The work of the yield term over a change of multipliers is the rate of yield times the change
of load. -/
theorem yield_work (g' : ι → ℝ) :
    (problem.Λᵀ *ᵥ problem.yieldRate g) ⬝ᵥ (g' - g) =
      ∑ i, problem.elastic i * (problem.load g i - problem.held i) *
        (problem.load g' i - problem.load g i) := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_sub]
  rfl

/-- **The energy lies above its tangents.** Between two multipliers within the bounds, the energy
rises by at least the gap times the change, plus what the separation and the springs add:
`E(g) + gap(g) · d + (h/2) d · A d + ½ Σ c d² ≤ E(g')` for `d = g' - g`. -/
theorem energy_tangent_le {g' : ι → ℝ} (within : g ∈ problem.feasible)
    (within' : g' ∈ problem.feasible) :
    problem.energy g + problem.gap g ⬝ᵥ (g' - g)
      + problem.h / 2 * ((g' - g) ⬝ᵥ problem.A *ᵥ (g' - g))
      + 1 / 2 * ∑ j, problem.c j * (g' j - g j) ^ 2 ≤ problem.energy g' := by
  have h_pos := problem.h_pos
  -- the quadratic term of the separation
  have separation : g' ⬝ᵥ problem.A *ᵥ g' =
      g ⬝ᵥ problem.A *ᵥ g + 2 * ((problem.A *ᵥ g) ⬝ᵥ (g' - g))
        + (g' - g) ⬝ᵥ problem.A *ᵥ (g' - g) := by
    have symmetric := problem.dotProduct_A_comm g g'
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [dotProduct_comm (problem.A *ᵥ g) g', dotProduct_comm (problem.A *ᵥ g) g]
    linarith
  -- the quadratic term of the springs
  have springs : ∑ j, problem.c j * g' j ^ 2 =
      ∑ j, problem.c j * g j ^ 2 + 2 * ((problem.c * g) ⬝ᵥ (g' - g))
        + ∑ j, problem.c j * (g' j - g j) ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.mul_apply, Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- the potential of each cell lies below its tangent
  have potentials : ∑ i, problem.ρ i * (problem.f i).W (problem.load g' i) ≤
      ∑ i, problem.ρ i * (problem.f i).W (problem.load g i)
        + (problem.Λᵀ *ᵥ problem.elongation g) ⬝ᵥ (g' - g) := by
    rw [growth_work, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have tangent := (problem.f i).W_le_tangent (load_nonneg within i) (load_nonneg within' i)
    have scaled := mul_le_mul_of_nonneg_left tangent (problem.ρ_nonneg i)
    linarith
  have scaled_potentials := mul_le_mul_of_nonneg_left potentials h_pos.le
  -- the quadratic term of the yield, whose square is not negative
  have yielding : ∑ i, problem.elastic i * (problem.load g' i - problem.held i) ^ 2 =
      ∑ i, problem.elastic i * (problem.load g i - problem.held i) ^ 2
        + 2 * ((problem.Λᵀ *ᵥ problem.yieldRate g) ⬝ᵥ (g' - g))
        + ∑ i, problem.elastic i * (problem.load g' i - problem.load g i) ^ 2 := by
    rw [yield_work, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have stretch_nonneg :
      0 ≤ problem.h / 2 * ∑ i, problem.elastic i * (problem.load g' i - problem.load g i) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (problem.elastic_nonneg i) (sq_nonneg _))
  have work : problem.gap g ⬝ᵥ (g' - g) =
      problem.φ ⬝ᵥ (g' - g) + problem.h * ((problem.A *ᵥ g) ⬝ᵥ (g' - g))
        - problem.h * ((problem.Λᵀ *ᵥ problem.elongation g) ⬝ᵥ (g' - g))
        + problem.h * ((problem.Λᵀ *ᵥ problem.yieldRate g) ⬝ᵥ (g' - g))
        + (problem.c * g) ⬝ᵥ (g' - g) := by
    rw [gap_eq]
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have linear : problem.φ ⬝ᵥ g' = problem.φ ⬝ᵥ g + problem.φ ⬝ᵥ (g' - g) := by
    rw [dotProduct_sub]
    ring
  unfold energy
  rw [work, separation, springs, linear, yielding]
  linarith

/-- A solution's gap does no negative work toward any multiplier within the bounds. -/
theorem IsSolution.gap_mul_nonneg (solution : problem.IsSolution g) {g' : ι → ℝ}
    (within' : g' ∈ problem.feasible) (j : ι) : 0 ≤ problem.gap g j * (g' j - g j) := by
  rcases lt_trichotomy (problem.gap g j) 0 with gap_neg | gap_zero | gap_pos
  · have at_upper : problem.upper j ≤ g j := by
      by_contra below_upper
      exact absurd (solution.gap_nonneg j (not_le.mp below_upper)) (not_le.mpr gap_neg)
    have g'_le : g' j ≤ g j := EReal.coe_le_coe_iff.mp ((within' j).2.trans at_upper)
    exact mul_nonneg_of_nonpos_of_nonpos gap_neg.le (by linarith)
  · rw [gap_zero, zero_mul]
  · have at_lower : (g j : EReal) ≤ problem.lower j := by
      by_contra above_lower
      exact absurd (solution.gap_nonpos j (not_le.mp above_lower)) (not_le.mpr gap_pos)
    have g_le : g j ≤ g' j := EReal.coe_le_coe_iff.mp (at_lower.trans (within' j).1)
    exact mul_nonneg gap_pos.le (by linarith)

/-- **A solution minimizes the energy**, and by at least what the springs store in the
difference: `E(g) + ½ Σ c (g' - g)² ≤ E(g')` for every `g'` within the bounds. -/
theorem IsSolution.energy_le (solution : problem.IsSolution g) {g' : ι → ℝ}
    (within' : g' ∈ problem.feasible) :
    problem.energy g + 1 / 2 * ∑ j, problem.c j * (g' j - g j) ^ 2 ≤ problem.energy g' := by
  have tangent := energy_tangent_le solution.within within'
  have work_nonneg : 0 ≤ problem.gap g ⬝ᵥ (g' - g) :=
    Finset.sum_nonneg fun j _ => solution.gap_mul_nonneg within' j
  have separation_nonneg := problem.dotProduct_A_nonneg (g' - g)
  have scaled_nonneg : 0 ≤ problem.h / 2 * ((g' - g) ⬝ᵥ problem.A *ᵥ (g' - g)) :=
    mul_nonneg (by linarith [problem.h_pos]) separation_nonneg
  linarith

/-- The multipliers within the bounds form a convex set. -/
theorem convex_feasible : Convex ℝ problem.feasible := by
  intro g within g' within' a b a_nonneg b_nonneg sum_one j
  have between : min (g j) (g' j) ≤ a * g j + b * g' j ∧ a * g j + b * g' j ≤ max (g j) (g' j) := by
    have b_eq : b = 1 - a := by linarith
    subst b_eq
    constructor
    · rcases le_total (g j) (g' j) with g_le | g'_le
      · rw [min_eq_left g_le]
        nlinarith
      · rw [min_eq_right g'_le]
        nlinarith
    · rcases le_total (g j) (g' j) with g_le | g'_le
      · rw [max_eq_right g_le]
        nlinarith
      · rw [max_eq_left g'_le]
        nlinarith
  have lower_le_min : problem.lower j ≤ ((min (g j) (g' j) : ℝ) : EReal) := by
    rcases le_total (g j) (g' j) with g_le | g'_le
    · rw [min_eq_left g_le]
      exact (within j).1
    · rw [min_eq_right g'_le]
      exact (within' j).1
  have max_le_upper : ((max (g j) (g' j) : ℝ) : EReal) ≤ problem.upper j := by
    rcases le_total (g j) (g' j) with g_le | g'_le
    · rw [max_eq_right g_le]
      exact (within' j).2
    · rw [max_eq_left g'_le]
      exact (within j).2
  change problem.lower j ≤ ((a * g j + b * g' j : ℝ) : EReal) ∧
    ((a * g j + b * g' j : ℝ) : EReal) ≤ problem.upper j
  exact ⟨lower_le_min.trans (EReal.coe_le_coe_iff.mpr between.1),
    (EReal.coe_le_coe_iff.mpr between.2).trans max_le_upper⟩

/-- **The energy is convex** over the bounds. A function that lies above each of its tangents is
convex. -/
theorem convexOn_energy : ConvexOn ℝ problem.feasible problem.energy := by
  refine ⟨convex_feasible, ?_⟩
  intro g within g' within' a b a_nonneg b_nonneg sum_one
  set z := a • g + b • g' with z_def
  have within_z : z ∈ problem.feasible := convex_feasible within within' a_nonneg b_nonneg sum_one
  have tangent := energy_tangent_le within_z within
  have tangent' := energy_tangent_le within_z within'
  have separation_nonneg := problem.dotProduct_A_nonneg (g - z)
  have separation_nonneg' := problem.dotProduct_A_nonneg (g' - z)
  have springs_nonneg : 0 ≤ ∑ j, problem.c j * (g j - z j) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (problem.c_nonneg j) (sq_nonneg _)
  have springs_nonneg' : 0 ≤ ∑ j, problem.c j * (g' j - z j) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (problem.c_nonneg j) (sq_nonneg _)
  have half_h_nonneg : 0 ≤ problem.h / 2 := by linarith [problem.h_pos]
  have above : problem.energy z + problem.gap z ⬝ᵥ (g - z) ≤ problem.energy g := by
    nlinarith [mul_nonneg half_h_nonneg separation_nonneg]
  have above' : problem.energy z + problem.gap z ⬝ᵥ (g' - z) ≤ problem.energy g' := by
    nlinarith [mul_nonneg half_h_nonneg separation_nonneg']
  have balanced : a * (problem.gap z ⬝ᵥ (g - z)) + b * (problem.gap z ⬝ᵥ (g' - z)) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add]
    have cancels : a • (g - z) + b • (g' - z) = 0 := by
      have b_eq : b = 1 - a := by linarith
      rw [z_def, b_eq]
      module
    rw [cancels, dotProduct_zero]
  have scaled := mul_le_mul_of_nonneg_left above a_nonneg
  have scaled' := mul_le_mul_of_nonneg_left above' b_nonneg
  simp only [smul_eq_mul]
  have b_eq : b = 1 - a := by linarith
  subst b_eq
  nlinarith

/-- **Compliance makes the solution unique.** Where every row is a spring, two solutions are
equal. -/
theorem IsSolution.eq_of_springs (springs : ∀ j, 0 < problem.c j) {g' : ι → ℝ}
    (solution : problem.IsSolution g) (solution' : problem.IsSolution g') : g = g' := by
  have below := solution.energy_le solution'.within
  have below' := solution'.energy_le solution.within
  have same_stored : ∑ j, problem.c j * (g j - g' j) ^ 2 = ∑ j, problem.c j * (g' j - g j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  have stored_nonneg : ∀ j ∈ Finset.univ, 0 ≤ problem.c j * (g' j - g j) ^ 2 :=
    fun j _ => mul_nonneg (problem.c_nonneg j) (sq_nonneg _)
  have stored_zero : ∑ j, problem.c j * (g' j - g j) ^ 2 = 0 := by
    have stored_nonneg_sum := Finset.sum_nonneg stored_nonneg
    linarith
  funext j
  have row_zero := (Finset.sum_eq_zero_iff_of_nonneg stored_nonneg).mp stored_zero j
    (Finset.mem_univ j)
  have difference_zero : (g' j - g j) ^ 2 = 0 :=
    (mul_eq_zero.mp row_zero).resolve_left (springs j).ne'
  have equal : g' j - g j = 0 := by
    exact pow_eq_zero_iff (two_ne_zero) |>.mp difference_zero
  linarith

/-- Where the load responses are continuous, each gap is a continuous function of the
multipliers within the bounds. -/
theorem continuousOn_gap (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0)) (j : ι) :
    ContinuousOn (fun g => problem.gap g j) problem.feasible := by
  have continuous_load : ∀ i, Continuous fun g : ι → ℝ => problem.load g i := by
    intro i
    unfold load mulVec dotProduct
    fun_prop
  have response : ∀ i,
      ContinuousOn (fun g => problem.f i (problem.load g i)) problem.feasible :=
    fun i => (continuous i).comp (continuous_load i).continuousOn
      fun g within => load_nonneg within i
  have separation : Continuous fun g : ι → ℝ => (problem.A *ᵥ g) j := by
    unfold mulVec dotProduct
    fun_prop
  have growth :
      ContinuousOn (fun g => (problem.Λᵀ *ᵥ problem.elongation g) j) problem.feasible := by
    unfold mulVec dotProduct elongation
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (continuousOn_const.mul (response i))
  have yielding : Continuous fun g : ι → ℝ => (problem.Λᵀ *ᵥ problem.yieldRate g) j := by
    unfold mulVec dotProduct yieldRate
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.mul ((continuous_load i).sub continuous_const))
  unfold gap
  exact (((continuousOn_const.add (continuousOn_const.mul separation.continuousOn)).sub
    (continuousOn_const.mul growth)).add (continuousOn_const.mul yielding.continuousOn)).add
    (continuousOn_const.mul (continuous_apply j).continuousOn)

/-- At a minimizer, the gap of a row does not point along any direction in which the row can
move within the bounds. Here `σ` is the direction, `1` or `-1`, and `δ` how far the row can
move. -/
private theorem direction_mul_gap_nonneg [DecidableEq ι]
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0))
    (within : g ∈ problem.feasible) (minimal : IsMinOn problem.energy problem.feasible g)
    (j : ι) (σ δ : ℝ) (δ_pos : 0 < δ)
    (path_within : ∀ t ∈ Set.Icc 0 δ, Function.update g j (g j + σ * t) ∈ problem.feasible) :
    0 ≤ σ * problem.gap g j := by
  set path : ℝ → ι → ℝ := fun t => Function.update g j (g j + σ * t) with path_def
  have path_zero : path 0 = g := by simp [path_def]
  have continuous_path : Continuous path := continuous_const.update j (by fun_prop)
  have continuous_gap : ContinuousOn (fun t => σ * problem.gap (path t) j) (Set.Icc 0 δ) :=
    continuousOn_const.mul
      ((continuousOn_gap continuous j).comp continuous_path.continuousOn path_within)
  have along : ∀ t ∈ Set.Ioc 0 δ, 0 ≤ σ * problem.gap (path t) j := by
    rintro t ⟨t_pos, t_le⟩
    have within_t := path_within t ⟨t_pos.le, t_le⟩
    have tangent := energy_tangent_le within_t within
    have minimal_t := isMinOn_iff.mp minimal (path t) within_t
    have work : problem.gap (path t) ⬝ᵥ (g - path t) = -(σ * t) * problem.gap (path t) j := by
      have difference : g - path t = Pi.single j (-(σ * t)) := by
        funext k
        by_cases k_eq : k = j
        · subst k_eq
          simp [path_def]
        · simp [path_def, k_eq]
      rw [difference, dotProduct_single]
      ring
    have separation_nonneg := problem.dotProduct_A_nonneg (g - path t)
    have springs_nonneg : 0 ≤ ∑ k, problem.c k * (g k - path t k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (problem.c_nonneg k) (sq_nonneg _)
    have scaled_nonneg : 0 ≤ problem.h / 2 * ((g - path t) ⬝ᵥ problem.A *ᵥ (g - path t)) :=
      mul_nonneg (by linarith [problem.h_pos]) separation_nonneg
    have product_nonneg : 0 ≤ t * (σ * problem.gap (path t) j) := by
      rw [work] at tangent
      linarith
    exact (mul_nonneg_iff_of_pos_left t_pos).mp product_nonneg
  have zero_in_closure : (0 : ℝ) ∈ closure (Set.Ioc 0 δ) := by
    rw [closure_Ioc δ_pos.ne]
    exact Set.left_mem_Icc.mpr δ_pos.le
  have limit := ContinuousWithinAt.closure_le zero_in_closure continuousWithinAt_const
    ((continuous_gap 0 (Set.left_mem_Icc.mpr δ_pos.le)).mono Set.Ioc_subset_Icc_self) along
  simpa only [path_zero] using limit

/-- **Solutions are the minimizers of the energy.** Where the load responses are continuous, a
multiplier solves the problem exactly when it minimizes the energy over the bounds. -/
theorem isSolution_iff_isMinOn
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0)) :
    problem.IsSolution g ↔ g ∈ problem.feasible ∧ IsMinOn problem.energy problem.feasible g := by
  classical
  constructor
  · intro solution
    refine ⟨solution.within, isMinOn_iff.mpr fun g' within' => ?_⟩
    have below := solution.energy_le within'
    have springs_nonneg : 0 ≤ ∑ j, problem.c j * (g' j - g j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (problem.c_nonneg j) (sq_nonneg _)
    linarith
  · rintro ⟨within, minimal⟩
    refine { within := within, gap_nonneg := ?_, gap_nonpos := ?_ }
    · intro j below_upper
      obtain ⟨x, g_lt_x, x_lt_upper⟩ := EReal.lt_iff_exists_real_btwn.mp below_upper
      have room : 0 < x - g j := sub_pos.mpr (EReal.coe_lt_coe_iff.mp g_lt_x)
      have moved := direction_mul_gap_nonneg continuous within minimal j 1 (x - g j) room ?_
      · simpa using moved
      · rintro t ⟨t_nonneg, t_le⟩ k
        by_cases k_eq : k = j
        · subst k_eq
          rw [Function.update_self]
          refine ⟨(within k).1.trans (EReal.coe_le_coe_iff.mpr (by linarith)), ?_⟩
          exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans x_lt_upper.le
        · rw [Function.update_of_ne k_eq]
          exact within k
    · intro j above_lower
      obtain ⟨x, lower_lt_x, x_lt_g⟩ := EReal.lt_iff_exists_real_btwn.mp above_lower
      have room : 0 < g j - x := sub_pos.mpr (EReal.coe_lt_coe_iff.mp x_lt_g)
      have moved := direction_mul_gap_nonneg continuous within minimal j (-1) (g j - x) room ?_
      · linarith
      · rintro t ⟨t_nonneg, t_le⟩ k
        by_cases k_eq : k = j
        · subst k_eq
          rw [Function.update_self]
          refine ⟨lower_lt_x.le.trans (EReal.coe_le_coe_iff.mpr (by linarith)), ?_⟩
          exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (within k).2
        · rw [Function.update_of_ne k_eq]
          exact within k

/-- The multipliers within the bounds form a closed set. -/
theorem isClosed_feasible : IsClosed problem.feasible := by
  have as_intersection : problem.feasible =
      ⋂ j, (fun g : ι → ℝ => (g j : EReal)) ⁻¹' Set.Icc (problem.lower j) (problem.upper j) := by
    ext g
    simp [feasible]
  rw [as_intersection]
  exact isClosed_iInter fun j =>
    isClosed_Icc.preimage (continuous_coe_real_ereal.comp (continuous_apply j))

/-- The energy is a continuous function of the multipliers within the bounds. -/
theorem continuousOn_energy : ContinuousOn problem.energy problem.feasible := by
  have continuous_load : ∀ i, Continuous fun g : ι → ℝ => problem.load g i := by
    intro i
    unfold load mulVec dotProduct
    fun_prop
  have potentials : ContinuousOn
      (fun g => ∑ i, problem.ρ i * (problem.f i).W (problem.load g i)) problem.feasible :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (((problem.f i).continuousOn_W).comp
        (continuous_load i).continuousOn fun g within => load_nonneg within i)
  have linear : Continuous fun g : ι → ℝ => problem.φ ⬝ᵥ g := by
    unfold dotProduct
    fun_prop
  have separation : Continuous fun g : ι → ℝ => g ⬝ᵥ problem.A *ᵥ g := by
    unfold mulVec dotProduct
    fun_prop
  have yielding : Continuous fun g : ι → ℝ =>
      ∑ i, problem.elastic i * (problem.load g i - problem.held i) ^ 2 :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_load i).sub continuous_const).pow 2)
  have springs : Continuous fun g : ι → ℝ => ∑ j, problem.c j * g j ^ 2 := by
    fun_prop
  unfold energy
  exact ((((linear.continuousOn).add (continuousOn_const.mul separation.continuousOn)).sub
    (continuousOn_const.mul potentials)).add (continuousOn_const.mul yielding.continuousOn)).add
    (continuousOn_const.mul springs.continuousOn)

/-- **The energy grows with the multipliers.** Within the bounds it is at least a quadratic in
each row, `Σ_j (b_j g_j + ½ c_j g_j²)` with `b = φ - h Λᵀ ρ`, because a potential is at most its
load, forces never bring the cells together, and what the yield stores is not negative. -/
theorem quadratic_le_energy (within : g ∈ problem.feasible) :
    ∑ j, ((problem.φ j - problem.h * (problem.Λᵀ *ᵥ problem.ρ) j) * g j
      + 1 / 2 * (problem.c j * g j ^ 2)) ≤ problem.energy g := by
  have potentials : ∑ i, problem.ρ i * (problem.f i).W (problem.load g i) ≤
      (problem.Λᵀ *ᵥ problem.ρ) ⬝ᵥ g := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left ((problem.f i).W_le_self (load_nonneg within i))
      (problem.ρ_nonneg i)
  have scaled := mul_le_mul_of_nonneg_left potentials problem.h_pos.le
  have separation_nonneg := problem.dotProduct_A_nonneg g
  have scaled_nonneg : 0 ≤ problem.h / 2 * (g ⬝ᵥ problem.A *ᵥ g) :=
    mul_nonneg (by linarith [problem.h_pos]) separation_nonneg
  have yield_nonneg :
      0 ≤ problem.h / 2 * ∑ i, problem.elastic i * (problem.load g i - problem.held i) ^ 2 :=
    mul_nonneg (by linarith [problem.h_pos]) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (problem.elastic_nonneg i) (sq_nonneg _))
  have regrouped : ∑ j, ((problem.φ j - problem.h * (problem.Λᵀ *ᵥ problem.ρ) j) * g j
      + 1 / 2 * (problem.c j * g j ^ 2)) =
      problem.φ ⬝ᵥ g - problem.h * ((problem.Λᵀ *ᵥ problem.ρ) ⬝ᵥ g)
        + 1 / 2 * ∑ j, problem.c j * g j ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [regrouped]
  unfold energy
  linarith

/-- **A solution exists.** Where every row is a spring and the load responses are continuous, the
energy has a minimizer over the bounds, and the minimizer solves the problem. -/
theorem exists_isSolution
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0))
    (springs : ∀ j, 0 < problem.c j) :
    ∃ g, problem.IsSolution g := by
  obtain ⟨g₀, within₀⟩ := problem.within_bounds
  set b : ι → ℝ := fun j => problem.φ j - problem.h * (problem.Λᵀ *ᵥ problem.ρ) j with b_def
  -- each row's quadratic is at least a quarter of its spring term, less a constant
  have row_bound : ∀ (g : ι → ℝ) (j : ι),
      1 / 4 * (problem.c j * g j ^ 2) - b j ^ 2 / problem.c j ≤
        b j * g j + 1 / 2 * (problem.c j * g j ^ 2) := by
    intro g j
    have c_pos := springs j
    have square : b j * g j + 1 / 2 * (problem.c j * g j ^ 2)
        - (1 / 4 * (problem.c j * g j ^ 2) - b j ^ 2 / problem.c j) =
        (problem.c j * g j / 2 + b j) ^ 2 / problem.c j := by
      field_simp
      ring
    have square_nonneg : 0 ≤ (problem.c j * g j / 2 + b j) ^ 2 / problem.c j := by positivity
    linarith
  set T : ℝ := problem.energy g₀ + ∑ j, b j ^ 2 / problem.c j with T_def
  -- the multipliers of low energy lie in a box
  set low : Set (ι → ℝ) := problem.feasible ∩ problem.energy ⁻¹' Set.Iic (problem.energy g₀)
    with low_def
  have low_bounded : low ⊆
      Set.Icc (fun j => -(4 * T / problem.c j + 1)) (fun j => 4 * T / problem.c j + 1) := by
    rintro g ⟨within, energy_le⟩
    have energy_le : problem.energy g ≤ problem.energy g₀ := energy_le
    have quadratic := quadratic_le_energy within
    have summed : ∑ j, (1 / 4 * (problem.c j * g j ^ 2) - b j ^ 2 / problem.c j) ≤
        problem.energy g :=
      (Finset.sum_le_sum fun j _ => row_bound g j).trans quadratic
    rw [Finset.sum_sub_distrib] at summed
    have row : ∀ k, 1 / 4 * (problem.c k * g k ^ 2) ≤ T := by
      intro k
      have single : 1 / 4 * (problem.c k * g k ^ 2) ≤
          ∑ j, 1 / 4 * (problem.c j * g j ^ 2) :=
        Finset.single_le_sum (f := fun j => 1 / 4 * (problem.c j * g j ^ 2))
          (fun j _ => by
            have c_pos := springs j
            positivity) (Finset.mem_univ k)
      linarith
    have magnitude : ∀ k, |g k| ≤ 4 * T / problem.c k + 1 := by
      intro k
      have c_pos := springs k
      have square_le : g k ^ 2 ≤ 4 * T / problem.c k := by
        rw [le_div_iff₀ c_pos]
        nlinarith [row k]
      have abs_sq : |g k| ^ 2 = g k ^ 2 := sq_abs (g k)
      nlinarith [abs_nonneg (g k), sq_nonneg (|g k| - 1)]
    exact ⟨fun k => (abs_le.mp (magnitude k)).1, fun k => (abs_le.mp (magnitude k)).2⟩
  have low_closed : IsClosed low :=
    continuousOn_energy.preimage_isClosed_of_isClosed isClosed_feasible isClosed_Iic
  have low_compact : IsCompact low := isCompact_Icc.of_isClosed_subset low_closed low_bounded
  have low_nonempty : low.Nonempty := ⟨g₀, within₀, le_rfl⟩
  obtain ⟨g, ⟨within, energy_le⟩, minimal_low⟩ :=
    low_compact.exists_isMinOn low_nonempty (continuousOn_energy.mono Set.inter_subset_left)
  have energy_le : problem.energy g ≤ problem.energy g₀ := energy_le
  have minimal : IsMinOn problem.energy problem.feasible g := by
    rw [isMinOn_iff]
    intro g' within'
    rcases le_or_gt (problem.energy g') (problem.energy g₀) with low_energy | high_energy
    · exact isMinOn_iff.mp minimal_low g' ⟨within', low_energy⟩
    · linarith
  exact ⟨g, (isSolution_iff_isMinOn continuous).mpr ⟨within, minimal⟩⟩

/-- **Compliance gives exactly one solution.** Where every row is a spring and the load responses
are continuous, the problem has one solution and no other. -/
theorem existsUnique_isSolution
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0))
    (springs : ∀ j, 0 < problem.c j) :
    ∃! g, problem.IsSolution g := by
  obtain ⟨g, solution⟩ := exists_isSolution continuous springs
  exact ⟨g, solution, fun g' solution' => IsSolution.eq_of_springs springs solution' solution⟩

/-! ## The problem of a resistance -/

section Resistance

variable {ν : Type*} [Fintype ν] [DecidableEq ν] (h : ℝ) (φ : ι → ℝ) (J : Matrix ν ι ℝ)
  (M : Matrix ν ν ℝ) (Λ : Matrix κ ι ℝ) (ρ : κ → ℝ) (f : κ → LoadResponse) (c : ι → ℝ)
  (lower upper : ι → EReal) (h_pos : 0 < h) (posDef_M : M.PosDef) (Λ_nonneg : ∀ i j, 0 ≤ Λ i j)
  (ρ_nonneg : ∀ i, 0 ≤ ρ i) (c_nonneg : ∀ j, 0 ≤ c j)
  (within_bounds : ∃ g : ι → ℝ, ∀ j, lower j ≤ g j ∧ g j ≤ upper j)
  (pushes : ∀ i j, Λ i j ≠ 0 → 0 ≤ lower j)

/-- **The contact problem of a resistance** (Yan, Zhang, and Shelley 2019; Weady et al. 2024):
the problem of the engine's documentation. `J` turns multipliers into forces and torques on the
cells, whose motions are indexed by `ν`, and `M`, which is positive definite, is what resists each
motion, so that the separation is `Jᵀ M⁻¹ J`. The cells do not yield. -/
noncomputable def ofResistance : ContactProblem ι κ where
  h := h
  φ := φ
  A := Jᵀ * M⁻¹ * J
  Λ := Λ
  ρ := ρ
  f := f
  elastic _ := 0
  held _ := 0
  c := c
  lower := lower
  upper := upper
  h_pos := h_pos
  posSemidef_A := by
    have semidefinite := (posDef_M.posSemidef.inv).conjTranspose_mul_mul_same J
    rwa [conjTranspose_eq_transpose_of_trivial] at semidefinite
  Λ_nonneg := Λ_nonneg
  ρ_nonneg := ρ_nonneg
  elastic_nonneg _ := le_rfl
  c_nonneg := c_nonneg
  within_bounds := within_bounds
  pushes := pushes

/-- **The gap of the documented problem**,
`gap(g) = φ + h Jᵀ M⁻¹ J g - h Λᵀ (ρ ∘ f(Λ g)) + c ∘ g`. -/
theorem gap_ofResistance :
    (ofResistance h φ J M Λ ρ f c lower upper h_pos posDef_M Λ_nonneg ρ_nonneg c_nonneg
      within_bounds pushes).gap g =
      φ + h • (Jᵀ * M⁻¹ * J) *ᵥ g - h • Λᵀ *ᵥ (fun i => ρ i * f i ((Λ *ᵥ g) i)) + c * g := by
  have unyielding : (ofResistance h φ J M Λ ρ f c lower upper h_pos posDef_M Λ_nonneg ρ_nonneg
      c_nonneg within_bounds pushes).yieldRate g = 0 := by
    funext i
    exact zero_mul _
  rw [gap_eq, unyielding, mulVec_zero, smul_zero, add_zero]
  rfl

/-- **The energy of the documented problem**,
`E(g) = φ · g + (h/2) gᵀ Jᵀ M⁻¹ J g - h Σ_i ρ_i W_i((Λ g)_i) + ½ Σ_j c_j g_j²`. -/
theorem energy_ofResistance :
    (ofResistance h φ J M Λ ρ f c lower upper h_pos posDef_M Λ_nonneg ρ_nonneg c_nonneg
      within_bounds pushes).energy g =
      φ ⬝ᵥ g + h / 2 * (g ⬝ᵥ (Jᵀ * M⁻¹ * J) *ᵥ g) - h * ∑ i, ρ i * (f i).W ((Λ *ᵥ g) i)
        + 1 / 2 * ∑ j, c j * g j ^ 2 := by
  have unyielding : ∑ i : κ, (0 : ℝ) * ((Λ *ᵥ g) i - 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => zero_mul _
  change φ ⬝ᵥ g + h / 2 * (g ⬝ᵥ (Jᵀ * M⁻¹ * J) *ᵥ g) - h * ∑ i, ρ i * (f i).W ((Λ *ᵥ g) i)
    + h / 2 * ∑ i : κ, (0 : ℝ) * ((Λ *ᵥ g) i - 0) ^ 2 + 1 / 2 * ∑ j, c j * g j ^ 2 = _
  rw [unyielding, mul_zero, add_zero]

end Resistance

end ContactProblem

end MicroSimulator
