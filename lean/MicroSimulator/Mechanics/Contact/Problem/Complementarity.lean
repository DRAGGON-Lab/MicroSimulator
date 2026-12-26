module

public import MicroSimulator.Growth.LoadResponse /- LoadResponse, potential -/
public import Mathlib.Analysis.Convex.Function /- ConvexOn -/
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse /- M⁻¹ -/
public import Mathlib.LinearAlgebra.Matrix.PosDef /- Matrix.PosSemidef, Matrix.PosDef -/
public import Mathlib.Order.Filter.Extr /- IsMinOn -/

/-!
# Contact with growth

Growing rods in contact must stay apart, and a space that is full must be able to stop the growth
that fills it. Both are met by solving growth and contact as one problem over a substep of length
`h`, following the complementarity formulation of Yan, Zhang, and Shelley (2019) with growth that
responds to load as in Weady and colleagues (2024).

## The problem

Each condition on the cells is a *row* `j` with a *multiplier* `g_j`, the magnitude of its force
along its direction. The data are

* `φ`, the signed gaps as the substep begins;
* `A`, the *separation*: under the multipliers `g` the rows open at the rate `A g`. It is
  symmetric and positive semidefinite, which says that forces never bring the cells closer
  together;
* `Λ`, the *levers*: row `j` adds `Λ_ij g_j` to the force along the axis of cell `i`. A contact on
  a cap has a lever of one half, a contact on the side has none, and a link that holds a pole has
  a lever of either sign;
* `ρ`, the nominal elongation rate of each cell, and `f`, its load response;
* `e`, the rate at which the length of each cell *yields* per unit of its axial load, and the
  load `held` that its compression carries as the substep begins;
* `c`, the compliance of each row, the inverse of its stiffness;
* the *allowed* multipliers, a closed convex set.

The forces along a cell may press on it or pull at it. The *axial load* is what is left of their
sum where it presses, `F = max(Λ g, 0)`: a pull relieves a compression that other forces cause, and
a net pull leaves no load. The length of a cell changes at the rate `ρ f(F) - e (F - held)`, and
the gap predicted at the end of the substep is

  `gap(g) = φ + h A g - h Λᵀ (ρ ∘ f(F)) + h Λᵀ (e ∘ (F - held)) + c ∘ g`.

The second term is the separation the forces produce, the third is the gap that growth closes,
the fourth is the gap that the yield of the cells opens, and the fifth is the overlap a spring of
stiffness `1/c` allows under force `g`.

## The separation

The separation can be written as `Jᵀ M⁻¹ J`, for `J`, which turns multipliers
into forces and torques on the cells, and `M`, what resists each motion, so that the cells move
at `M⁻¹ J g`. The problem is stated over `A` because the theorems use only that it is symmetric
and positive semidefinite, and because a cell that is fixed has no mobility, which is the
inverse of no resistance. `Rows` builds `A` from the contacts and links of a colony.
`ContactProblem.ofResistance` is the problem with `A = Jᵀ M⁻¹ J` for a
positive definite `M` and cells that do not yield, so every theorem of the module holds for it.

## The conditions

A contact pushes and never pulls, so its multiplier is not negative. A group of links holds a
point with a force in any direction, up to the most its links carry, so its three multipliers lie
in a ball. Both sets are closed and convex. A multiplier `g` *solves* the problem when it is
allowed and its gap does no negative work toward any other that is:

  `0 ≤ gap(g) · (g' - g)`   for every allowed `g'`.

Where every row is a contact these are the three classical conditions

  `g_j ≥ 0`,   `gap_j ≥ 0`,   `g_j gap_j = 0`:

a force acts only where a gap is closed, and forces only push. `Limits` gives the conditions for
contacts and links together.

## The energy

Because a load response never increases, its potential `P` is concave, and the conditions are
those for a minimum, over the allowed multipliers, of the convex *energy*

  `E(g) = φ · g + (h/2) gᵀ A g - h Σ_i ρ_i P_i((Λ g)_i) + h Σ_i e_i S_i((Λ g)_i) + ½ Σ_j c_j g_j²`,

whose gradient is `gap(g)`. The yield of a cell is a spring in series with its contacts, and `S`
is what that spring stores, with the derivative `F - held`. The module proves this in four steps.

1. *The energy lies above its tangents*: `E(g) + gap(g) · (g' - g) ≤ E(g')`, with what the
   separation and the springs add on the left. This uses that a potential lies below its own
   tangents and that what the yield stores lies above them.
2. *The energy is convex*, because a function above each of its tangents is convex.
3. *Solutions are the minimizers.* A solution's gap does no negative work toward any allowed
   multiplier, so by step 1 a solution is a minimizer. Conversely, moving a minimizer a little way
   toward another allowed multiplier cannot lower the energy, which by step 1 fixes the sign of
   the gap's work along the way, and the gap is continuous where the responses are.
4. *Compliance gives exactly one solution.* Where every row is a spring, the energy grows at
   least as a quadratic in every row, so the multipliers of low energy form a compact set and
   the energy has a minimizer on it. Two solutions each lie below the other by what the springs
   store in their difference, so that difference is zero.

So the problem has a solution however full the space is, and every method of solving it is
after the same one. The convexity rests on facts the structure records: the separation is positive
semidefinite, the elongation rates and the rates of yield are not negative, and the allowed
multipliers form a convex set. It does not need the levers to have a sign, because growth and yield
answer to the sum of the forces along a cell, and both are monotone in it.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-! ## What the yield of a cell stores -/

/-- **What the yield of a cell stores** under the axial force `F`, from the load `held` its
compression carries: `½ (F - held)²` where the force presses, and its continuation along the
tangent at no load where it pulls. Its derivative is `max(F, 0) - held`. -/
noncomputable def yieldStored (held F : ℝ) : ℝ :=
  1 / 2 * (max F 0 - held) ^ 2 - held * min F 0

/-- **What the yield stores lies above its tangents**, by at least half the square of the change
in load. -/
theorem tangent_le_yieldStored (held F F' : ℝ) :
    yieldStored held F + (max F 0 - held) * (F' - F) + 1 / 2 * (max F' 0 - max F 0) ^ 2 ≤
      yieldStored held F' := by
  have pulled : max F 0 * (min F' 0 - min F 0) ≤ 0 := by
    rcases le_total 0 F with F_nonneg | F_nonpos
    · rw [min_eq_right F_nonneg, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right F 0) (min_le_right F' 0)
    · rw [max_eq_right F_nonpos, zero_mul]
  have split : F' - F = (max F' 0 - max F 0) + (min F' 0 - min F 0) := by
    linarith [max_add_min F 0, max_add_min F' 0]
  unfold yieldStored
  rw [split]
  nlinarith

/-- What the yield stores is continuous in the axial force. -/
theorem continuous_yieldStored (held : ℝ) : Continuous (yieldStored held) := by
  unfold yieldStored
  fun_prop

/-! ## The problem -/

/-- **The contact problem of one substep** (Yan, Zhang, and Shelley 2019; Weady et al. 2024).
Rows are indexed by `ι` and the cells by `κ`. -/
structure ContactProblem (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- `h`, the length of the substep -/
  h : ℝ
  /-- `φ`, the signed gap of each row as the substep begins -/
  φ : ι → ℝ
  /-- `A`, the separation: the rate at which the rows open per unit multiplier -/
  A : Matrix ι ι ℝ
  /-- `Λ`, the levers: row `j` adds `Λ i j * g j` to the force along the axis of cell `i` -/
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
  /-- the multipliers the rows may have -/
  allowed : Set (ι → ℝ)
  /-- the substep has a length -/
  h_pos : 0 < h
  /-- the separation is symmetric, and forces never bring the cells closer together -/
  posSemidef_A : A.PosSemidef
  /-- cells elongate; a cell that shrinks is not a row of this problem -/
  ρ_nonneg : ∀ i, 0 ≤ ρ i
  /-- a load never lengthens a cell: the yield is that of a spring -/
  elastic_nonneg : ∀ i, 0 ≤ elastic i
  /-- a row is a spring or a rigid constraint -/
  c_nonneg : ∀ j, 0 ≤ c j
  /-- between two allowed multipliers every other is allowed -/
  convex_allowed : Convex ℝ allowed
  /-- a limit of allowed multipliers is allowed -/
  isClosed_allowed : IsClosed allowed
  /-- some multiplier is allowed -/
  nonempty_allowed : allowed.Nonempty

namespace ContactProblem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (problem : ContactProblem ι κ) (g : ι → ℝ)

/-- **The force along the axis** of each cell, `Λ g`: positive where it presses. -/
def axialForce : κ → ℝ :=
  problem.Λ *ᵥ g

/-- **The axial load** on each cell, `max(Λ g, 0)`: the force along it where that presses. -/
noncomputable def load : κ → ℝ :=
  fun i => max (problem.axialForce g i) 0

/-- **The elongation rate under load** of each cell, `ρ ∘ f(F)`. -/
noncomputable def elongation : κ → ℝ :=
  fun i => problem.ρ i * problem.f i (problem.load g i)

/-- **The rate of yield** of each cell, `e ∘ (F - held)`: how fast its length gives way to the
load it carries beyond the load its compression holds. -/
noncomputable def yieldRate : κ → ℝ :=
  fun i => problem.elastic i * (problem.load g i - problem.held i)

/-- **The predicted gap**,
`gap(g) = φ + h A g - h Λᵀ (ρ ∘ f(F)) + h Λᵀ (e ∘ (F - held)) + c ∘ g`. -/
noncomputable def gap : ι → ℝ :=
  fun j => problem.φ j + problem.h * (problem.A *ᵥ g) j
    - problem.h * (problem.Λᵀ *ᵥ problem.elongation g) j
    + problem.h * (problem.Λᵀ *ᵥ problem.yieldRate g) j + problem.c j * g j

/-- **Solutions.** An allowed multiplier whose gap does no negative work toward any other. -/
structure IsSolution : Prop where
  /-- the multiplier is allowed -/
  within : g ∈ problem.allowed
  /-- the gap does no negative work toward an allowed multiplier -/
  gap_work_nonneg : ∀ g' ∈ problem.allowed, 0 ≤ problem.gap g ⬝ᵥ (g' - g)

/-- **The energy**, `E(g) = φ · g + (h/2) gᵀ A g - h Σ_i ρ_i P_i((Λ g)_i)`
`+ h Σ_i e_i S_i((Λ g)_i) + ½ Σ_j c_j g_j²`. -/
noncomputable def energy : ℝ :=
  problem.φ ⬝ᵥ g + problem.h / 2 * (g ⬝ᵥ problem.A *ᵥ g)
    - problem.h * ∑ i, problem.ρ i * (problem.f i).potential (problem.axialForce g i)
    + problem.h * ∑ i, problem.elastic i * yieldStored (problem.held i) (problem.axialForce g i)
    + 1 / 2 * ∑ j, problem.c j * g j ^ 2

variable {problem g}

/-- **The classical conditions.** Where every row is a contact, which pushes and never pulls, a
solution is a multiplier with `g ≥ 0`, `gap ≥ 0`, and `g_j gap_j = 0` on every row. -/
theorem isSolution_iff_classical (contacts : problem.allowed = {g | ∀ j, 0 ≤ g j}) :
    problem.IsSolution g ↔
      (∀ j, 0 ≤ g j) ∧ (∀ j, 0 ≤ problem.gap g j) ∧ ∀ j, g j * problem.gap g j = 0 := by
  classical
  constructor
  · rintro ⟨within, work⟩
    rw [contacts] at within work
    have g_nonneg : ∀ j, 0 ≤ g j := within
    have moved : ∀ j x, 0 ≤ g j + x → 0 ≤ problem.gap g j * x := by
      intro j x allowed
      have along := work (g + Pi.single j x) fun k => by
        by_cases same : k = j
        · subst same
          simpa using allowed
        · simpa [same] using g_nonneg k
      rwa [add_sub_cancel_left, dotProduct_single] at along
    refine ⟨g_nonneg, fun j => ?_, fun j => ?_⟩
    · simpa using moved j 1 (by linarith [g_nonneg j])
    · have up := moved j (g j) (by linarith [g_nonneg j])
      have down := moved j (-g j) (by linarith)
      linarith
  · rintro ⟨g_nonneg, gap_nonneg, complementary⟩
    refine ⟨contacts ▸ g_nonneg, fun g' within' => ?_⟩
    rw [contacts] at within'
    refine Finset.sum_nonneg fun j _ => ?_
    have product := mul_nonneg (gap_nonneg j) (within' j)
    simp only [Pi.sub_apply, mul_sub]
    linarith [complementary j]

/-- **No axial load is negative.** -/
theorem load_nonneg (i : κ) : 0 ≤ problem.load g i :=
  le_max_right _ _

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

/-- The work of a rate of change of length over a change of multipliers is the rate times the
change of the force along each cell. -/
theorem length_work (rate : κ → ℝ) (g' : ι → ℝ) :
    (problem.Λᵀ *ᵥ rate) ⬝ᵥ (g' - g) =
      ∑ i, rate i * (problem.axialForce g' i - problem.axialForce g i) := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_sub]
  rfl

/-- **The energy lies above its tangents.** Between two multipliers the energy
rises by at least the gap times the change, plus what the separation and the springs add:
`E(g) + gap(g) · d + (h/2) d · A d + ½ Σ c d² ≤ E(g')` for `d = g' - g`. -/
theorem energy_tangent_le (g' : ι → ℝ) :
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
  have potentials : ∑ i, problem.ρ i * (problem.f i).potential (problem.axialForce g' i) ≤
      ∑ i, problem.ρ i * (problem.f i).potential (problem.axialForce g i)
        + (problem.Λᵀ *ᵥ problem.elongation g) ⬝ᵥ (g' - g) := by
    rw [length_work, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have tangent := (problem.f i).potential_le_tangent (problem.axialForce g i)
      (problem.axialForce g' i)
    have scaled := mul_le_mul_of_nonneg_left tangent (problem.ρ_nonneg i)
    unfold elongation load
    linarith
  -- what the yield of each cell stores lies above its tangent
  have yielding : ∑ i, problem.elastic i * yieldStored (problem.held i) (problem.axialForce g i)
        + (problem.Λᵀ *ᵥ problem.yieldRate g) ⬝ᵥ (g' - g) ≤
      ∑ i, problem.elastic i * yieldStored (problem.held i) (problem.axialForce g' i) := by
    rw [length_work, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have tangent := tangent_le_yieldStored (problem.held i) (problem.axialForce g i)
      (problem.axialForce g' i)
    have above := le_of_add_le_of_nonneg_left tangent
      (by positivity : 0 ≤ 1 / 2 * (max (problem.axialForce g' i) 0
        - max (problem.axialForce g i) 0) ^ 2)
    have scaled := mul_le_mul_of_nonneg_left above (problem.elastic_nonneg i)
    unfold yieldRate load
    linarith
  have scaled_potentials := mul_le_mul_of_nonneg_left potentials h_pos.le
  have scaled_yielding := mul_le_mul_of_nonneg_left yielding h_pos.le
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
  rw [work, separation, springs, linear]
  linarith

/-- **A solution minimizes the energy**, and by at least what the springs store in the
difference: `E(g) + ½ Σ c (g' - g)² ≤ E(g')` for every allowed `g'`. -/
theorem IsSolution.energy_le (solution : problem.IsSolution g) {g' : ι → ℝ}
    (within' : g' ∈ problem.allowed) :
    problem.energy g + 1 / 2 * ∑ j, problem.c j * (g' j - g j) ^ 2 ≤ problem.energy g' := by
  have tangent := energy_tangent_le (problem := problem) (g := g) g'
  have work_nonneg := solution.gap_work_nonneg g' within'
  have separation_nonneg := problem.dotProduct_A_nonneg (g' - g)
  have scaled_nonneg : 0 ≤ problem.h / 2 * ((g' - g) ⬝ᵥ problem.A *ᵥ (g' - g)) :=
    mul_nonneg (by linarith [problem.h_pos]) separation_nonneg
  linarith

/-- **The energy is convex** over the allowed multipliers. A function that lies above each of its
tangents is convex. -/
theorem convexOn_energy : ConvexOn ℝ problem.allowed problem.energy := by
  refine ⟨problem.convex_allowed, ?_⟩
  intro g _ g' _ a b a_nonneg b_nonneg sum_one
  set z := a • g + b • g' with z_def
  have tangent := energy_tangent_le (problem := problem) (g := z) g
  have tangent' := energy_tangent_le (problem := problem) (g := z) g'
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

/-- The force along each cell is a continuous function of the multipliers. -/
theorem continuous_axialForce (i : κ) : Continuous fun g : ι → ℝ => problem.axialForce g i := by
  unfold axialForce mulVec dotProduct
  fun_prop

/-- Where the load responses are continuous, each gap is a continuous function of the
multipliers. -/
theorem continuous_gap (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0)) (j : ι) :
    Continuous fun g => problem.gap g j := by
  have load : ∀ i, Continuous fun g : ι → ℝ => problem.load g i :=
    fun i => (continuous_axialForce i).max continuous_const
  have response : ∀ i, Continuous fun g => problem.f i (problem.load g i) :=
    fun i => (continuous i).comp_continuous (load i) fun _ => load_nonneg i
  have separation : Continuous fun g : ι → ℝ => (problem.A *ᵥ g) j := by
    unfold mulVec dotProduct
    fun_prop
  have growth : Continuous fun g => (problem.Λᵀ *ᵥ problem.elongation g) j := by
    unfold mulVec dotProduct elongation
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.mul (response i))
  have yielding : Continuous fun g : ι → ℝ => (problem.Λᵀ *ᵥ problem.yieldRate g) j := by
    unfold mulVec dotProduct yieldRate
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.mul ((load i).sub continuous_const))
  unfold gap
  exact (((continuous_const.add (continuous_const.mul separation)).sub
    (continuous_const.mul growth)).add (continuous_const.mul yielding)).add
    (continuous_const.mul (continuous_apply j))

/-- At a minimizer the gap does no negative work toward any allowed multiplier. -/
private theorem gap_work_nonneg_of_isMinOn
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0))
    (within : g ∈ problem.allowed) (minimal : IsMinOn problem.energy problem.allowed g)
    {g' : ι → ℝ} (within' : g' ∈ problem.allowed) : 0 ≤ problem.gap g ⬝ᵥ (g' - g) := by
  set path : ℝ → ι → ℝ := fun t => g + t • (g' - g) with path_def
  have path_zero : path 0 = g := by simp [path_def]
  have continuous_work : Continuous fun t => problem.gap (path t) ⬝ᵥ (g' - g) := by
    have continuous_path : Continuous path := by fun_prop
    unfold dotProduct
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_gap continuous j).comp continuous_path).mul continuous_const
  have along : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ problem.gap (path t) ⬝ᵥ (g' - g) := by
    rintro t ⟨t_pos, t_le⟩
    have within_t : path t ∈ problem.allowed :=
      problem.convex_allowed.add_smul_sub_mem within within' ⟨t_pos.le, t_le⟩
    have tangent := energy_tangent_le (problem := problem) (g := path t) g
    have minimal_t := isMinOn_iff.mp minimal (path t) within_t
    have back : g - path t = (-t) • (g' - g) := by
      rw [path_def]
      module
    have separation_nonneg := problem.dotProduct_A_nonneg (g - path t)
    have springs_nonneg : 0 ≤ ∑ k, problem.c k * (g k - path t k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (problem.c_nonneg k) (sq_nonneg _)
    have scaled_nonneg : 0 ≤ problem.h / 2 * ((g - path t) ⬝ᵥ problem.A *ᵥ (g - path t)) :=
      mul_nonneg (by linarith [problem.h_pos]) separation_nonneg
    have work : problem.gap (path t) ⬝ᵥ (g - path t) =
        -t * (problem.gap (path t) ⬝ᵥ (g' - g)) := by
      rw [back, dotProduct_smul, smul_eq_mul]
    have product_nonneg : 0 ≤ t * (problem.gap (path t) ⬝ᵥ (g' - g)) := by
      rw [work] at tangent
      linarith
    exact (mul_nonneg_iff_of_pos_left t_pos).mp product_nonneg
  have zero_in_closure : (0 : ℝ) ∈ closure (Set.Ioc 0 1) := by
    rw [closure_Ioc zero_ne_one]
    exact Set.left_mem_Icc.mpr zero_le_one
  have limit := ContinuousWithinAt.closure_le zero_in_closure continuousWithinAt_const
    continuous_work.continuousWithinAt along
  simpa only [path_zero] using limit

/-- **Solutions are the minimizers of the energy.** Where the load responses are continuous, a
multiplier solves the problem exactly when it minimizes the energy over those allowed. -/
theorem isSolution_iff_isMinOn
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0)) :
    problem.IsSolution g ↔ g ∈ problem.allowed ∧ IsMinOn problem.energy problem.allowed g := by
  constructor
  · intro solution
    refine ⟨solution.within, isMinOn_iff.mpr fun g' within' => ?_⟩
    have below := solution.energy_le within'
    have springs_nonneg : 0 ≤ ∑ j, problem.c j * (g' j - g j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (problem.c_nonneg j) (sq_nonneg _)
    linarith
  · rintro ⟨within, minimal⟩
    exact ⟨within, fun _ within' => gap_work_nonneg_of_isMinOn continuous within minimal within'⟩

/-- The energy is a continuous function of the multipliers. -/
theorem continuous_energy : Continuous problem.energy := by
  have potentials : Continuous
      fun g => ∑ i, problem.ρ i * (problem.f i).potential (problem.axialForce g i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((problem.f i).continuous_potential.comp (continuous_axialForce i))
  have yielding : Continuous fun g =>
      ∑ i, problem.elastic i * yieldStored (problem.held i) (problem.axialForce g i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_yieldStored _).comp (continuous_axialForce i))
  have linear : Continuous fun g : ι → ℝ => problem.φ ⬝ᵥ g := by
    unfold dotProduct
    fun_prop
  have separation : Continuous fun g : ι → ℝ => g ⬝ᵥ problem.A *ᵥ g := by
    unfold mulVec dotProduct
    fun_prop
  have springs : Continuous fun g : ι → ℝ => ∑ j, problem.c j * g j ^ 2 := by
    fun_prop
  unfold energy
  exact (((linear.add (continuous_const.mul separation)).sub
    (continuous_const.mul potentials)).add (continuous_const.mul yielding)).add
    (continuous_const.mul springs)

/-- **The energy grows with the multipliers.** It is at least a quadratic in each row,
`Σ_j (b_j g_j + ½ c_j g_j²)`, where `b` is the gap that no force leaves. -/
theorem quadratic_le_energy :
    ∑ j, (problem.gap 0 j * g j + 1 / 2 * (problem.c j * g j ^ 2)) ≤
      problem.energy g - problem.energy 0 := by
  have tangent := energy_tangent_le (problem := problem) (g := 0) g
  have separation_nonneg := problem.dotProduct_A_nonneg (g - 0)
  have scaled_nonneg : 0 ≤ problem.h / 2 * ((g - 0) ⬝ᵥ problem.A *ᵥ (g - 0)) :=
    mul_nonneg (by linarith [problem.h_pos]) separation_nonneg
  have regrouped : ∑ j, (problem.gap 0 j * g j + 1 / 2 * (problem.c j * g j ^ 2)) =
      problem.gap 0 ⬝ᵥ (g - 0) + 1 / 2 * ∑ j, problem.c j * (g j - (0 : ι → ℝ) j) ^ 2 := by
    simp only [dotProduct, sub_zero, Pi.zero_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [regrouped]
  linarith

/-- **A solution exists.** Where every row is a spring and the load responses are continuous, the
energy has a minimizer over the allowed multipliers, and the minimizer solves the problem. -/
theorem exists_isSolution
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0))
    (springs : ∀ j, 0 < problem.c j) :
    ∃ g, problem.IsSolution g := by
  obtain ⟨g₀, within₀⟩ := problem.nonempty_allowed
  set b : ι → ℝ := problem.gap 0 with b_def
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
  set T : ℝ := problem.energy g₀ - problem.energy 0 + ∑ j, b j ^ 2 / problem.c j with T_def
  -- the multipliers of low energy lie in a box
  set low : Set (ι → ℝ) := problem.allowed ∩ problem.energy ⁻¹' Set.Iic (problem.energy g₀)
    with low_def
  have low_bounded : low ⊆
      Set.Icc (fun j => -(4 * T / problem.c j + 1)) (fun j => 4 * T / problem.c j + 1) := by
    rintro g ⟨-, energy_le⟩
    have energy_le : problem.energy g ≤ problem.energy g₀ := energy_le
    have quadratic := quadratic_le_energy (problem := problem) (g := g)
    have summed : ∑ j, (1 / 4 * (problem.c j * g j ^ 2) - b j ^ 2 / problem.c j) ≤
        problem.energy g - problem.energy 0 :=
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
    problem.isClosed_allowed.inter (isClosed_Iic.preimage (continuous_energy (problem := problem)))
  have low_compact : IsCompact low := isCompact_Icc.of_isClosed_subset low_closed low_bounded
  have low_nonempty : low.Nonempty := ⟨g₀, within₀, le_rfl⟩
  obtain ⟨g, ⟨within, energy_le⟩, minimal_low⟩ :=
    low_compact.exists_isMinOn low_nonempty
      (continuous_energy (problem := problem)).continuousOn
  have energy_le : problem.energy g ≤ problem.energy g₀ := energy_le
  have minimal : IsMinOn problem.energy problem.allowed g := by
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
  (allowed : Set (ι → ℝ)) (h_pos : 0 < h) (posDef_M : M.PosDef) (ρ_nonneg : ∀ i, 0 ≤ ρ i)
  (c_nonneg : ∀ j, 0 ≤ c j) (convex_allowed : Convex ℝ allowed)
  (isClosed_allowed : IsClosed allowed) (nonempty_allowed : allowed.Nonempty)

/-- **The contact problem of a resistance** (Yan, Zhang, and Shelley 2019; Weady et al. 2024):
the problem in terms of what resists the cells. `J` turns multipliers into forces and torques on the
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
  allowed := allowed
  h_pos := h_pos
  posSemidef_A := by
    have semidefinite := (posDef_M.posSemidef.inv).conjTranspose_mul_mul_same J
    rwa [conjTranspose_eq_transpose_of_trivial] at semidefinite
  ρ_nonneg := ρ_nonneg
  elastic_nonneg _ := le_rfl
  c_nonneg := c_nonneg
  convex_allowed := convex_allowed
  isClosed_allowed := isClosed_allowed
  nonempty_allowed := nonempty_allowed

/-- **The gap of the documented problem**,
`gap(g) = φ + h Jᵀ M⁻¹ J g - h Λᵀ (ρ ∘ f(max(Λ g, 0))) + c ∘ g`. -/
theorem gap_ofResistance :
    (ofResistance h φ J M Λ ρ f c allowed h_pos posDef_M ρ_nonneg c_nonneg convex_allowed
      isClosed_allowed nonempty_allowed).gap g =
      φ + h • (Jᵀ * M⁻¹ * J) *ᵥ g - h • Λᵀ *ᵥ (fun i => ρ i * f i (max ((Λ *ᵥ g) i) 0))
        + c * g := by
  have unyielding : (ofResistance h φ J M Λ ρ f c allowed h_pos posDef_M ρ_nonneg c_nonneg
      convex_allowed isClosed_allowed nonempty_allowed).yieldRate g = 0 := by
    funext i
    exact zero_mul _
  rw [gap_eq, unyielding, mulVec_zero, smul_zero, add_zero]
  rfl

/-- **The energy of the documented problem**,
`E(g) = φ · g + (h/2) gᵀ Jᵀ M⁻¹ J g - h Σ_i ρ_i P_i((Λ g)_i) + ½ Σ_j c_j g_j²`. -/
theorem energy_ofResistance :
    (ofResistance h φ J M Λ ρ f c allowed h_pos posDef_M ρ_nonneg c_nonneg convex_allowed
      isClosed_allowed nonempty_allowed).energy g =
      φ ⬝ᵥ g + h / 2 * (g ⬝ᵥ (Jᵀ * M⁻¹ * J) *ᵥ g) - h * ∑ i, ρ i * (f i).potential ((Λ *ᵥ g) i)
        + 1 / 2 * ∑ j, c j * g j ^ 2 := by
  have unyielding : ∑ i : κ, (0 : ℝ) * yieldStored 0 ((Λ *ᵥ g) i) = 0 :=
    Finset.sum_eq_zero fun i _ => zero_mul _
  change φ ⬝ᵥ g + h / 2 * (g ⬝ᵥ (Jᵀ * M⁻¹ * J) *ᵥ g)
    - h * ∑ i, ρ i * (f i).potential ((Λ *ᵥ g) i)
    + h * ∑ i : κ, (0 : ℝ) * yieldStored 0 ((Λ *ᵥ g) i) + 1 / 2 * ∑ j, c j * g j ^ 2 = _
  rw [unyielding, mul_zero, add_zero]

end Resistance

end ContactProblem

end MicroSimulator
