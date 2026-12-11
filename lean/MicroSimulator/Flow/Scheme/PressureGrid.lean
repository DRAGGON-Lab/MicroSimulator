module

public import Mathlib.Algebra.BigOperators.Ring.Finset /- Finset.sum_mul -/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset /- Finset.sum_nonneg -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/
public import Mathlib.Logic.Relation /- Relation.ReflTransGen -/

/-!
# The pressure system of the shallow solver

The shallow flow solver holds one pressure for each column of fluid, and fluid moves between two
columns through the face they share, in proportion to the difference of their pressures.

## The conductance of a face

Each column has a conductance of its own. Half of each of two neighboring columns lies between
their centers, and two conductors in series conduct as the *harmonic mean* of the two,

  `2 a b / (a + b)`.

A column of no conductance, which is how a wall enters, closes the face, and a shallow column
beside a deep one limits the flux between them: the mean is at most twice the smaller.

## The system

A *pressure grid* holds the conductance `w_ij = w_ji ≥ 0` of each face. The *outflow* of a column
is what its faces carry out of it,

  `(L p)_i = Σ_j w_ij (p_i - p_j)`.

The operator `L` is the one conjugate gradients is applied to, and three facts make that sound.

* The outflows of a grid sum to zero: volume is conserved.
* `L` is symmetric, and `Σ_i p_i (L p)_i = ½ Σ_i Σ_j w_ij (p_i - p_j)² ≥ 0`.
* On a connected grid only a uniform pressure has no outflow anywhere, so holding one pressure
  fixes the solution.

A pressure whose outflow vanishes at every column outside the ports has its greatest and its
least value at a port: nothing inside a device is at a higher or a lower pressure than the ports
that drive it.

## From column fluxes to a field

Transport needs a velocity on every face of the lattice, and the solver gives one flux per face
between columns. It spreads each flux over the depth, and rebuilds the vertical flux through each
layer of a column upward from the closed floor, so that every layer balances. The vertical flux
through the roof is then what the layers of the column gave out in total, and the roof is closed
exactly when the column's horizontal fluxes balance.

The engine assembles and solves the system in `cpp/core/flow_depth_system.hpp`, with
`harmonic_mean` in `cpp/core/flow_grid.hpp`.
-/

@[expose] public section

namespace MicroSimulator

/-- **The harmonic mean**, `2 a b / (a + b)`, and zero where both are zero. The engine computes
it as `harmonic_mean`, in `cpp/core/flow_grid.hpp`. -/
noncomputable def harmonicMean (a b : ℝ) : ℝ :=
  if 0 < a + b then 2 * a * b / (a + b) else 0

variable {a b : ℝ}

/-- The harmonic mean does not depend on the order of its arguments. -/
theorem harmonicMean_comm : harmonicMean a b = harmonicMean b a := by
  unfold harmonicMean
  rw [add_comm b a]
  split_ifs
  · ring
  · rfl

/-- **A closed column closes the face.** -/
theorem harmonicMean_zero_left : harmonicMean 0 b = 0 := by
  unfold harmonicMean
  split_ifs <;> simp

/-- **Two conductors in series.** Half of each column lies between two centers, with conductances
`2a` and `2b`, and in series they conduct as the harmonic mean:
`1 / (1/(2a) + 1/(2b)) = 2ab / (a + b)`. -/
theorem harmonicMean_series (a_pos : 0 < a) (b_pos : 0 < b) :
    harmonicMean a b = 1 / (1 / (2 * a) + 1 / (2 * b)) := by
  have sum_pos : 0 < a + b := by linarith
  unfold harmonicMean
  simp only [sum_pos, ↓reduceIte]
  field_simp
  ring

/-- **The shallower column limits the flux.** The mean is at most twice the smaller of the two. -/
theorem harmonicMean_le_two_mul (a_nonneg : 0 ≤ a) :
    harmonicMean a b ≤ 2 * a := by
  unfold harmonicMean
  split_ifs with sum_pos
  · rw [div_le_iff₀ sum_pos]
    nlinarith
  · linarith

/-- The harmonic mean of conductances is not negative. -/
theorem harmonicMean_nonneg (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) : 0 ≤ harmonicMean a b := by
  unfold harmonicMean
  split_ifs
  · positivity
  · exact le_rfl

/-- **A pressure grid.** Columns indexed by `ι`, with the conductance of the face between each
two. -/
structure PressureGrid (ι : Type*) [Fintype ι] where
  /-- `w`, the conductance of the face between two columns -/
  w : ι → ι → ℝ
  /-- a face conducts the same in both directions -/
  w_symm : ∀ i j, w i j = w j i
  /-- fluid flows from high pressure to low -/
  w_nonneg : ∀ i j, 0 ≤ w i j

namespace PressureGrid

variable {ι : Type*} [Fintype ι] (grid : PressureGrid ι) (p q : ι → ℝ)

/-- **The outflow** of column `i`, `(L p)_i = Σ_j w_ij (p_i - p_j)`. -/
def outflow (i : ι) : ℝ :=
  ∑ j, grid.w i j * (p i - p j)

/-- **Connected grids.** Any two columns are joined by a chain of faces that conduct. -/
def IsConnected : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < grid.w a b) i j

variable {p q}

/-- **Volume is conserved.** The outflows of a grid sum to zero. -/
theorem sum_outflow : ∑ i, grid.outflow p i = 0 := by
  have swapped : ∑ i, ∑ j, grid.w i j * (p i - p j) = -∑ i, ∑ j, grid.w i j * (p i - p j) := by
    nth_rewrite 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [grid.w_symm j i]; ring
  unfold outflow
  linarith

/-- The work of one pressure against the outflow of another, as a sum over faces:
`Σ_i q_i (L p)_i = ½ Σ_i Σ_j w_ij (q_i - q_j) (p_i - p_j)`. -/
theorem sum_mul_outflow' :
    ∑ i, q i * grid.outflow p i = 1 / 2 * ∑ i, ∑ j, grid.w i j * (q i - q j) * (p i - p j) := by
  have expanded : ∑ i, q i * grid.outflow p i = ∑ i, ∑ j, q i * (grid.w i j * (p i - p j)) := by
    unfold outflow
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have swapped : ∑ i, ∑ j, q i * (grid.w i j * (p i - p j)) =
      ∑ i, ∑ j, -(q j * (grid.w i j * (p i - p j))) := by
    nth_rewrite 1 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [grid.w_symm j i]
    ring
  have doubled : 2 * ∑ i, ∑ j, q i * (grid.w i j * (p i - p j)) =
      ∑ i, ∑ j, grid.w i j * (q i - q j) * (p i - p j) := by
    nth_rewrite 1 [two_mul, swapped]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [expanded]
  linarith

/-- **The operator is symmetric**, `Σ_i q_i (L p)_i = Σ_i p_i (L q)_i`. -/
theorem sum_mul_outflow_comm : ∑ i, q i * grid.outflow p i = ∑ i, p i * grid.outflow q i := by
  rw [sum_mul_outflow', sum_mul_outflow']
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The energy of a pressure**, `Σ_i p_i (L p)_i = ½ Σ_i Σ_j w_ij (p_i - p_j)²`. -/
theorem sum_mul_outflow :
    ∑ i, p i * grid.outflow p i = 1 / 2 * ∑ i, ∑ j, grid.w i j * (p i - p j) ^ 2 := by
  rw [sum_mul_outflow']
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The operator is positive**, `0 ≤ Σ_i p_i (L p)_i`. -/
theorem sum_mul_outflow_nonneg : 0 ≤ ∑ i, p i * grid.outflow p i := by
  rw [sum_mul_outflow]
  have faces : 0 ≤ ∑ i, ∑ j, grid.w i j * (p i - p j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (grid.w_nonneg i j) (sq_nonneg _)
  linarith

/-- **A pressure of no energy is the same across every face that conducts.** -/
theorem eq_across_of_energy_eq_zero (no_energy : ∑ i, p i * grid.outflow p i = 0) (a b : ι)
    (conducts : 0 < grid.w a b) : p a = p b := by
  have energy : ∑ i, ∑ j, grid.w i j * (p i - p j) ^ 2 = 0 := by
    have total := grid.sum_mul_outflow (p := p)
    linarith
  have face_nonneg : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, 0 ≤ grid.w i j * (p i - p j) ^ 2 :=
    fun i _ j _ => mul_nonneg (grid.w_nonneg i j) (sq_nonneg _)
  have row_nonneg : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, grid.w i j * (p i - p j) ^ 2 :=
    fun i hi => Finset.sum_nonneg (face_nonneg i hi)
  have row := (Finset.sum_eq_zero_iff_of_nonneg row_nonneg).mp energy a (Finset.mem_univ a)
  have face := (Finset.sum_eq_zero_iff_of_nonneg (face_nonneg a (Finset.mem_univ a))).mp row b
    (Finset.mem_univ b)
  have square_zero : (p a - p b) ^ 2 = 0 := (mul_eq_zero.mp face).resolve_left conducts.ne'
  have difference_zero : p a - p b = 0 := pow_eq_zero_iff two_ne_zero |>.mp square_zero
  linarith

/-- **On a connected grid a pressure of no energy is uniform.** -/
theorem eq_of_energy_eq_zero (connected : grid.IsConnected)
    (no_energy : ∑ i, p i * grid.outflow p i = 0) (i j : ι) : p i = p j := by
  induction connected i j with
  | refl => rfl
  | tail _ step same => rw [same, grid.eq_across_of_energy_eq_zero no_energy _ _ step]

/-- **On a connected grid only a uniform pressure has no outflow.** -/
theorem eq_of_outflow_eq_zero (connected : grid.IsConnected)
    (no_outflow : ∀ i, grid.outflow p i = 0) (i j : ι) : p i = p j := by
  apply grid.eq_of_energy_eq_zero connected
  simp only [no_outflow, mul_zero, Finset.sum_const_zero]

/-- The outflow of the negative of a pressure is the negative of its outflow. -/
theorem outflow_neg (i : ι) : grid.outflow (fun j => -p j) i = -grid.outflow p i := by
  unfold outflow
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The greatest pressure is at a port.** If the outflow vanishes at every column outside a set
of ports, on a connected grid, then some port is at the greatest pressure of the grid. -/
theorem exists_port_max (connected : grid.IsConnected) {ports : Set ι} (port : ports.Nonempty)
    (no_outflow : ∀ i ∉ ports, grid.outflow p i = 0) : ∃ s ∈ ports, ∀ i, p i ≤ p s := by
  obtain ⟨s₀, s₀_port⟩ := port
  have : Nonempty ι := ⟨s₀⟩
  obtain ⟨top, greatest⟩ := Finite.exists_max p
  -- a column outside the ports at the greatest pressure shares it with its neighbors
  have spreads : ∀ a b, a ∉ ports → p a = p top → 0 < grid.w a b → p b = p top := by
    intro a b a_inside a_top conducts
    have balance := no_outflow a a_inside
    have terms_nonneg : ∀ j ∈ Finset.univ, 0 ≤ grid.w a j * (p a - p j) := by
      intro j _
      have below := greatest j
      exact mul_nonneg (grid.w_nonneg a j) (by linarith)
    have term := (Finset.sum_eq_zero_iff_of_nonneg terms_nonneg).mp balance b (Finset.mem_univ b)
    have difference_zero : p a - p b = 0 := (mul_eq_zero.mp term).resolve_left conducts.ne'
    linarith
  -- along a chain from the greatest column, the greatest pressure reaches a port
  have reaches : ∀ k, Relation.ReflTransGen (fun a b => 0 < grid.w a b) top k →
      p k = p top ∨ ∃ s ∈ ports, p s = p top := by
    intro k chain
    induction chain with
    | refl => exact Or.inl rfl
    | @tail a b _ step previous =>
      rcases previous with at_top | found
      · by_cases a_port : a ∈ ports
        · exact Or.inr ⟨a, a_port, at_top⟩
        · exact Or.inl (spreads a b a_port at_top step)
      · exact Or.inr found
  rcases reaches s₀ (connected top s₀) with at_top | ⟨s, s_port, s_top⟩
  · exact ⟨s₀, s₀_port, fun i => at_top ▸ greatest i⟩
  · exact ⟨s, s_port, fun i => s_top ▸ greatest i⟩

/-- **The least pressure is at a port.** If the outflow vanishes at every column outside a set of
ports, on a connected grid, then some port is at the least pressure of the grid. -/
theorem exists_port_min (connected : grid.IsConnected) {ports : Set ι} (port : ports.Nonempty)
    (no_outflow : ∀ i ∉ ports, grid.outflow p i = 0) : ∃ s ∈ ports, ∀ i, p s ≤ p i := by
  have negated : ∀ i ∉ ports, grid.outflow (fun j => -p j) i = 0 := by
    intro i i_inside
    rw [grid.outflow_neg, no_outflow i i_inside, neg_zero]
  obtain ⟨s, s_port, greatest⟩ := grid.exists_port_max connected port negated
  exact ⟨s, s_port, fun i => neg_le_neg_iff.mp (greatest i)⟩

end PressureGrid

/-- **The vertical flux** through the top of the first `k` layers of a column, rebuilt upward
from a closed floor: the negative of what those layers give out horizontally, `-Σ_{m<k} d_m`. -/
def verticalFlux (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  -∑ m ∈ Finset.range k, d m

variable {d : ℕ → ℝ} {N : ℕ}

/-- The floor is closed. -/
theorem verticalFlux_zero : verticalFlux d 0 = 0 := by
  simp [verticalFlux]

/-- **Every layer balances.** What layer `k` gives out horizontally and through its top, less
what enters through its bottom, is zero. -/
theorem layer_balance (k : ℕ) : d k + verticalFlux d (k + 1) - verticalFlux d k = 0 := by
  unfold verticalFlux
  rw [Finset.sum_range_succ]
  ring

/-- **The roof is closed exactly when the column balances.** -/
theorem verticalFlux_eq_zero_iff : verticalFlux d N = 0 ↔ ∑ m ∈ Finset.range N, d m = 0 := by
  unfold verticalFlux
  exact neg_eq_zero

/-- **Spreading the residual closes the roof.** Taking from each of `N` layers its share of what
the column gives out in total leaves a column that balances. -/
theorem verticalFlux_spread (N_pos : 0 < N) :
    verticalFlux (fun m => d m - (∑ n ∈ Finset.range N, d n) / N) N = 0 := by
  have N_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N_pos.ne'
  rw [verticalFlux_eq_zero_iff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp
  ring

end MicroSimulator
