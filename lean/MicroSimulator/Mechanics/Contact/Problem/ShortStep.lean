module

public import MicroSimulator.Mechanics.Contact.Problem.Rows /- Colony -/

/-!
# The contacts of a short substep are springs

A substep solves for the forces that hold the gaps where they are predicted to be at its end. Those
forces depend on the length `h` of the substep, since the prediction does. The model has no
substeps: a contact there is a spring, and its force is the overlap over the compliance.

This module bounds the difference. *Springs* are multipliers `s` with the condition of
`IsSolution` for the gap `φ + c ∘ s` of the springs alone, as they are where the substep has no
length. Where every row opens at a speed of at most `A` under the springs' own forces, and every
compliance is at least `c₀`, each multiplier of the substep is within

  `n (h A + δ) / c₀`

of its spring, for `n` rows and an error `δ` of the solve (`abs_sub_le`). The proof adds the two
conditions, each tested with the other's multipliers. What the motion adds to the gap is monotone in
the multipliers, so it only brings them together, and what is left is what it adds at the springs.

So the velocity, the turning, and the elongation of every cell approach those of the springs as the
substep and the error of the solve go to zero (`Colony.near_springs`). A row that is stiff beside
`h A + δ` is not resolved: the error of the force is that length over the compliance. A solve that
stops at a fixed overlap `δ` therefore leaves an error that no shorter step takes away.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

namespace ContactProblem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (problem : ContactProblem ι κ) (g s : ι → ℝ)

/-- **A solve that errs** by at most the length `δ` in every row: its multipliers are a solution for
gaps that differ from the predicted ones by that much. -/
structure IsSolutionWithin (δ : ℝ) : Prop where
  /-- the multiplier is allowed -/
  within : g ∈ problem.allowed
  /-- the gap, but for the error, does no negative work toward an allowed multiplier -/
  work : ∃ e : ι → ℝ, (∀ j, |e j| ≤ δ) ∧
    ∀ g' ∈ problem.allowed, 0 ≤ (problem.gap g + e) ⬝ᵥ (g' - g)

/-- **Springs** with the gaps `φ`: allowed multipliers that hold the gaps where they are. -/
structure IsSprings (φ : ι → ℝ) : Prop where
  /-- the multiplier is allowed -/
  within : s ∈ problem.allowed
  /-- the gap of a spring does no negative work toward an allowed multiplier -/
  work : ∀ g' ∈ problem.allowed, 0 ≤ (φ + problem.c * s) ⬝ᵥ (g' - s)

variable {problem g s}

/-- **The multipliers of a substep are near the springs**, for what the motion of the springs adds
to each gap, at most `ρ`. -/
theorem abs_sub_le {φ : ι → ℝ} {δ ρ c₀ : ℝ} (solution : problem.IsSolutionWithin g δ)
    (springs : problem.IsSprings s φ) (c₀_pos : 0 < c₀) (stiff : ∀ j, c₀ ≤ problem.c j)
    (opens : ∀ j, |problem.gap s j - φ j - problem.c j * s j| ≤ ρ) (j : ι) :
    |g j - s j| ≤ Fintype.card ι * (ρ + δ) / c₀ := by
  obtain ⟨e, e_le, work⟩ := solution.work
  have one := work s springs.within
  have two := springs.work g solution.within
  have separation_nonneg (x : ι → ℝ) : 0 ≤ problem.h / 2 * (x ⬝ᵥ problem.A *ᵥ x) :=
    mul_nonneg (half_pos problem.h_pos).le (problem.dotProduct_A_nonneg x)
  have up := energy_tangent_le (problem := problem) (g := g) s
  have down := energy_tangent_le (problem := problem) (g := s) g
  have same : ∑ j, problem.c j * (s j - g j) ^ 2 = ∑ j, problem.c j * (g j - s j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  -- the springs of the difference hold no more than what the motion adds
  have held : ∑ j, problem.c j * (g j - s j) ^ 2 ≤
      ∑ j, (problem.gap s j - φ j - problem.c j * s j + e j) * (s j - g j) := by
    have parts : ∑ j, (problem.gap s j - φ j - problem.c j * s j + e j) * (s j - g j) =
        -(problem.gap s ⬝ᵥ (g - s)) + (φ + problem.c * s) ⬝ᵥ (g - s) +
          (problem.gap g + e) ⬝ᵥ (s - g) - problem.gap g ⬝ᵥ (s - g) := by
      simp only [dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [parts]
    linarith [separation_nonneg (s - g), separation_nonneg (g - s)]
  have most_nonneg : 0 ≤ ρ + δ :=
    add_nonneg ((abs_nonneg _).trans (opens j)) ((abs_nonneg _).trans (e_le j))
  -- the greatest difference
  obtain ⟨m, -, greatest⟩ := Finset.exists_max_image Finset.univ (fun j => |g j - s j|)
    ⟨j, Finset.mem_univ j⟩
  set D := |g m - s m| with D_def
  have D_nonneg : 0 ≤ D := abs_nonneg _
  have above : ∑ j, (problem.gap s j - φ j - problem.c j * s j + e j) * (s j - g j) ≤
      Fintype.card ι * ((ρ + δ) * D) := by
    refine (Finset.sum_le_card_nsmul _ _ ((ρ + δ) * D) fun j _ => ?_).trans_eq (by simp)
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
    rw [abs_sub_comm (s j)]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (opens j) (e_le j)))
      (greatest j (Finset.mem_univ j)) (abs_nonneg _) most_nonneg
  have below : c₀ * D ^ 2 ≤ ∑ j, problem.c j * (g j - s j) ^ 2 := by
    rw [D_def, sq_abs]
    exact (mul_le_mul_of_nonneg_right (stiff m) (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun j => problem.c j * (g j - s j) ^ 2)
        (fun j _ => mul_nonneg (problem.c_nonneg j) (sq_nonneg _)) (Finset.mem_univ m))
  refine (greatest j (Finset.mem_univ j)).trans ((le_div_iff₀ c₀_pos).mpr ?_)
  change D * c₀ ≤ _
  rcases D_nonneg.eq_or_lt with zero | D_pos
  · rw [← zero, zero_mul]
    positivity
  · refine le_of_mul_le_mul_right ?_ D_pos
    linarith

end ContactProblem

namespace Colony

variable {ι l κ : Type*} [Fintype ι] [Fintype l] [Fintype κ] {colony : Colony ι l κ}
  {g s : ι ⊕ l × Fin 3 → ℝ} {A c₀ δ : ℝ}

/-- **How fast a row opens** in the motion that the multipliers `s` give the cells. -/
noncomputable def opening (colony : Colony ι l κ) (s : ι ⊕ l × Fin 3 → ℝ)
    (j : ι ⊕ l × Fin 3) : ℝ :=
  ∑ b, (⟪(colony.row j).force b, colony.velocity s b⟫
    + ⟪(colony.row j).torque b, colony.angularVelocity s b⟫
    - (colony.row j).lever b * colony.lengthRate s b)

/-- **Bounds on a colony** and on its springs `s`: `A` bounds how fast the springs open a row, what
a unit multiplier does to the motion of a cell, and how the elongation answers to a load, and `c₀`
is the least compliance. -/
structure IsBounded (colony : Colony ι l κ) (s : ι ⊕ l × Fin 3 → ℝ) (A c₀ : ℝ) : Prop where
  /-- no row is stiffer -/
  stiff : ∀ j, c₀ ≤ (colony.row j).compliance
  /-- no row opens faster under the springs -/
  opening_le : ∀ j, |colony.opening s j| ≤ A
  /-- the velocity that a row gives a cell -/
  moved_le : ∀ j b, ‖colony.moved b ((colony.row j).force b)‖ ≤ A
  /-- the angular velocity that it gives a cell -/
  turned_le : ∀ j b, ‖colony.turned b ((colony.row j).torque b)‖ ≤ A
  /-- the load that it puts on a cell -/
  lever_le : ∀ j b, |(colony.row j).lever b| ≤ A
  /-- the elongation follows the load -/
  answers : ∀ b F F', 0 ≤ F → 0 ≤ F' →
    |colony.ρ b * colony.f b F - colony.ρ b * colony.f b F'| ≤ A * |F - F'|
  /-- the length yields to the load -/
  elastic_le : ∀ b, colony.elastic b ≤ A

/-- **The multipliers of a short substep are near the springs of its rows.** -/
theorem abs_sub_le (bounded : colony.IsBounded s A c₀) (c₀_pos : 0 < c₀)
    (solution : colony.problem.IsSolutionWithin g δ)
    (springs : colony.problem.IsSprings s fun j => (colony.row j).offset) (j : ι ⊕ l × Fin 3) :
    |g j - s j| ≤ Fintype.card (ι ⊕ l × Fin 3) * (colony.h * A + δ) / c₀ := by
  refine ContactProblem.abs_sub_le solution springs c₀_pos bounded.stiff (fun j => ?_) j
  have added : colony.problem.gap s j - (colony.row j).offset -
      colony.problem.c j * s j = colony.h * colony.opening s j := by
    rw [gap_problem]
    simp only [problem, opening]
    ring
  rw [added, abs_mul, abs_of_pos colony.h_pos]
  exact mul_le_mul_of_nonneg_left (bounded.opening_le j) colony.h_pos.le

omit [Fintype κ] in
/-- The load on a cell follows the multipliers. -/
theorem abs_load_sub_le {D : ℝ} (lever_le : ∀ j b, |(colony.row j).lever b| ≤ A)
    (near : ∀ j, |g j - s j| ≤ D) (b : κ) :
    |colony.load g b - colony.load s b| ≤ Fintype.card (ι ⊕ l × Fin 3) * (A * D) := by
  unfold load
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * D)
    fun j _ => ?_).trans_eq (by simp))
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (lever_le j b) (near j) (abs_nonneg _) ((abs_nonneg _).trans (lever_le j b))

/-- **Near multipliers move the cells alike**, and so cells move nearly as the springs would move
them. Where two sets of multipliers are within `D` of each other, they give a cell velocities and
angular velocities within `n A D`, for `n` rows, and rates of growing and yielding within
`n A² D`. -/
theorem near_springs {g' : ι ⊕ l × Fin 3 → ℝ} {D : ℝ} (bounded : colony.IsBounded s A c₀)
    (near : ∀ j, |g j - g' j| ≤ D) (b : κ) :
    ‖colony.velocity g b - colony.velocity g' b‖ ≤ Fintype.card (ι ⊕ l × Fin 3) * (A * D) ∧
      ‖colony.angularVelocity g b - colony.angularVelocity g' b‖ ≤
        Fintype.card (ι ⊕ l × Fin 3) * (A * D) ∧
      |colony.ρ b * colony.f b (colony.load g b) - colony.ρ b * colony.f b (colony.load g' b)| ≤
        A * (Fintype.card (ι ⊕ l × Fin 3) * (A * D)) ∧
      |colony.elastic b * (colony.load g b - colony.held b) -
        colony.elastic b * (colony.load g' b - colony.held b)| ≤
          A * (Fintype.card (ι ⊕ l × Fin 3) * (A * D)) := by
  have loads := abs_load_sub_le bounded.lever_le near b
  have A_nonneg : 0 ≤ A := (colony.elastic_nonneg b).trans (bounded.elastic_le b)
  have motion (M : ℝ³ →ₗ[ℝ] ℝ³) (part : ι ⊕ l × Fin 3 → ℝ³) (V : ℝ³)
      (part_le : ∀ j, ‖M (part j)‖ ≤ A) :
      ‖M (∑ j, g j • part j) + V - (M (∑ j, g' j • part j) + V)‖ ≤
        Fintype.card (ι ⊕ l × Fin 3) * (A * D) := by
    rw [add_sub_add_right_eq_sub, ← map_sub, ← Finset.sum_sub_distrib, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * D) fun j _ => ?_).trans_eq
      (by simp))
    rw [← sub_smul, map_smul, norm_smul, mul_comm]
    exact mul_le_mul (part_le j) (near j) (norm_nonneg _) A_nonneg
  refine ⟨motion _ (fun j => (colony.row j).force b) _ fun j => bounded.moved_le j b,
    motion _ (fun j => (colony.row j).torque b) _ fun j => bounded.turned_le j b, ?_, ?_⟩
  · exact (bounded.answers b _ _ (le_max_right _ _) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left loads A_nonneg)
  · rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (colony.elastic_nonneg b)]
    exact mul_le_mul (bounded.elastic_le b) loads (abs_nonneg _) A_nonneg

end Colony

end MicroSimulator
