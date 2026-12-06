module

public import MicroSimulator.Model.Contact.Complementarity /- ContactProblem, IsSolution -/
public import Mathlib.Algebra.Order.Star.Real /- the order of ℝ, for PosDef.one -/

/-!
# A rod between two walls

One rod grows along its axis between two walls that face its caps. While there is clearance it
elongates freely. Once both caps touch, the walls press on them, the axial load rises, and under
the linear load response elongation stops at the stall load `F_stall`. This module states the
state the rod comes to rest in, and shows that it is a solution of the contact problem and the
only one.

The problem has two rows, one for each wall, and one cell.

* Each wall presses on a cap along the axis, so each row has the lever `1/2`, and the axial load
  is `F = (g₀ + g₁) / 2`.
* The two walls push the rod in opposite directions, so `J = (1, -1)`: the rod moves at
  `g₀ - g₁` over its drag, which is taken as one.
* Each row is a spring of stiffness `k`, with compliance `1/k`.
* The response is linear with no free load, `f(F) = max(0, 1 - F / F_stall)`.

At rest each cap overlaps its wall by what the stall load presses into the spring, so the gaps
begin at `φ = -F_stall / k`. Then

  `g₀ = g₁ = F_stall`

solves the problem: the forces balance, so the rod does not move; the load is `F_stall`, so the
rod does not elongate; and each spring carries exactly its overlap, so every gap is zero. The
state repeats from one substep to the next. Because both rows are springs, no other multiplier
solves the problem.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **A rod at rest between two walls.** The contact problem of a rod of nominal elongation rate
`ρ` whose caps overlap two walls of stiffness `k` by `F_stall / k` each, over a substep `h`. -/
noncomputable def twoWalls (h ρ k stall : ℝ) (h_pos : 0 < h) (ρ_nonneg : 0 ≤ ρ) (k_pos : 0 < k)
    (stall_pos : 0 < stall) : ContactProblem (Fin 2) (Fin 1) Unit where
  h := h
  φ _ := -stall / k
  J := !![1, -1]
  M := 1
  Λ _ _ := 1 / 2
  ρ _ := ρ
  f _ := LoadResponse.linear 0 stall stall_pos
  c _ := 1 / k
  lower _ := 0
  upper _ := ⊤
  h_pos := h_pos
  posDef_M := PosDef.one
  Λ_nonneg _ _ := by norm_num
  ρ_nonneg _ := ρ_nonneg
  c_nonneg _ := by positivity
  within_bounds := ⟨fun _ => 0, fun _ => ⟨le_rfl, le_top⟩⟩
  pushes _ _ _ := le_rfl

variable {h ρ k stall : ℝ} {h_pos : 0 < h} {ρ_nonneg : 0 ≤ ρ} {k_pos : 0 < k}
  {stall_pos : 0 < stall}

/-- **The load at rest is the stall load.** -/
theorem twoWalls_load :
    (twoWalls h ρ k stall h_pos ρ_nonneg k_pos stall_pos).load (fun _ => stall) () = stall := by
  simp only [ContactProblem.load, twoWalls, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **The rod at rest does not elongate.** -/
theorem twoWalls_elongation :
    (twoWalls h ρ k stall h_pos ρ_nonneg k_pos stall_pos).elongation (fun _ => stall) = 0 := by
  funext i
  have stalled : LoadResponse.linear 0 stall stall_pos stall = 0 :=
    (LoadResponse.linear_eq_zero_iff stall_pos).mpr le_rfl
  have load := twoWalls_load (h_pos := h_pos) (ρ_nonneg := ρ_nonneg) (k_pos := k_pos)
    (stall_pos := stall_pos)
  change ρ * LoadResponse.linear 0 stall stall_pos
    ((twoWalls h ρ k stall h_pos ρ_nonneg k_pos stall_pos).load (fun _ => stall) ()) = 0
  rw [load, stalled, mul_zero]

/-- **The rod at rest does not move.** Equal forces on the two caps produce no separation. -/
theorem twoWalls_separation :
    (twoWalls h ρ k stall h_pos ρ_nonneg k_pos stall_pos).A *ᵥ (fun _ => stall) = 0 := by
  have balanced : (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ (fun _ => stall) = 0 := by
    funext i
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  change ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * !![1, -1]) *ᵥ
    (fun _ => stall) = 0
  rw [← mulVec_mulVec, balanced, mulVec_zero]

/-- **Every gap at rest is zero.** Each spring carries exactly its overlap. -/
theorem twoWalls_gap (j : Fin 2) :
    (twoWalls h ρ k stall h_pos ρ_nonneg k_pos stall_pos).gap (fun _ => stall) j = 0 := by
  have separation := twoWalls_separation (h_pos := h_pos) (ρ_nonneg := ρ_nonneg)
    (k_pos := k_pos) (stall_pos := stall_pos)
  have elongation := twoWalls_elongation (h_pos := h_pos) (ρ_nonneg := ρ_nonneg)
    (k_pos := k_pos) (stall_pos := stall_pos)
  unfold ContactProblem.gap
  rw [separation, elongation, mulVec_zero]
  change -stall / k + h * 0 - h * 0 + 1 / k * stall = 0
  field_simp
  ring

/-- **The stall load solves the problem.** -/
theorem twoWalls_isSolution :
    (twoWalls h ρ k stall h_pos ρ_nonneg k_pos stall_pos).IsSolution (fun _ => stall) := by
  rw [ContactProblem.isSolution_iff_classical fun _ => ⟨rfl, rfl⟩]
  refine ⟨fun _ => stall_pos.le, fun j => (twoWalls_gap j).ge, fun j => ?_⟩
  rw [twoWalls_gap, mul_zero]

/-- **The stall load is the only solution.** -/
theorem twoWalls_unique {g : Fin 2 → ℝ}
    (solution : (twoWalls h ρ k stall h_pos ρ_nonneg k_pos stall_pos).IsSolution g) :
    g = fun _ => stall :=
  ContactProblem.IsSolution.eq_of_springs (fun _ => by change 0 < 1 / k; positivity) solution
    twoWalls_isSolution

end MicroSimulator
