module

public import MicroSimulator.Cells.TentBound /- Kernel.exists_tent_sub_le -/

/-!
# The weights of a tent up to the walls

The kernel of a cell is zero outside the fluid, so its weights jump at the walls. A grid has faces
on the walls, and what a cell does there is near what it does beside them. So a comparison with a
grid needs the weights of the fluid carried on to the walls, `tentUpTo`. They have the same bounds
there, since the walls are limits of places in the fluid, and they change little from one place to
another (`exists_tentUpTo_le`).
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {σ : Type*} (device : Device σ)

/-- **The weight of a tent at a place**, in the fluid or not: that of a tent of radius `R` beside
the seat `y` by `shift`. -/
noncomputable def tentUpTo (R : ℝ) (y shift x : ℝ³) : ℝ :=
  exposure device R y * (tent R (y + shift) x / tentMass device R (y + shift))

/-- It has no jump from place to place. -/
theorem continuous_tentUpTo (R : ℝ) (y shift : ℝ³) : Continuous (tentUpTo device R y shift) :=
  ((continuous_tent _ _).div_const _).const_mul _

/-- The weight of a tent is not negative. -/
theorem tentUpTo_nonneg (R : ℝ) (y shift x : ℝ³) :
    0 ≤ tentUpTo device R y shift x :=
  mul_nonneg (exposure_nonneg device R y) (div_nonneg (tent_nonneg _ _ _)
    (setIntegral_nonneg device.open_Ω.measurableSet fun _ _ => tent_nonneg _ _ _))

/-- **A tent changes little from place to place.** -/
theorem abs_tent_sub_tent_le {R : ℝ} (R_pos : 0 < R) (y x x' : ℝ³) :
    |tent R y x - tent R y x'| ≤ 3 / R * dist x x' := by
  have turned (x : ℝ³) : tent R y x = tent R x y := by
    unfold tent
    exact Finset.prod_congr rfl fun i _ => by rw [abs_sub_comm]
  have near := abs_tent_sub_le R_pos le_rfl le_rfl (y := x) (y' := x') (x := y) le_rfl
  rw [sub_self, abs_zero, mul_zero, add_zero] at near
  rw [turned, turned]
  exact near.trans_eq (by ring)

/-- **The weights up to the walls are those of the kernel**, bounded, and they change little from
place to place and from cell to cell, for radii between `least` and `greatest`. -/
theorem exists_tentUpTo_le (bounded : Bornology.IsBounded device.Ω) (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ W ≥ 0, ∀ rod, least ≤ R rod → R rod ≤ greatest →
      (∀ x ∈ device.Ω, (Kernel.tent device seat seat_mem R R_pos shift small).w rod x =
        tentUpTo device (R rod) (seat rod.x) (shift rod) x) ∧
      (∀ x ∈ closure device.Ω, |tentUpTo device (R rod) (seat rod.x) (shift rod) x| ≤ W) ∧
      (∀ x x', |tentUpTo device (R rod) (seat rod.x) (shift rod) x -
        tentUpTo device (R rod) (seat rod.x) (shift rod) x'| ≤ W * dist x x') ∧
      ∀ rod', least ≤ R rod' → R rod' ≤ greatest → ∀ x ∈ closure device.Ω,
        |tentUpTo device (R rod) (seat rod.x) (shift rod) x -
          tentUpTo device (R rod') (seat rod'.x) (shift rod') x| ≤
            W * (dist (seat rod.x) (seat rod'.x) + dist (shift rod) (shift rod') +
              |R rod - R rod'|) := by
  set kernel := Kernel.tent device seat seat_mem R R_pos shift small
  obtain ⟨A, A_nonneg, w_le⟩ := Kernel.exists_tent_le device bounded seat seat_mem R R_pos shift
    small (greatest := greatest) least_pos
  obtain ⟨K, K_nonneg, near⟩ := Kernel.exists_tent_sub_le device bounded seat seat_mem R R_pos shift
    small (greatest := greatest) least_pos
  obtain ⟨M, M_nonneg, mass_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  have same (rod : Rod) : ∀ x ∈ device.Ω,
      kernel.w rod x = tentUpTo device (R rod) (seat rod.x) (shift rod) x :=
    fun x x_mem => by
      simp only [kernel, Kernel.tent, indicator_of_mem x_mem, tentUpTo]
  refine ⟨A + K + M * (3 / least), by positivity, fun rod low high =>
    ⟨same rod, fun x x_mem => ?_, fun x x' => ?_, fun rod' low' high' x x_mem => ?_⟩⟩
  · have closed : IsClosed {x | |tentUpTo device (R rod) (seat rod.x) (shift rod) x| ≤ A} :=
      isClosed_le (continuous_tentUpTo device _ _ _).abs continuous_const
    have within := closure_minimal (fun x x_mem => ?_) closed x_mem
    · exact within.trans (by
        have : 0 ≤ M * (3 / least) := by positivity
        linarith)
    · change |_| ≤ A
      rw [← same rod x x_mem, abs_of_nonneg (kernel.nonneg _ _)]
      exact w_le rod low high x
  · have radius := R_pos rod
    have most := mul_le_mul_of_nonneg_right (by
      have : 0 ≤ A + K := by positivity
      linarith : M * (3 / least) ≤ A + K + M * (3 / least)) (dist_nonneg (x := x) (y := x'))
    refine le_trans ?_ most
    unfold tentUpTo
    by_cases touches : exposure device (R rod) (seat rod.x) = 0
    · rw [touches, zero_mul, zero_mul, sub_self, abs_zero]
      positivity
    have mass := mass_le (R rod) (seat rod.x + shift rod) low high
      ((infDist_add_le device _ (shift rod)).trans
        (by linarith [infDist_lt_of_exposure device radius touches, small rod]))
    set m := tentMass device (R rod) (seat rod.x + shift rod)
    have m_nonneg : 0 ≤ m⁻¹ := inv_nonneg.mpr (integral_nonneg (tent_nonneg _ _))
    have moved := abs_tent_sub_tent_le radius (seat rod.x + shift rod) x x'
    have e_nonneg := exposure_nonneg device (R rod) (seat rod.x)
    have e_le := exposure_le_one device radius (seat rod.x)
    have split : ∀ e a b : ℝ, e * (a / m) - e * (b / m) = e * (m⁻¹ * (a - b)) := fun e a b => by
      ring
    rw [split, abs_mul, abs_mul, abs_of_nonneg e_nonneg, abs_of_nonneg m_nonneg]
    calc _ ≤ 1 * (M * (3 / R rod * dist x x')) := by gcongr
      _ ≤ 1 * (M * (3 / least * dist x x')) := by gcongr
      _ = _ := by ring
  · have closed : IsClosed {x | |tentUpTo device (R rod) (seat rod.x) (shift rod) x -
        tentUpTo device (R rod') (seat rod'.x) (shift rod') x| ≤
          K * (dist (seat rod.x) (seat rod'.x) + dist (shift rod) (shift rod') +
            |R rod - R rod'|)} :=
      isClosed_le ((continuous_tentUpTo device _ _ _).sub
        (continuous_tentUpTo device _ _ _)).abs continuous_const
    have within := closure_minimal (fun x x_mem => ?_) closed x_mem
    · refine within.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : 0 ≤ M * (3 / least) := by positivity
      linarith
    · change |_| ≤ _
      rw [← same rod x x_mem, ← same rod' x x_mem]
      exact near rod rod' low high low' high' x

end MicroSimulator
