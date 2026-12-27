module

public import Mathlib.Topology.Algebra.Module.FiniteDimension /- finite dimensions are closed -/
public import MicroSimulator.Flow.Steady.Driven /- entering -/
public import MicroSimulator.Flow.Stokes.Viscous /- clinging, testMotions -/

/-!
# Test velocities that carry what ports state

A port that states a speed says what enters there. The motions that cling to the walls are limits of
test velocities, but a test velocity near a motion need not bring in the same through each port. It
does with small shares of finitely many others, `exists_carriers`. What motions bring in through
finitely many ports are the elements of a space of finite dimension, and there every element that is
a limit of what test velocities bring in is itself brought in by one.
-/

@[expose] public section

namespace MicroSimulator.Device

variable {σ : Type*} [DecidableEq σ] {device : Device σ}

/-- **Finitely many test velocities bring in whatever a motion does** through the ports of `S`, with
shares that are at most in proportion to the motion. -/
theorem exists_carriers (S : Finset σ) : ∃ (n : ℕ) (w : Fin n → ℝ³ → ℝ³)
    (tests : ∀ j, device.IsTestVelocity (w j)), ∃ C ≥ 0, ∀ V ∈ device.clinging,
      ∃ a : Fin n → ℝ, ‖a‖ ≤ C * ‖V‖ ∧ ∀ i ∈ S,
        device.entering i V.fst = ∑ j, a j * device.entering i (tests j).toMotion.fst := by
  let brought : device.VelocityField →L[ℝ] (S → ℝ) :=
    ContinuousLinearMap.pi fun i => (device.entering i.1).comp pace
  let Y : Submodule ℝ (S → ℝ) := device.testMotions.map brought.toLinearMap
  have mem (V : device.VelocityField) (V_mem : V ∈ device.clinging) : brought V ∈ Y :=
    clinging_induction (P := fun V => brought V ∈ Y)
      (Y.closed_of_finiteDimensional.preimage brought.continuous)
      (fun φ test => ⟨_, ⟨φ, test, rfl⟩, rfl⟩) V_mem
  let b := Module.finBasis ℝ Y
  have each (j) : ∃ (φ : ℝ³ → ℝ³) (test : device.IsTestVelocity φ),
      brought test.toMotion = (b j).1 := by
    obtain ⟨_, ⟨φ, test, rfl⟩, same⟩ := (b j).2
    exact ⟨φ, test, same⟩
  choose w tests w_eq using each
  let shares : Y →L[ℝ] (Fin (Module.finrank ℝ Y) → ℝ) :=
    LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  refine ⟨_, w, tests, ‖shares‖ * ‖brought‖, by positivity, fun V V_mem =>
    ⟨shares ⟨brought V, mem V V_mem⟩, ?_, fun i i_mem => ?_⟩⟩
  · refine (shares.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (brought.le_opNorm V) (norm_nonneg _)
  · have whole := congrArg Subtype.val (b.sum_equivFun ⟨brought V, mem V V_mem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← w_eq] at whole
    have here := congrFun whole.symm ⟨i, i_mem⟩
    rw [Finset.sum_apply] at here
    exact here

end MicroSimulator.Device
