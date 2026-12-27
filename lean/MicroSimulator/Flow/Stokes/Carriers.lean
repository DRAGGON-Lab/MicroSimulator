module

public import Mathlib.Topology.Algebra.Module.FiniteDimension /- finite dimensions are closed -/
public import MicroSimulator.Flow.Steady.Driven /- entering -/
public import MicroSimulator.Flow.Steady.InFluid /- inFluid -/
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

open MeasureTheory

namespace MicroSimulator.Device

variable {σ : Type*} [DecidableEq σ] {device : Device σ}

variable (device) in
/-- **The velocities of test motions**, without their gradients. -/
noncomputable def testFlows : Submodule ℝ (Lp ℝ³ 2 device.volume) :=
  device.testMotions.map pace.toLinearMap

variable (device) in
/-- **Test velocities come near every flow** through a device, in the mean square over the fluid.
They are nothing near the walls, where a flow may slip. -/
def IsApproached : Prop :=
  ∀ u ∈ device.boundedFlows.topologicalClosure,
    device.inFluid u ∈ device.testFlows.topologicalClosure

/-- **Finitely many test velocities bring in whatever a flow does** that others approach, through
the ports of `S`, with shares that are at most in proportion to what it brings in. -/
theorem exists_shares (S : Finset σ) : ∃ (n : ℕ) (w : Fin n → ℝ³ → ℝ³)
    (tests : ∀ j, device.IsTestVelocity (w j)), ∃ C ≥ 0, ∀ v ∈ device.testFlows.topologicalClosure,
      ∃ a : Fin n → ℝ, (∀ M ≥ 0, (∀ i ∈ S, |device.entering i v| ≤ M) → ‖a‖ ≤ C * M) ∧
        ∀ i ∈ S, device.entering i v = ∑ j, a j * device.entering i (tests j).toMotion.fst := by
  let brought : Lp ℝ³ 2 device.volume →L[ℝ] (S → ℝ) :=
    ContinuousLinearMap.pi fun i => device.entering i.1
  let Y : Submodule ℝ (S → ℝ) := device.testFlows.map brought.toLinearMap
  have mem (v : Lp ℝ³ 2 device.volume) (v_mem : v ∈ device.testFlows.topologicalClosure) :
      brought v ∈ Y :=
    (Y.closed_of_finiteDimensional.preimage brought.continuous).closure_subset_iff.mpr
      (fun v v_mem => ⟨v, v_mem, rfl⟩) v_mem
  let b := Module.finBasis ℝ Y
  have each (j) : ∃ (φ : ℝ³ → ℝ³) (test : device.IsTestVelocity φ),
      brought test.toMotion.fst = (b j).1 := by
    obtain ⟨_, ⟨_, ⟨φ, test, rfl⟩, rfl⟩, same⟩ := (b j).2
    exact ⟨φ, test, same⟩
  choose w tests w_eq using each
  let shares : Y →L[ℝ] (Fin (Module.finrank ℝ Y) → ℝ) :=
    LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  refine ⟨_, w, tests, ‖shares‖, norm_nonneg _, fun v v_mem =>
    ⟨shares ⟨brought v, mem v v_mem⟩, fun M M_nonneg le => ?_, fun i i_mem => ?_⟩⟩
  · refine (shares.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (pi_norm_le_iff_of_nonneg M_nonneg).mpr fun i => le i.1 i.2
  · have whole := congrArg Subtype.val (b.sum_equivFun ⟨brought v, mem v v_mem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← w_eq] at whole
    have here := congrFun whole.symm ⟨i, i_mem⟩
    rw [Finset.sum_apply] at here
    exact here

/-- **So they bring in whatever a motion does** that clings to the walls, with shares in proportion
to the motion. -/
theorem exists_carriers (S : Finset σ) : ∃ (n : ℕ) (w : Fin n → ℝ³ → ℝ³)
    (tests : ∀ j, device.IsTestVelocity (w j)), ∃ C ≥ 0, ∀ V ∈ device.clinging,
      ∃ a : Fin n → ℝ, ‖a‖ ≤ C * ‖V‖ ∧ ∀ i ∈ S,
        device.entering i V.fst = ∑ j, a j * device.entering i (tests j).toMotion.fst := by
  obtain ⟨n, w, tests, C, C_nonneg, shared⟩ := exists_shares (device := device) S
  let B : ℝ := ∑ i ∈ S, ‖device.entering i‖
  refine ⟨n, w, tests, C * B, by positivity, fun V V_mem => ?_⟩
  obtain ⟨a, a_le, same⟩ := shared V.fst (clinging_induction
    (P := fun V => V.fst ∈ device.testFlows.topologicalClosure)
    ((Submodule.isClosed_topologicalClosure _).preimage pace.continuous)
    (fun φ test => Submodule.le_topologicalClosure _ ⟨_, ⟨φ, test, rfl⟩, rfl⟩) V_mem)
  refine ⟨a, (a_le (B * ‖V‖) (by positivity) fun i i_mem => ?_).trans_eq (mul_assoc _ _ _).symm,
    same⟩
  refine ((device.entering i).le_opNorm _).trans (mul_le_mul (Finset.single_le_sum
    (f := fun i => ‖device.entering i‖) (fun i _ => norm_nonneg _) i_mem) (norm_pace_le V)
      (norm_nonneg _) (by positivity))

end MicroSimulator.Device
