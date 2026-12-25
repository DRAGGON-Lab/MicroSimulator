module

public import MicroSimulator.Flow.Shallow.Driven /- intake, inner_slope_eq_sum -/
public import MicroSimulator.Transport.Signals.Overflow /- Supplies, drawnFrom -/

/-!
# What ports draw from reservoirs

What a flow draws from a reservoir is what it brings into the device through the ports that open
onto it, `Device.drawnFrom_eq_sum`. So a reservoir never runs dry if its ports bring in no more than
its feed replaces, `Device.supplies_of_sum_intake_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} [DecidableEq σ] {device : Device σ} {F : Finset σ}
  (closed : ∀ i ∉ F, device.port i = ∅)
  (stands : ∀ level, (device.untied.solutes level).Nonempty) (apart : device.reservoirs.AreApart)
include closed stands apart

/-- **What a flow draws from a reservoir** is what it brings in through its ports, for each unit of
its volume. -/
theorem drawnFrom_eq_sum (w : device.Flow) {j : ℕ} (j_mem : j ∈ device.reservoirs.held) :
    drawnFrom w.1 j = (device.reservoirs.size j : ℝ)⁻¹ *
      ∑ i ∈ F with device.reservoirs.behind i = some j, device.intake i w := by
  obtain ⟨χ, test, plug_eq, near⟩ := exists_plug apart j_mem
  have alone : device.untied.IsTestSolute
      (fun i => if device.reservoirs.behind i = some j then 1 else 0) χ :=
    ⟨test.smooth, test.compact, 0, near⟩
  have work := inner_slope_eq_sum closed stands alone.pair_mem w
  have same : device.plug j = alone.pair := plug_eq
  rw [drawnFrom, same, work, mul_neg, neg_neg]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_filter]

/-- **No reservoir runs dry** whose ports bring in no more than its feed replaces. -/
theorem supplies_of_sum_intake_le {w : device.Flow} (le : ∀ j ∈ device.reservoirs.held,
    ∑ i ∈ F with device.reservoirs.behind i = some j, device.intake i w ≤
      device.reservoirs.size j * device.reservoirs.renewal j) : device.Supplies w.1 := by
  refine ⟨apart, ?_⟩
  rw [overflow, renewal, draw_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j j_mem => ?_
  rw [← sub_smul]
  have size_pos : (0 : ℝ) < device.reservoirs.size j :=
    NNReal.coe_pos.mpr (device.reservoirs.size_pos j j_mem)
  have rest : 0 ≤ (device.reservoirs.renewal j : ℝ) - drawnFrom w.1 j := by
    rw [drawnFrom_eq_sum closed stands apart w j_mem, sub_nonneg, inv_mul_le_iff₀ size_pos]
    exact le j j_mem
  refine (Lp.coeFn_nonneg _).mp ?_
  filter_upwards [Lp.coeFn_smul ((device.reservoirs.renewal j : ℝ) - drawnFrom w.1 j)
    (device.spot j), device.coeFn_spot j] with x scaled spot
  rw [scaled, Pi.smul_apply, spot]
  exact smul_nonneg rest (indicator_nonneg (fun _ _ => zero_le_one) x)

end MicroSimulator.Device
