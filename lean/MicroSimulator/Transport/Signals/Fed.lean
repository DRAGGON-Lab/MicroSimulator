module

public import MicroSimulator.Transport.Signals.Overflow /- atMouths, renewal -/
public import MicroSimulator.Transport.Signals.Positive /- Weight.field -/

/-!
# What reservoirs are fed

A reservoir may be fed with fresh liquid that holds a solute at a concentration of its own. For each
unit of the volume of the reservoir that brings in the rate of the feed times this concentration.
`Device.fed` is that much at the mouth of each reservoir, as the weights of a field.

A feed no more concentrated than `M` brings no more than `M` times the fresh liquid,
`Device.field_fed_le`. So it never raises a solute above a level that nothing else is above.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace MicroSimulator.Device

variable {σ : Type*} (device : Device σ)

/-- **What the feeds bring of a solute**, which they hold at the concentrations `c`. -/
def fed (c : ℕ → ℝ≥0) : Weight device.volume where
  w := device.atMouths fun j => device.reservoirs.renewal j * c j
  most := ∑ j ∈ device.reservoirs.held, (device.reservoirs.renewal j * c j : ℝ)
  measurable := (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.indicator (measurableSet_singleton _)).const_mul _).aestronglyMeasurable
  nonneg x := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) x)
  le_most x := Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (by positivity) (indicator_le_self' (fun _ _ => zero_le_one) x)

variable {device}

/-- **Feeds no more concentrated than `M`** bring no more than `M` times the fresh liquid. -/
theorem field_fed_le [IsFiniteMeasure device.volume] {c : ℕ → ℝ≥0} {M : ℝ}
    (le : ∀ j ∈ device.reservoirs.held, (c j : ℝ) ≤ M) :
    (device.fed c).field 2 ≤ M • device.renewal := by
  refine (Lp.coeFn_le _ _).mp ?_
  filter_upwards [(device.fed c).coeFn_field (p := 2), Lp.coeFn_smul M device.renewal,
    device.coeFn_sum_spot fun j => device.reservoirs.renewal j] with x same scaled spots
  rw [same, scaled, Pi.smul_apply, renewal, spots, smul_eq_mul, atMouths, Finset.mul_sum]
  refine Finset.sum_le_sum fun j j_mem => ?_
  beta_reduce
  rw [mul_comm (device.reservoirs.renewal j : ℝ) (c j), mul_assoc]
  exact mul_le_mul_of_nonneg_right (le j j_mem)
    (mul_nonneg (NNReal.coe_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) x))

end MicroSimulator.Device
