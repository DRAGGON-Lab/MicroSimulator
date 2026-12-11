module

public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.exp -/

/-!
# Reservoirs

A port of a device can open onto a *reservoir*: a well-mixed volume `V` of liquid outside the
device, such as a chemostat that a feed dilutes or a loop that returns what leaves the device.
Its concentration `c` is the boundary value of its ports, whichever way they flow.

After each step of length `Δt` a reservoir takes what the step's transport reported. With `Φ` the
amount of a solute its ports carried into the device, `Q_f` and `c_f` the flow and concentration
of its feed, and `Q_o` the flow of its overflow, its concentration becomes

  `c' = (c + (Δt Q_f c_f - Φ) / V) · e^{-Q_o Δt / V}`.

The first factor adds what the feed brought and removes what the ports took. The second is the
*overflow*, which carries off, at the reservoir's own composition, whatever the feed and the
ports bring in beyond its volume, so the volume holds. The overflow is `Q_o = Q_f - Q_p`, where
`Q_p` is the volume the ports draw per unit time. The engine takes the overflow as zero where
that surplus is within one part in ten thousand of the flows it is the difference of, and
refuses a step whose surplus is more negative than that.

Three things follow. A reservoir whose ports take no more than it holds and is fed keeps a
concentration that is not negative. An overflow only lowers a concentration. And a reservoir
with no overflow keeps an exact balance,

  `V c' = V c + Δt Q_f c_f - Φ`,

so a device and a reservoir it recirculates through, with no feed, keep their total of every
solute: the reservoir gains exactly what the grid lost through its ports.

The engine computes the update in `advance_reservoirs`, in `cpp/core/model.cpp`.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **The reservoir update**, `c' = (c + (Δt Q_f c_f - Φ) / V) · e^{-Q_o Δt / V}`, for a
reservoir of volume `V` and concentration `c`, with feed flow `Q_f` at concentration `c_f`,
overflow `Q_o`, and ports that carried the amount `Φ` into the device over a step `Δt`. -/
noncomputable def reservoirUpdate (V c Δt Q_f c_f Φ Q_o : ℝ) : ℝ :=
  (c + (Δt * Q_f * c_f - Φ) / V) * exp (-Q_o * Δt / V)

variable {V c Δt Q_f c_f Φ Q_o : ℝ}

/-- **A reservoir that is not overdrawn stays non-negative.** If the ports took no more than the
reservoir held and was fed, its concentration is not negative. -/
theorem reservoirUpdate_nonneg (V_pos : 0 < V) (affordable : Φ ≤ V * c + Δt * Q_f * c_f) :
    0 ≤ reservoirUpdate V c Δt Q_f c_f Φ Q_o := by
  have held : 0 ≤ c + (Δt * Q_f * c_f - Φ) / V := by
    have same : c + (Δt * Q_f * c_f - Φ) / V = (V * c + Δt * Q_f * c_f - Φ) / V := by
      field_simp
      ring
    rw [same]
    exact div_nonneg (by linarith) V_pos.le
  exact mul_nonneg held (exp_pos _).le

/-- **Without overflow the balance is exact**, `V c' = V c + Δt Q_f c_f - Φ`. -/
theorem reservoirUpdate_of_no_overflow (V_pos : 0 < V) :
    V * reservoirUpdate V c Δt Q_f c_f Φ 0 = V * c + Δt * Q_f * c_f - Φ := by
  unfold reservoirUpdate
  rw [neg_zero, zero_mul, zero_div, exp_zero, mul_one]
  field_simp
  ring

/-- **A loop keeps its total.** A reservoir with no feed and no overflow gains exactly what the
grid lost through its ports. -/
theorem reservoirUpdate_recirculating (V_pos : 0 < V) :
    V * reservoirUpdate V c Δt 0 c_f Φ 0 = V * c - Φ := by
  rw [reservoirUpdate_of_no_overflow V_pos]
  ring

/-- **An overflow only lowers a concentration.** -/
theorem reservoirUpdate_le (V_pos : 0 < V) (Δt_nonneg : 0 ≤ Δt) (overflowing : 0 ≤ Q_o)
    (affordable : Φ ≤ V * c + Δt * Q_f * c_f) :
    reservoirUpdate V c Δt Q_f c_f Φ Q_o ≤ reservoirUpdate V c Δt Q_f c_f Φ 0 := by
  have held : 0 ≤ c + (Δt * Q_f * c_f - Φ) / V := by
    have same : c + (Δt * Q_f * c_f - Φ) / V = (V * c + Δt * Q_f * c_f - Φ) / V := by
      field_simp
      ring
    rw [same]
    exact div_nonneg (by linarith) V_pos.le
  have kept_le_one : exp (-Q_o * Δt / V) ≤ 1 := by
    apply exp_le_one_iff.mpr
    have carried : 0 ≤ Q_o * Δt / V := div_nonneg (mul_nonneg overflowing Δt_nonneg) V_pos.le
    have same : -Q_o * Δt / V = -(Q_o * Δt / V) := by ring
    rw [same]
    linarith
  unfold reservoirUpdate
  rw [neg_zero, zero_mul, zero_div, exp_zero, mul_one]
  exact mul_le_of_le_one_right held kept_le_one

end MicroSimulator
