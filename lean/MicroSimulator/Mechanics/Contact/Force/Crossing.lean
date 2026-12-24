module

public import MicroSimulator.Foundations.Integrates /- Integrates -/
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv /- derivative of exp -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- exp is integrable -/

/-!
# A normal that is chosen where centerlines meet

A contact pushes two cells apart along the unit vector from the closest point of one centerline to
that of the other. Where the centerlines meet there is no such vector, and a law has to choose one,
`chosenNormal`. No choice gives the cells one motion.

Take two rods that cross at right angles through one center, or two spheres at one place. The vector
`v` between the closest points then moves at the rate `c (2r - ‖v‖)` along the normal, where `2r` is
the sum of the radii and `c` the stiffness times what the force moves the cells apart by. From `v =
0` the cells part along the normal `u` that is chosen, by `v = 2r (1 - exp (-c t)) u`. They part
along `-u` as well, since the choice counts for a single instant, and on either side the normal
points away from the other cell. `exists_two_partings` states both motions.

A document can put two founders at one place, so a law of contact whose normal has unit length
everywhere does not give every document one history. The force has to vanish where the centerlines
meet.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- **The normal of a contact** between points that the vector `v` joins, and the vector `u` where
the points are one. -/
noncomputable def chosenNormal (u v : E) : E :=
  if v = 0 then u else ‖v‖⁻¹ • v

/-- **How fast two cells part** that a spring pushes along the normal, for the sum `d` of their
radii. -/
noncomputable def partingRate (c d : ℝ) (u v : E) : E :=
  (c * (d - ‖v‖)) • chosenNormal u v

/-- The cells part along either side `s = 1` or `s = -1` of the normal that is chosen. -/
theorem integrates_parting [CompleteSpace E] {c d s : ℝ} (c_pos : 0 < c) (d_pos : 0 < d)
    (side : |s| = 1) {u : E} (unit_u : ‖u‖ = 1) {T : ℝ} (T_nonneg : 0 ≤ T) :
    Integrates T (fun t => (s * (d * (1 - Real.exp (-c * t)))) • u) fun t =>
      partingRate c d u ((s * (d * (1 - Real.exp (-c * t)))) • u) := by
  have rate {t : ℝ} (t_pos : 0 < t) :
      partingRate c d u ((s * (d * (1 - Real.exp (-c * t)))) • u) =
        (s * (d * (c * Real.exp (-c * t)))) • u := by
    have less : Real.exp (-c * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have far : 0 < d * (1 - Real.exp (-c * t)) := mul_pos d_pos (by linarith)
    have length : ‖(s * (d * (1 - Real.exp (-c * t)))) • u‖ = d * (1 - Real.exp (-c * t)) := by
      rw [norm_smul, unit_u, mul_one, Real.norm_eq_abs, abs_mul, side, one_mul, abs_of_pos far]
    have apart : (s * (d * (1 - Real.exp (-c * t)))) • u ≠ 0 :=
      norm_pos_iff.mp (far.trans_eq length.symm)
    unfold partingRate chosenNormal
    rw [ite_eq_right apart, length, smul_smul, smul_smul]
    congr 1
    rw [mul_comm s, ← mul_assoc, mul_assoc _ _ (d * _), inv_mul_cancel₀ far.ne']
    ring
  have smooth : Continuous fun t : ℝ => (s * (d * (c * Real.exp (-c * t)))) • u := by fun_prop
  have changes (t : ℝ) : HasDerivAt (fun t => (s * (d * (1 - Real.exp (-c * t)))) • u)
      ((s * (d * (c * Real.exp (-c * t)))) • u) t := by
    have inner : HasDerivAt (fun t : ℝ => -c * t) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    refine (((inner.exp.const_sub 1).const_mul d).const_mul s).smul_const u |>.congr_deriv ?_
    congr 1
    ring
  have same {t : ℝ} (t_nonneg : 0 ≤ t) : EqOn
      (fun t => (s * (d * (c * Real.exp (-c * t)))) • u)
      (fun t => partingRate c d u ((s * (d * (1 - Real.exp (-c * t)))) • u)) (uIoc 0 t) := by
    intro r r_mem
    rw [uIoc_of_le t_nonneg] at r_mem
    exact (rate r_mem.1).symm
  refine ⟨(smooth.intervalIntegrable 0 T).congr (same T_nonneg), fun t t_mem => ?_⟩
  have primitive := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => changes r)
    (smooth.intervalIntegrable (μ := volume) 0 t)
  have integral := (intervalIntegral.integral_congr_ae (μ := volume)
    (.of_forall fun _ r_mem => same t_mem.1 r_mem)).symm.trans primitive
  exact eq_add_of_sub_eq' integral.symm

/-- **Two cells whose centerlines meet have two motions** under a contact whose normal is chosen
there, whatever the choice. -/
theorem exists_two_partings [CompleteSpace E] {c d : ℝ} (c_pos : 0 < c) (d_pos : 0 < d)
    {u : E} (unit_u : ‖u‖ = 1) {T : ℝ} (T_pos : 0 < T) : ∃ v w : ℝ → E, v 0 = 0 ∧ w 0 = 0 ∧
      Integrates T v (fun t => partingRate c d u (v t)) ∧
      Integrates T w (fun t => partingRate c d u (w t)) ∧ v T ≠ w T := by
  refine ⟨_, _, ?_, ?_, integrates_parting c_pos d_pos abs_one unit_u T_pos.le,
    integrates_parting c_pos d_pos (s := -1) (by simp) unit_u T_pos.le, ?_⟩
  · simp
  · simp
  · have less : Real.exp (-c * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have far : 0 < d * (1 - Real.exp (-c * T)) := mul_pos d_pos (by linarith)
    intro same
    have nonzero : u ≠ 0 := norm_pos_iff.mp (unit_u ▸ one_pos)
    have := smul_left_injective ℝ nonzero same
    linarith

end MicroSimulator
