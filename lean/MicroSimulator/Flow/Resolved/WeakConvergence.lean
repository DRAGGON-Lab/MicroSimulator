module

public import MicroSimulator.Flow.Resolved.Corners /- exists_sum_sq_le -/
public import MicroSimulator.Flow.Stokes.Snug /- exists_smoothed -/

/-!
# The resolved flow converges to the weak flow

A device with corners has one weak flow, whose slopes may have no bound near an edge where two walls
meet. The velocities that the resolved solver finds approach it as the grid is refined, and nothing
is asked of its smoothness.

A weak flow has no value at a point, and so none on a face. The theorem therefore names a test
velocity as near to the flow as one likes, in the energy of the difference and of its gradient, and
says that every solve on a fine enough grid is that near to the means of the test velocity over the
faces, `converges_to_weak_flow`. The test velocity is found first and the grid after it.

The weak flow is that of the model among its cells, `Device.IsWeakFlow.of_solves`. The device must
be snug, `Device.IsSnug`: then smooth fields come near the flow,
`Device.IsWeakFlow.exists_smoothed`, and a solve is near them by `exists_sum_sq_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.FluidGrid

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {P : σ → ℝ}

/-- **The solver converges to the weak flow** of a snug device. For every `ε` there is a test
velocity within `ε` of the flow, and a `δ` such that every solve on a grid with a spacing of at most
`δ` is near the means of that velocity over the faces. The integral of the square of the error is at
most `ε`, and what the errors `e` of the drag, the force, and the solve add, in proportion to
`e²`. -/
theorem converges_to_weak_flow [Finite σ] (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (closed : ∀ i, IsCompact (device.port i))
    (normal : ∀ i, ∀ x ∈ device.port i, ∀ a ≠ axis i, device.n x a = 0) {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    (continuous_d : ContinuousOn d (closure device.Ω))
    (continuous_s : ContinuousOn s (closure device.Ω)) {u : device.VelocityField}
    (flow : device.IsWeakFlow P d s u) {H : ℝ} (H_pos : 0 < H) :
    ∃ F ≥ 0, ∀ ε > 0, ∃ (φ : ℝ³ → ℝ³) (test : device.IsTestVelocity φ),
      ‖u - test.toMotion‖ ≤ ε ∧ ∃ δ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {drag held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
        {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e →
          g.IsSolveOver o device axis P d s drag held pushes H δ e U Q →
            (∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => φ x a) x) ^ 2 ≤
              ε + F * e ^ 2 := by
  refine ⟨72 * H ^ 4 * ((‖u‖ + 1) ^ 2 + 10 * volume.real device.Ω), by positivity,
    fun ε ε_pos => ?_⟩
  -- fields so near that what they add is half of `ε`
  let C : ℝ := 36 * H ^ 2 * (H ^ 2 + 4)
  have C_pos : 0 < C := by positivity
  let r : ℝ := min ε (min 1 (ε / (2 * C)))
  have r_pos : 0 < r := by positivity
  have r_small : C * r ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      C_pos.le).trans_eq ?_
    field_simp
  obtain ⟨φ, S, π, fields, near, failed, apart⟩ :=
    flow.exists_smoothed snug bounded continuous_d continuous_s r_pos
  obtain ⟨δ, δ_pos, solved⟩ := exists_sum_sq_le bounded closed normal continuous_d continuous_s
    fields H_pos (half_pos ε_pos)
  refine ⟨φ, fields.test, near.trans (min_le_left _ _), δ, δ_pos,
    fun {_ _ _ _ _ e _ _} e_nonneg solve => (solved e_nonneg solve).trans ?_⟩
  have energy : ∫ x in device.Ω, ‖φ x‖ ^ 2 ≤ (‖u‖ + 1) ^ 2 := by
    rw [← Device.norm_sq_eq_setIntegral fields.test.coeFn_fst]
    refine pow_le_pow_left₀ (norm_nonneg _) ((Device.norm_pace_le _).trans ?_) 2
    have := norm_sub_norm_le fields.test.toMotion u
    rw [norm_sub_rev] at this
    linarith [near.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have first := mul_le_mul_of_nonneg_left failed (sq_nonneg H)
  have second := mul_le_mul_of_nonneg_left (add_le_add first (mul_le_mul_of_nonneg_left apart
    (by norm_num : (0 : ℝ) ≤ 4))) (by positivity : 0 ≤ 36 * H ^ 2)
  have third := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left energy
    (10 * volume.real device.Ω)) (by positivity : 0 ≤ 72 * H ^ 4)) (sq_nonneg e)
  have same : 36 * H ^ 2 * (H ^ 2 * r + 4 * r) = C * r := by ring
  rw [same] at second
  refine (add_le_add_left (add_le_add (second.trans r_small) third) _).trans (le_of_eq ?_)
  ring

end MicroSimulator.FluidGrid
