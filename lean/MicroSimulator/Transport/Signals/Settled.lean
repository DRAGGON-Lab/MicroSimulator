module

public import MicroSimulator.Transport.Signals.Stepped /- exists_isCarried, IsStepped -/

/-!
# A signal hardly moves in a short moment

Near every field there is a smooth one that stands at the levels of the ports. A signal that starts
from it, and of which nothing is made, stays near it for a moment. How long depends on the field and
on the energy of the flow, and on nothing else of the flow, `exists_settled`. The levels of the
ports move along a line in that moment, up to its end, where they may step.

The signal is compared with the smooth field, as that moves along with the levels. The flux of the
difference does no work on the difference, so only the flux of the smooth field counts, and that is
as large as the field and the flow allow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {D v : ℝ}

/-- A test field is bounded. -/
theorem IsTestSolute.exists_abs_le {level : σ → ℝ} {φ : ℝ³ → ℝ}
    (test : device.IsTestSolute level φ) : ∃ B, ∀ᵐ x ∂device.volume, |test.pair.fst x| ≤ B := by
  obtain ⟨B, le⟩ := test.compact.exists_bound_of_continuous test.smooth.continuous
  refine ⟨B, ?_⟩
  filter_upwards [test.memLp.coeFn_toLp] with x same
  exact (congrArg abs same).trans_le (le x)

/-- **Near every field there is a smooth one** that stands at the levels of the ports, if any
does. -/
theorem exists_pair_near {level : σ → ℝ} (allowed : (device.solutes level).Nonempty)
    (x : Lp ℝ 2 device.volume) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ (φ : ℝ³ → ℝ) (test : device.IsTestSolute level φ), ‖test.pair.fst - x‖ < ε := by
  obtain ⟨_, φ, test, -⟩ := closure_nonempty_iff.mp allowed
  obtain ⟨_, near, _, ⟨ψ, test', rfl⟩, rfl⟩ := Metric.dense_iff.mp
    (device.denseRange_value.dense_image device.value.continuous dense_pairs) (x - test.pair.fst)
      ε ε_pos
  have both : device.IsTestSolute level (φ + ψ) := by
    simpa using test.combine test' 1 1
  refine ⟨φ + ψ, both, ?_⟩
  have sum : both.pair.fst = test.pair.fst + test'.pair.fst :=
    MemLp.toLp_add test.memLp test'.memLp
  rw [Metric.mem_ball, dist_eq_norm] at near
  refine (congrArg norm ?_).trans_lt near
  rw [sum]
  change _ = test'.pair.fst - (x - test.pair.fst)
  abel

/-- The rate of a signal `q` of which nothing is made, less what a field `h` gains at the rate `x`,
is what acts on their difference `w`. -/
private theorem rate_sub_held {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] (G : Z →L[ℝ] Y) (S : X →L[ℝ] Y) {h w q : X} (same : w = q - h) (f : Y)
    (x : Z) : G 0 - S q + f + G (-x) = f - S h - G x - S w := by
  rw [same, map_sub, map_neg, map_zero]
  abel

variable [IsFiniteMeasure device.volume]

omit [IsFiniteMeasure device.volume] in
/-- **How far a signal gets from a field** that stands at the levels and from which it starts, in a
short time `r`, where the levels move along a line and nothing is made of it. -/
theorem IsCarried.norm_sub_held_sq_le {u : ℝ → device.Flow} {p : ℝ → device.SoluteField}
    {now slope : σ → ℝ} {r U B : ℝ}
    (signal : device.IsCarried (fun t => now + (t - r) • slope) D v u r p fun _ => 0)
    (D_pos : 0 < D) (v_nonneg : 0 ≤ v) (r_le : r ≤ 1) {ψ χ : device.SoluteField}
    (ψ_mem : ψ ∈ device.solutes now) (χ_mem : χ ∈ device.solutes slope)
    (held_le : ∀ t ∈ Icc 0 r, ∀ᵐ x ∂device.volume, |(ψ + (t - r) • χ).fst x| ≤ B)
    (start : (p 0).fst = (ψ + (0 - r) • χ).fst)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 r)))
    (u_le : ∀ t, ‖u t‖ ≤ U) {t : ℝ} (t_mem : t ∈ Icc 0 r) :
    ‖(p t).fst - (ψ + (t - r) • χ).fst‖ ^ 2 ≤
      r * (‖device.spread D v‖ * (‖ψ‖ + ‖χ‖) + ‖device.gift χ.fst‖ + |B| * U) ^ 2 / D *
        Real.exp (2 * D * t) := by
  have r_nonneg : 0 ≤ r := t_mem.1.trans t_mem.2
  have U_nonneg : 0 ≤ U := (norm_nonneg _).trans (u_le 0)
  have u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 r)) :=
    .of_bound measurable U (.of_forall u_le)
  let held (t : ℝ) : device.SoluteField := ψ + (t - r) • χ
  have held_square : MemLp held 2 (MeasureTheory.volume.restrict (Icc 0 r)) :=
    memLp_course_of_continuous (by fun_prop) r
  set K := ‖device.spread D v‖ * (‖ψ‖ + ‖χ‖) + ‖device.gift χ.fst‖ + |B| * U
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨M, p_le⟩ := signal.bounded
  obtain ⟨H, H_flux, H_le⟩ := Device.exists_isFlux held_square (.of_forall held_le) u_square
  obtain ⟨w, w_square, w_eq⟩ := exists_differences (signal.square_integrable.sub held_square) (by
    filter_upwards [signal.mem] with s first s_mem
    have inside := Device.sub_mem (first s_mem) (combine_mem ψ_mem χ_mem 1 (s - r))
    rwa [one_smul, one_smul, sub_self] at inside)
  -- the law of the difference
  have law : IsWeakLaw device.value r (fun t => (p t).fst - (held t).fst) fun t =>
      (device.push (F t) - device.spread D v (held t) - device.gift χ.fst) -
        ((device.spread D v).comp device.differences.subtypeL) (w t) := by
    have line := (signal.isWeakLaw r_nonneg flux (memLp_const 0)).add_line r_nonneg
      (-(ψ.fst - r • χ.fst)) (-χ.fst) (ℓ' := fun t =>
        (device.push (F t) - device.spread D v (held t) - device.gift χ.fst) -
          ((device.spread D v).comp device.differences.subtypeL) (w t)) (by
        filter_upwards [w_eq] with s s_eq s_mem
        exact rate_sub_held device.gift (device.spread D v) (s_eq s_mem) (device.push (F s)) χ.fst)
    have away (s : ℝ) : (p s).fst + (-(ψ.fst - r • χ.fst) + s • -χ.fst) =
        (p s).fst - (ψ.fst + (s - r) • χ.fst) := by module
    simp only [away] at line
    exact line
  have energy := (isWeakForm_spread D_pos v_nonneg r).norm_sq_le law w_square (by
    filter_upwards [w_eq] with s s_eq s_mem
    exact congrArg WithLp.fst (s_eq s_mem)) (memLp_const K) (by
      filter_upwards [w_eq, flux.eq, H_flux.eq] with s s_eq one two s_mem
      have still : ⟪F s - H s, (w s).1.snd⟫ = 0 := by
        refine Flow.inner_flux (u s) (M := M + B) ?_ ?_ <;> rw [s_eq s_mem]
        · filter_upwards [p_le s s_mem, held_le s s_mem, Lp.coeFn_sub (p s).fst (held s).fst]
            with x first second difference
          refine (congrArg abs difference).trans_le ?_
          exact (abs_sub _ _).trans (add_le_add first second)
        · filter_upwards [one s_mem, two s_mem, Lp.coeFn_sub (F s) (H s),
            Lp.coeFn_sub (p s).fst (held s).fst] with x one two first second
          have second : ((p - held) s).fst x = (p s).fst x - (held s).fst x := second
          rw [first, Pi.sub_apply, one, two, second, sub_smul]
      have held_norm : ‖held s‖ ≤ ‖ψ‖ + ‖χ‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, _root_.abs_le]
        constructor <;> linarith [s_mem.1, s_mem.2]
      have moved : device.push (F s) (w s) ≤ |B| * U * ‖w s‖ := by
        have same : ⟪F s, (w s).1.snd⟫ = ⟪H s, (w s).1.snd⟫ := by
          rw [inner_sub_left] at still
          linarith
        refine (same.trans_le (real_inner_le_norm _ _)).trans (mul_le_mul ((H_le s).trans
          (mul_le_mul_of_nonneg_left (u_le s) (abs_nonneg _))) ?_ (norm_nonneg _) (by positivity))
        exact WithLp.norm_snd_le (p := 2) _ (w s).1
      have fallen : -(device.spread D v (held s) (w s)) ≤
          ‖device.spread D v‖ * (‖ψ‖ + ‖χ‖) * ‖w s‖ :=
        ((neg_le_abs _).trans ((device.spread D v).le_opNorm₂ _ _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left held_norm (norm_nonneg _))
            (norm_nonneg _))
      have lost : -(device.gift χ.fst (w s)) ≤ ‖device.gift χ.fst‖ * ‖w s‖ :=
        (neg_le_abs _).trans ((device.gift χ.fst).le_opNorm _)
      have total : K * ‖w s‖ = ‖device.spread D v‖ * (‖ψ‖ + ‖χ‖) * ‖w s‖ +
          ‖device.gift χ.fst‖ * ‖w s‖ + |B| * U * ‖w s‖ := by
        simp only [K]
        ring
      change device.push (F s) (w s) - device.spread D v (held s) (w s) -
        device.gift χ.fst (w s) ≤ _
      linarith) t t_mem
  have start_zero : (p 0).fst - (held 0).fst = 0 := sub_eq_zero.mpr start
  have steep : 0 ≤ D * ∫ s in 0..t, ‖w s‖ ^ 2 := mul_nonneg D_pos.le
    (intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _)
  rw [start_zero, norm_zero, zero_pow two_ne_zero, zero_add, setIntegral_const,
    Real.volume_real_Icc_of_le r_nonneg, sub_zero, smul_eq_mul] at energy
  linarith

/-- **Near every field there is a start from which a signal hardly moves in a short moment**, in
which nothing is made of it, whatever the flow of no more than a given energy. The levels of the
ports move along a line to `now`. -/
theorem exists_settled (bounded : Bornology.IsBounded device.Ω) (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (U N : ℝ) {now slope : σ → ℝ} (allowed : (device.solutes now).Nonempty)
    (allowed' : (device.solutes slope).Nonempty) (x : Lp ℝ 2 device.volume) {ε : ℝ}
    (ε_pos : 0 < ε) :
    ∃ η > 0, ∀ r ∈ Icc 0 η, ∀ u : ℝ → device.Flow,
      AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 r)) → (∀ t, ‖u t‖ ≤ U) →
      (∀ t ∈ Ioo 0 r, ∀ i, |now i + (t - r) * slope i| ≤ N) →
        ∃ p, device.IsCarried (fun t => now + (t - r) • slope) D v u r p (fun _ => 0) ∧
          ∀ t ∈ Icc 0 r, ‖(p t).fst - x‖ ≤ ε := by
  obtain ⟨φ, test, near⟩ := exists_pair_near allowed x (by positivity : 0 < ε / 4)
  obtain ⟨_, ψ, test', -⟩ := closure_nonempty_iff.mp allowed'
  obtain ⟨B, φ_le⟩ := test.exists_abs_le
  obtain ⟨B', ψ_le⟩ := test'.exists_abs_le
  set χ := test'.pair
  let K := ‖device.spread D v‖ * (‖test.pair‖ + ‖χ‖) + ‖device.gift χ.fst‖ + |B + B'| * U
  let far (r : ℝ) : ℝ := r * K ^ 2 / D * Real.exp (2 * D * r)
  obtain ⟨η, η_pos, small⟩ : ∃ η > 0, ∀ r ∈ Icc 0 η, far r ≤ (ε / 4) ^ 2 ∧
      r * ‖χ.fst‖ ≤ ε / 4 ∧ r ≤ 1 := by
    have far_continuous : Continuous far := by fun_prop
    have line : Continuous fun r : ℝ => r * ‖χ.fst‖ := by fun_prop
    have first : ∀ᶠ r in 𝓝 (0 : ℝ), far r < (ε / 4) ^ 2 :=
      far_continuous.continuousAt.eventually_lt continuousAt_const (by
        simp only [far, zero_mul, zero_div]
        positivity)
    have second : ∀ᶠ r in 𝓝 (0 : ℝ), r * ‖χ.fst‖ < ε / 4 :=
      line.continuousAt.eventually_lt continuousAt_const (by simpa using ε_pos)
    obtain ⟨η, η_pos, all⟩ := Metric.eventually_nhds_iff.mp
      (first.and (second.and (gt_mem_nhds one_pos)))
    refine ⟨η / 2, by positivity, fun r r_mem => ?_⟩
    have := all (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg r_mem.1]; linarith [r_mem.2])
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  refine ⟨η, η_pos, fun r r_mem u measurable u_le level_le => ?_⟩
  obtain ⟨far_le, line_le, r_le⟩ := small r r_mem
  have r_nonneg := r_mem.1
  have held_le (t : ℝ) (t_mem : t ∈ Icc 0 r) :
      ∀ᵐ y ∂device.volume, |(test.pair + (t - r) • χ).fst y| ≤ B + B' := by
    filter_upwards [φ_le, ψ_le, Lp.coeFn_add test.pair.fst ((t - r) • χ.fst),
      Lp.coeFn_smul (t - r) χ.fst] with y first second sum scaled
    refine (congrArg abs sum).trans_le ((abs_add_le _ _).trans (add_le_add first ?_))
    rw [scaled, Pi.smul_apply, smul_eq_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans second
    rw [abs_le]
    constructor <;> linarith [t_mem.1, t_mem.2]
  have line (t : ℝ) : now + (t - r) • slope = (now + (-r) • slope) + t • slope := by module
  have stepped : device.IsStepped (fun t => now + (t - r) • slope) r :=
    .step .start r_nonneg (now + (-r) • slope) slope
      ⟨_, by simpa using combine_mem test.pair_mem test'.pair_mem 1 (-r)⟩ ⟨_, test'.pair_mem⟩
      fun t _ => by rw [line, sub_zero]
  have u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 r)) :=
    .of_bound measurable U (.of_forall u_le)
  obtain ⟨p, signal, start⟩ : ∃ p, device.IsCarried (fun t => now + (t - r) • slope) D v u r p
      (fun _ => 0) ∧ (p 0).fst = (test.pair + (0 - r) • χ).fst := by
    rcases r_nonneg.eq_or_lt with rfl | r_pos
    · exact ⟨fun _ => test.pair + (0 - 0 : ℝ) • χ, isCarried_zero (held_le 0 ⟨le_rfl, le_rfl⟩), rfl⟩
    obtain ⟨p, signal, start⟩ := exists_isCarried_line (N := max N (B + B')) (G := 0)
      (g := fun _ => 0) (level := now + (-r) • slope) (slope := slope) r_pos bounded
      D_pos v_nonneg u_square
      ⟨_, by simpa using combine_mem test.pair_mem test'.pair_mem 1 (-r)⟩ ⟨_, test'.pair_mem⟩
      (memLp_const 0) (fun t t_mem i => by
        refine (congrArg abs ?_).trans_le ((level_le t t_mem i).trans (le_max_left _ _))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring)
      ((held_le 0 ⟨le_rfl, r_nonneg⟩).mono fun _ le => le.trans (le_max_right _ _))
      (.of_forall fun _ _ => by
        filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with y zero
        rw [zero, Pi.zero_apply, abs_zero])
    simp only [← line] at signal
    exact ⟨p, signal, start⟩
  refine ⟨p, signal, fun t t_mem => ?_⟩
  have energy := signal.norm_sub_held_sq_le D_pos v_nonneg r_le test.pair_mem test'.pair_mem held_le
    start measurable u_le t_mem
  have away : ‖(p t).fst - (test.pair + (t - r) • χ).fst‖ ≤ ε / 4 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (energy.trans (le_trans ?_ far_le))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left t_mem.2 (by positivity))) (by positivity)
  have moved : ‖(test.pair + (t - r) • χ).fst - test.pair.fst‖ ≤ r * ‖χ.fst‖ := by
    have same : (test.pair + (t - r) • χ).fst - test.pair.fst = (t - r) • χ.fst :=
      add_sub_cancel_left test.pair.fst ((t - r) • χ.fst)
    rw [same, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_le]
    constructor <;> linarith [t_mem.1, t_mem.2]
  have := norm_sub_le_norm_sub_add_norm_sub (p t).fst (test.pair + (t - r) • χ).fst x
  have := norm_sub_le_norm_sub_add_norm_sub (test.pair + (t - r) • χ).fst test.pair.fst x
  linarith

end MicroSimulator.Device
