module

public import MicroSimulator.Transport.Signals.Stepped /- exists_isCarried, IsStepped -/

/-!
# A signal hardly moves in a short moment

Near every field there is a smooth one that stands at the levels of the ports. A signal that starts
from it, and of which nothing is made, stays near it for a moment. How long depends on the field and
on the energy of the flow, and on nothing else of the flow, `exists_settled`. A field moves with the
levels of the ports in that moment, up to its end, where they may step.

The signal is compared with the smooth field, as that moves along with the levels. The flow does not
add to the energy of the difference, so only the flux of the smooth field counts, and that is
as large as the field and the flow allow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {D : ℝ → Lp ℝ ⊤ device.volume}
  {v α β : ℝ}

/-- **Near every field there is a smooth one** that stands at the levels of the ports, if any
does. -/
theorem exists_pair_near (apart : device.reservoirs.AreApart) {level : σ → ℝ}
    (allowed : (device.solutes level).Nonempty)
    (x : Lp ℝ 2 device.volume) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ (φ : ℝ³ → ℝ) (test : device.IsTestSolute level φ), ‖test.pair.fst - x‖ < ε := by
  obtain ⟨_, φ, test, -⟩ := closure_nonempty_iff.mp allowed
  obtain ⟨_, near, _, ⟨ψ, test', rfl⟩, rfl⟩ := Metric.dense_iff.mp
    ((denseRange_value apart).dense_image device.value.continuous dense_pairs) (x - test.pair.fst)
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
/-- **How far a signal gets from a field** that moves with the levels, in the time `r`, where
nothing is made of the signal. The bound holds for their gradients too, over the time. -/
theorem IsCarried.norm_sub_held_sq_le {level : ℝ → σ → ℝ} {held : ℝ → device.SoluteField}
    {rate : ℝ → Lp ℝ 2 device.volume} {K : ℝ} (moving : device.IsMoving level held rate K)
    {u : ℝ → device.Flow} {p : ℝ → device.SoluteField} {r U B H : ℝ}
    (signal : device.IsCarried level D v u r p fun _ => 0)
    (diffuses : device.Diffuses (Icc 0 r) D α β) (v_nonneg : 0 ≤ v)
    (held_le : ∀ t ∈ Icc 0 r, ∀ᵐ x ∂device.volume, |(held t).fst x| ≤ B)
    (held_norm : ∀ t ∈ Icc 0 r, ‖held t‖ ≤ H)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 r)))
    (u_le : ∀ t, ‖u t‖ ≤ U) {t : ℝ} (t_mem : t ∈ Icc 0 r) :
    ‖(p t).fst - (held t).fst‖ ^ 2 + α * ∫ s in 0..t, ‖p s - held s‖ ^ 2 ≤
      (‖(p 0).fst - (held 0).fst‖ ^ 2 + r * ((β + v) * H + ‖device.gift‖ * K +
        |B| * (‖device.current 0‖ + ‖device.stir‖ * U)) ^ 2 / α) * Real.exp (2 * α * t) := by
  have r_nonneg : 0 ≤ r := t_mem.1.trans t_mem.2
  have U_nonneg : 0 ≤ U := (norm_nonneg _).trans (u_le 0)
  have u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 r)) :=
    .of_bound measurable U (.of_forall u_le)
  have held_square : MemLp held 2 (MeasureTheory.volume.restrict (Icc 0 r)) :=
    memLp_course_of_continuous moving.continuous r
  set W := ‖device.current 0‖ + ‖device.stir‖ * U
  have W_nonneg : 0 ≤ W := by positivity
  set S := (β + v) * H + ‖device.gift‖ * K + |B| * W
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨M, p_le⟩ := signal.bounded
  obtain ⟨E, E_flux, E_le⟩ := Device.exists_isFlux held_square (.of_forall held_le) u_square
  obtain ⟨w, w_square, w_eq⟩ := exists_differences (signal.square_integrable.sub held_square) (by
    filter_upwards [signal.mem] with s first s_mem
    have inside := Device.sub_mem (first s_mem) (moving.mem s)
    rwa [sub_self] at inside)
  -- the law of the difference
  have law : IsWeakLaw device.value r (fun t => (p t).fst - (held t).fst) fun t =>
      (device.push (F t) - device.spread (D t) v (held t) - device.gift (rate t)) -
        device.spreadForm D v t (w t) := by
    have both := (signal.isWeakLaw r_nonneg diffuses flux (memLp_const 0)).add_course r_nonneg
      (h := fun t => -(held t).fst) (x := fun t => -rate t)
      (device.fieldValue.continuous.comp moving.continuous).neg.continuousOn
      (moving.memLp_rate r).neg (fun y => by
        simpa only [inner_neg_left, neg_apply, ContinuousLinearMap.id_apply] using
          (moving.integrates r y).map (-ContinuousLinearMap.id ℝ ℝ)) (ℓ' := fun t =>
        (device.push (F t) - device.spread (D t) v (held t) - device.gift (rate t)) -
          device.spreadForm D v t (w t)) (by
        filter_upwards [w_eq] with s s_eq s_mem
        exact rate_sub_held device.gift (device.spread (D s) v) (s_eq s_mem) (device.push (F s))
          (rate s))
    simpa only [← sub_eq_add_neg] using both
  have energy := (isWeakForm_spread diffuses v_nonneg).norm_sq_le law w_square (by
    filter_upwards [w_eq] with s s_eq s_mem
    exact congrArg WithLp.fst (s_eq s_mem)) (memLp_const S) (by
      filter_upwards [w_eq, flux.eq, E_flux.eq] with s s_eq one two s_mem
      have still : ⟪F s - E s, (w s).1⟫ ≤ 0 := by
        refine IsMoved.inner_self_le (signal.supplies s s_mem) (M := M + B) ?_ (by
          rw [s_eq s_mem]
          exact (one s_mem).sub (two s_mem))
        rw [s_eq s_mem]
        filter_upwards [p_le s s_mem, held_le s s_mem, Lp.coeFn_sub (p s).fst (held s).fst]
          with x first second difference
        refine (congrArg abs difference).trans_le ?_
        exact (abs_sub _ _).trans (add_le_add first second)
      have moved : device.push (F s) (w s) ≤ |B| * W * ‖w s‖ := by
        rw [inner_sub_left, sub_nonpos] at still
        refine still.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((E_le s).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))) (norm_nonneg _)))
        exact (norm_current_le _).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (u_le s) (norm_nonneg _)) _)
      have fallen : -(device.spread (D s) v (held s) (w s)) ≤ (β + v) * H * ‖w s‖ :=
        ((neg_le_abs _).trans ((device.spread (D s) v).le_opNorm₂ _ _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul (diffuses.norm_spread_le v_nonneg s_mem)
            (held_norm s s_mem) (norm_nonneg _) ((norm_nonneg _).trans
              (diffuses.norm_spread_le v_nonneg s_mem))) (norm_nonneg _))
      have lost : -(device.gift (rate s) (w s)) ≤ ‖device.gift‖ * K * ‖w s‖ :=
        ((neg_le_abs _).trans (device.gift.le_opNorm₂ _ _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (moving.rate_le s)
            (norm_nonneg _)) (norm_nonneg _))
      have total : S * ‖w s‖ = (β + v) * H * ‖w s‖ +
          ‖device.gift‖ * K * ‖w s‖ + |B| * W * ‖w s‖ := by
        simp only [S]
        ring
      change device.push (F s) (w s) - device.spread (D s) v (held s) (w s) -
        device.gift (rate s) (w s) ≤ _
      linarith) t t_mem
  rw [setIntegral_const, Real.volume_real_Icc_of_le r_nonneg, sub_zero, smul_eq_mul] at energy
  refine le_of_eq_of_le (congrArg (_ + α * ·) (intervalIntegral.integral_congr_ae ?_)) energy
  filter_upwards [w_eq] with s s_eq s_mem
  rw [uIoc_of_le t_mem.1] at s_mem
  exact congrArg (‖·‖ ^ 2) (s_eq ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩).symm

/-- **Near every field there is a start from which a signal hardly moves in a short moment**, in
which nothing is made of it, whatever the flow of no more than a given energy and the diffusivity
between two given numbers. The moment ends at the time `b`, and a field moves with the levels of the
ports. -/
theorem exists_settled (apart : device.reservoirs.AreApart)
    (bounded : Bornology.IsBounded device.Ω) (α_pos : 0 < α) (v_nonneg : 0 ≤ v) (U N : ℝ)
    {level : ℝ → σ → ℝ} {held : ℝ → device.SoluteField} {rate : ℝ → Lp ℝ 2 device.volume} {K : ℝ}
    (moving : device.IsMoving level held rate K) (b : ℝ) (x : Lp ℝ 2 device.volume) {ε : ℝ}
    (ε_pos : 0 < ε) :
    ∃ η > 0, ∀ r ∈ Icc 0 η, ∀ D, device.Diffuses (Icc 0 r) D α β → ∀ u : ℝ → device.Flow,
      AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 r)) → (∀ t, ‖u t‖ ≤ U) →
      (∀ t ∈ Icc 0 r, device.Supplies (u t).1) →
      (∀ t ∈ Ioo 0 r, ∀ i, |level (b - r + t) i| ≤ N) →
        ∃ p, device.IsCarried (fun t => level (b - r + t)) D v u r p (fun _ => 0) ∧
          ∀ t ∈ Icc 0 r, ‖(p t).fst - x‖ ≤ ε := by
  obtain ⟨φ, test, near⟩ := exists_pair_near apart ⟨_, moving.mem b⟩ x (by positivity : 0 < ε / 4)
  obtain ⟨B, φ_le⟩ := test.exists_abs_le
  have K_nonneg := moving.nonneg
  let S := (β + v) * (‖test.pair‖ + K) + ‖device.gift‖ * K +
    |B + K| * (‖device.current 0‖ + ‖device.stir‖ * U)
  let far (r : ℝ) : ℝ := r * S ^ 2 / α * Real.exp (2 * α * r)
  obtain ⟨η, η_pos, small⟩ : ∃ η > 0, ∀ r ∈ Icc 0 η, far r ≤ (ε / 4) ^ 2 ∧
      K * r ≤ ε / 4 ∧ r ≤ 1 := by
    have far_continuous : Continuous far := by fun_prop
    have line : Continuous fun r : ℝ => K * r := by fun_prop
    have first : ∀ᶠ r in 𝓝 (0 : ℝ), far r < (ε / 4) ^ 2 :=
      far_continuous.continuousAt.eventually_lt continuousAt_const (by
        simp only [far, zero_mul, zero_div]
        positivity)
    have second : ∀ᶠ r in 𝓝 (0 : ℝ), K * r < ε / 4 :=
      line.continuousAt.eventually_lt continuousAt_const (by simpa using ε_pos)
    obtain ⟨η, η_pos, all⟩ := Metric.eventually_nhds_iff.mp
      (first.and (second.and (gt_mem_nhds one_pos)))
    refine ⟨η / 2, by positivity, fun r r_mem => ?_⟩
    have := all (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg r_mem.1]; linarith [r_mem.2])
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  refine ⟨η, η_pos, fun r r_mem D diffuses u measurable u_le supplies level_le => ?_⟩
  obtain ⟨far_le, line_le, r_le⟩ := small r r_mem
  have r_nonneg := r_mem.1
  -- the field that is the smooth one at the end
  let near_held (t : ℝ) : device.SoluteField := test.pair + (held t - held b)
  have moves : device.IsMoving level near_held rate K := moving.through test.pair_mem
  have back (t : ℝ) (t_mem : t ∈ Icc 0 r) : |b - r + t - b| ≤ r := by
    rw [abs_le]
    constructor <;> linarith [t_mem.1, t_mem.2]
  have back_le (t : ℝ) (t_mem : t ∈ Icc 0 r) : K * |b - r + t - b| ≤ K * r :=
    mul_le_mul_of_nonneg_left (back t t_mem) K_nonneg
  have held_le (t : ℝ) (t_mem : t ∈ Icc 0 r) :
      ∀ᵐ y ∂device.volume, |(near_held (b - r + t)).fst y| ≤ B + K := by
    filter_upwards [φ_le, moving.near_everywhere b (b - r + t),
      Lp.coeFn_add test.pair.fst (held (b - r + t) - held b).fst] with y first second sum
    refine (congrArg abs sum).trans_le ((abs_add_le _ _).trans (add_le_add first ?_))
    exact (second.trans (back_le t t_mem)).trans (mul_le_of_le_one_right K_nonneg r_le)
  have held_norm (t : ℝ) (t_mem : t ∈ Icc 0 r) : ‖near_held (b - r + t)‖ ≤ ‖test.pair‖ + K :=
    (norm_add_le _ _).trans (add_le_add_right (((moving.near b (b - r + t)).trans
      (back_le t t_mem)).trans (mul_le_of_le_one_right K_nonneg r_le)) _)
  have u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 r)) :=
    .of_bound measurable U (.of_forall u_le)
  obtain ⟨p, signal, start⟩ : ∃ p, device.IsCarried (fun t => level (b - r + t)) D v u r p
      (fun _ => 0) ∧ (p 0).fst = (near_held (b - r + 0)).fst := by
    rcases r_nonneg.eq_or_lt with rfl | r_pos
    · exact ⟨fun _ => near_held (b - 0 + 0), isCarried_zero (held_le 0 ⟨le_rfl, le_rfl⟩)
        (supplies 0 ⟨le_rfl, le_rfl⟩), rfl⟩
    exact exists_isCarried_moving (N := max N (B + K)) (G := 0) (moves.later (b - r)) r_pos
      bounded diffuses v_nonneg u_square supplies (memLp_const 0)
      (fun t t_mem i => (level_le t t_mem i).trans (le_max_left _ _))
      ((held_le 0 ⟨le_rfl, r_nonneg⟩).mono fun _ le => le.trans (le_max_right _ _))
      (.of_forall fun _ _ => by
        filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with y zero
        rw [zero, Pi.zero_apply, abs_zero])
  refine ⟨p, signal, fun t t_mem => ?_⟩
  have energy := signal.norm_sub_held_sq_le (moves.later (b - r)) diffuses v_nonneg held_le
    held_norm measurable u_le t_mem
  have steep : 0 ≤ α * ∫ s in 0..t, ‖p s - near_held (b - r + s)‖ ^ 2 := mul_nonneg α_pos.le
    (intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _)
  rw [start, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at energy
  have away : ‖(p t).fst - (near_held (b - r + t)).fst‖ ≤ ε / 4 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (((le_add_of_nonneg_right steep).trans energy).trans (le_trans ?_ far_le))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left t_mem.2 (by positivity))) (by positivity)
  have moved : ‖(near_held (b - r + t)).fst - test.pair.fst‖ ≤ K * r := by
    have same : (near_held (b - r + t)).fst - test.pair.fst = (held (b - r + t) - held b).fst :=
      add_sub_cancel_left test.pair.fst (held (b - r + t) - held b).fst
    rw [same]
    exact (WithLp.norm_fst_le _ _).trans ((moving.near b (b - r + t)).trans (back_le t t_mem))
  have := norm_sub_le_norm_sub_add_norm_sub (p t).fst (near_held (b - r + t)).fst x
  have := norm_sub_le_norm_sub_add_norm_sub (near_held (b - r + t)).fst test.pair.fst x
  linarith

end MicroSimulator.Device
