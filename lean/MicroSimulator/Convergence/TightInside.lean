module

public import MicroSimulator.Coupling.Corners.Tight /- IsTight -/
public import MicroSimulator.Flow.Stokes.Inside /- Inside, exists_cut -/

/-!
# Tight devices with a tight device inside

A device is tight if each field with a weak gradient that is weakly zero in the ports is a limit of
test fields, `Device.IsTight`. Lay plates on the walls of a device. A field of the device is one of
the device inside, since a flux that vanishes near the plates is a flux of both. So if the inner
device is tight, a test field comes near the field there.

It is a test field of the outer device once it is read at places a little displaced,
`isTight_of_read`. The displacement leads what is in the plates into the inner fluid, and it leads
the ports to places behind the inner ports, where the field is taken to be nothing.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace MicroSimulator

variable {ν : ℝ³ → ℝ³}

/-- **A smooth field near another is still near it** when it is read a little beside, with its
slopes, wherever that leads to places at which it is near. -/
private theorem exists_read_near (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν)
    {e : ℝ³ → ℝ} {g : Fin 3 → ℝ³ → ℝ} (e_measurable : StronglyMeasurable e)
    (g_measurable : ∀ a, StronglyMeasurable (g a)) (e_mem : MemLp e 2) (g_mem : ∀ a, MemLp (g a) 2)
    {κ : ℝ≥0∞} (κ_pos : κ ≠ 0) :
    ∃ T > 0, ∃ κ' : ℝ≥0∞, κ' ≠ 0 ∧ ∀ t ∈ Ioc 0 T, (∃ Ψ, Undoes (nudge ν t) Ψ) ∧
      ∀ A B : Set ℝ³, MeasurableSet A → (∀ x ∈ A, nudge ν t x ∈ B) → ∀ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ →
        eLpNorm (fun x => φ x - e x) 2 (volume.restrict B) ≤ κ' →
        (∀ a, eLpNorm (fun x => fderiv ℝ φ x (EuclideanSpace.single a 1) - g a x) 2
          (volume.restrict B) ≤ κ') →
        eLpNorm (fun x => φ (nudge ν t x) - e x) 2 (volume.restrict A) ≤ κ ∧
          ∀ a, eLpNorm (fun x => fderiv ℝ (φ ∘ nudge ν t) x (EuclideanSpace.single a 1) - g a x) 2
            (volume.restrict A) ≤ κ := by
  obtain ⟨T, T_pos, spreads⟩ := exists_nudge_spreads smooth compact
  obtain ⟨T', T'_pos, undoes⟩ := exists_undoes smooth compact
  obtain ⟨B₀, B₀_le⟩ := compact.exists_bound_of_continuous smooth.continuous
  obtain ⟨K, K_le⟩ := (compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (smooth.continuous_fderiv (by simp))
  have steep (c a : Fin 3) (x : ℝ³) : |stretch ν c a x| ≤ K := by
    refine (PiLp.norm_apply_le (p := 2) (fderiv ℝ ν x (EuclideanSpace.single a 1)) c).trans ?_
    refine ((fderiv ℝ ν x).le_opNorm _).trans ?_
    simpa using K_le x
  let κ' : ℝ≥0∞ := min (κ / 12) 1
  have quarter_pos : κ / 4 ≠ 0 := (ENNReal.div_pos κ_pos (by norm_num)).ne'
  have κ'_pos : κ' ≠ 0 := (lt_min (ENNReal.div_pos κ_pos (by norm_num)) one_pos).ne'
  have thrice : 3 * κ' ≤ κ / 4 := by
    refine (mul_le_mul_right (min_le_left _ _) 3).trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, show (12 : ℝ≥0∞) = 3 * 4 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), mul_left_comm, ← mul_assoc 3,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  obtain ⟨δ₀, δ₀_pos, near₀⟩ := exists_eLpNorm_comp_sub_le e_measurable e_mem quarter_pos
  choose δ₁ δ₁_pos near₁ using fun a =>
    exists_eLpNorm_comp_sub_le (g_measurable a) (g_mem a) quarter_pos
  let M : ℝ≥0∞ := ∑ c, 3 * (1 + eLpNorm (g c) 2)
  have M_top : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun c _ => ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, (g_mem c).eLpNorm_ne_top⟩)
  have shrinks : Tendsto (fun t : ℝ => t * B₀) (𝓝[>] 0) (𝓝 0) := by
    have line : Continuous fun t : ℝ => t * B₀ := by fun_prop
    simpa using (line.tendsto 0).mono_left nhdsWithin_le_nhds
  have fades : Tendsto (fun t : ℝ => ENNReal.ofReal (t * K) * M) (𝓝[>] 0) (𝓝 0) := by
    have line : Continuous fun t : ℝ => t * K := by fun_prop
    have whole := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (line.tendsto 0)) (.inr M_top)
    simp only [ENNReal.ofReal_zero, zero_mul] at whole
    exact whole.mono_left nhdsWithin_le_nhds
  have early {b : ℝ} (b_pos : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 b := Ioc_mem_nhdsGT b_pos
  have soon := ((((early T_pos).and (early T'_pos)).and
    (shrinks.eventually (gt_mem_nhds δ₀_pos))).and
      (eventually_all.mpr fun a => shrinks.eventually (gt_mem_nhds (δ₁_pos a)))).and
        (fades.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr quarter_pos)))
  obtain ⟨T₀, T₀_pos, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp soon
  refine ⟨T₀, T₀_pos, κ', κ'_pos, fun t t_mem => ?_⟩
  obtain ⟨⟨⟨⟨t_T, t_T'⟩, t_δ₀⟩, t_δ₁⟩, t_M⟩ := sub t_mem
  refine ⟨undoes t ⟨t_T'.1.le, t_T'.2⟩, fun A B measurable into φ φ_smooth values slopes => ?_⟩
  have whole := contDiff_nudge smooth t
  have differentiable : Differentiable ℝ (nudge ν t) := whole.differentiable (by simp)
  obtain ⟨injective, spread⟩ := spreads t ⟨t_T.1.le, t_T.2⟩
  have moved (x : ℝ³) : ‖nudge ν t x - x‖ ≤ t * B₀ := by
    simp only [nudge, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t_T.1.le]
    exact mul_le_mul_of_nonneg_left (B₀_le x) t_T.1.le
  have read {f : ℝ³ → ℝ} (f_measurable : StronglyMeasurable f) :
      eLpNorm (fun x => f (nudge ν t x)) 2 (volume.restrict A) ≤
        3 * eLpNorm f 2 (volume.restrict B) :=
    eLpNorm_comp_le f_measurable measurable into differentiable injective spread
  have two : κ / 4 + κ / 4 ≤ κ := by
    have : κ / 4 + κ / 4 + (κ / 4 + κ / 4) = 4 * (κ / 4) := by ring
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)] at this
    exact le_self_add.trans this.le
  have φ_slope (a : Fin 3) : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single a 1) :=
    (φ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  constructor
  · have split : (fun x => φ (nudge ν t x) - e x) =
        (fun x => φ (nudge ν t x) - e (nudge ν t x)) + fun x => e (nudge ν t x) - e x := by
      funext x
      simp
    rw [split]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add ?_ ?_).trans two)
    · exact (read (φ_smooth.continuous.stronglyMeasurable.sub e_measurable)).trans
        ((mul_le_mul_right values _).trans thrice)
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (near₀ _ differentiable injective spread fun x => (moved x).trans t_δ₀.le)
  · intro a
    have chain (x : ℝ³) : fderiv ℝ (φ ∘ nudge ν t) x (EuclideanSpace.single a 1) =
        ∑ c, stretch (nudge ν t) c a x *
          fderiv ℝ φ (nudge ν t x) (EuclideanSpace.single c 1) := by
      have split : fderiv ℝ (nudge ν t) x (EuclideanSpace.single a 1) =
          ∑ c, stretch (nudge ν t) c a x • (EuclideanSpace.single c 1 : ℝ³) := by
        ext d
        simp [stretch, Pi.single_apply]
      rw [fderiv_comp x (φ_smooth.differentiable (by simp) _) (differentiable x),
        ContinuousLinearMap.comp_apply, split, map_sum]
      simp
    have split : (fun x => fderiv ℝ (φ ∘ nudge ν t) x (EuclideanSpace.single a 1) - g a x) =
        ((fun x => ∑ c, (t * stretch ν c a x) *
          fderiv ℝ φ (nudge ν t x) (EuclideanSpace.single c 1)) +
          fun x => fderiv ℝ φ (nudge ν t x) (EuclideanSpace.single a 1) - g a (nudge ν t x)) +
            fun x => g a (nudge ν t x) - g a x := by
      funext x
      rw [chain]
      simp only [stretch_nudge smooth, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.add_apply]
      ring
    have size (c : Fin 3) : eLpNorm (fun x => fderiv ℝ φ (nudge ν t x)
        (EuclideanSpace.single c 1)) 2 (volume.restrict A) ≤ 3 * (1 + eLpNorm (g c) 2) := by
      refine (read (φ_slope c).stronglyMeasurable).trans (mul_le_mul_right ?_ _)
      have parts : (fun x => fderiv ℝ φ x (EuclideanSpace.single c 1)) =
          (fun x => fderiv ℝ φ x (EuclideanSpace.single c 1) - g c x) + g c := by
        funext x
        simp
      rw [parts]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add ((slopes c).trans (min_le_right _ _))
        (eLpNorm_mono_measure _ Measure.restrict_le_self))
    have steps := Device.eLpNorm_sum_mul_le (μ := volume.restrict A) (η := t * K)
      (e := fun c x => t * stretch ν c a x)
      (h := fun c x => fderiv ℝ φ (nudge ν t x) (EuclideanSpace.single c 1)) (fun c x => by
        rw [abs_mul, abs_of_nonneg t_T.1.le]
        exact mul_le_mul_of_nonneg_left (steep c a x) t_T.1.le)
      (fun c => continuous_const.mul (contDiff_stretch smooth c a).continuous)
      fun c => ((φ_slope c).comp whole.continuous).aestronglyMeasurable
    rw [split]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans
      (add_le_add ?_ ?_)) ?_).trans (?_ : κ / 4 + κ / 4 + κ / 4 ≤ κ))
    · exact steps.trans ((mul_le_mul_right (Finset.sum_le_sum fun c _ => size c) _).trans t_M.le)
    · exact (read ((φ_slope a).stronglyMeasurable.sub (g_measurable a))).trans
        ((mul_le_mul_right (slopes a) _).trans thrice)
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (near₁ a _ differentiable injective spread fun x => (moved x).trans (t_δ₁ a).le)
    · have : κ / 4 + κ / 4 + κ / 4 + κ / 4 = 4 * (κ / 4) := by ring
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)] at this
      exact le_self_add.trans this.le

namespace Device

variable {σ : Type*} {device inner : Device σ} {P : Set ℝ³}

/-- **A field that is weakly zero in the ports** is so in the inner device, whose walls are more. -/
theorem Inside.vanishesWeakly (inside : Inside device inner P) {e : ℝ³ → ℝ} {g : ℝ³ → ℝ³}
    (vanishes : device.VanishesWeakly e g) : inner.VanishesWeakly e g := by
  intro Q flux
  obtain ⟨θ, smooth, -, one, zero⟩ := inside.exists_cut (isClosed_tsupport Q) flux.sealed
  let Q' (x : ℝ³) : ℝ³ := θ x • Q x
  have same {x : ℝ³} (x_mem : x ∈ closure inner.Ω) : Q' =ᶠ[𝓝 x] Q := by
    by_cases near : x ∈ tsupport Q
    · filter_upwards [one x near x_mem] with y y_one
      simp [Q', y_one]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp near] with y none
      simp [Q', none]
  have none {x : ℝ³} (x_mem : x ∈ P) : Q' =ᶠ[𝓝 x] 0 := by
    filter_upwards [zero x x_mem] with y y_zero
    simp [Q', y_zero]
  have flux' : device.IsTestFlux Q' := by
    refine ⟨smooth.smul flux.smooth, flux.compact.smul_left (f := θ),
      disjoint_left.mpr fun x x_near x_mem => ?_⟩
    have still : Q' =ᶠ[𝓝 x] 0 := by
      refine (inside.wall_rest x x_mem).elim (fun walled => ?_) none
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (disjoint_right.mp flux.sealed walled)] with y none
      simp [Q', none]
    exact notMem_tsupport_iff_eventuallyEq.mpr still x_near
  rw [← vanishes Q' flux', setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    device.open_Ω.measurableSet inside.sub fun x x_mem => ?_]
  · refine (setIntegral_congr_fun inner.open_Ω.measurableSet fun x x_mem => ?_).symm
    have here := same (subset_closure x_mem)
    simp only [div, here.fderiv_eq, here.self_of_nhds]
  · have here := none (inside.rest x x_mem.1 x_mem.2)
    have flat : fderiv ℝ Q' x = 0 := by
      rw [here.fderiv_eq]
      exact fderiv_const_apply _
    simp [div, flat, here.self_of_nhds]

/-- **A device is tight** if two small nudges, one after the other, read its fluid from the fluid of
a tight device inside it and from places `B` behind the inner ports, and its ports from there. -/
theorem isTight_of_read (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν)
    (step : ∀ T > 0, ∃ t ∈ Ioc 0 T, ∃ ν' : ℝ³ → ℝ³, ContDiff ℝ ∞ ν' ∧ HasCompactSupport ν' ∧
      ∀ T' > 0, ∃ t' ∈ Ioc 0 T', ∃ (inner : Device σ) (P B : Set ℝ³), Inside device inner P ∧
        inner.IsTight ∧ IsClosed B ∧ (∀ x ∈ B, x ∉ device.Ω) ∧
        (∀ x ∈ B, x ∈ closure inner.Ω → ∃ i, x ∈ inner.port i) ∧
        (∀ x ∈ device.Ω, nudge ν' t' (nudge ν t x) ∈ inner.Ω ∪ B) ∧
        ∀ i, ∀ x ∈ device.port i, nudge ν' t' (nudge ν t x) ∈ B ∨
          ∃ k, nudge ν' t' (nudge ν t x) ∈ inner.port k) : device.IsTight := by
  intro e g e_mem g_mem vanishes κ κ_pos
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  -- the field and its slopes, taken to be nothing outside the fluid
  obtain ⟨e', e'_measurable, e'_eq⟩ := e_mem.aestronglyMeasurable
  obtain ⟨g', g'_measurable, g'_eq⟩ := g_mem.aestronglyMeasurable
  let f : ℝ³ → ℝ := device.Ω.indicator e'
  let G (a : Fin 3) : ℝ³ → ℝ := device.Ω.indicator fun x => g' x a
  have G'_measurable (a : Fin 3) : StronglyMeasurable fun x => g' x a :=
    (PiLp.continuous_apply 2 _ a).comp_stronglyMeasurable g'_measurable
  have f_measurable : StronglyMeasurable f := e'_measurable.indicator measurable
  have G_measurable (a) : StronglyMeasurable (G a) := (G'_measurable a).indicator measurable
  have f_mem : MemLp f 2 := (memLp_indicator_iff_restrict measurable.nullMeasurableSet).mpr
    ((memLp_congr_ae e'_eq).mp e_mem)
  have G_mem (a) : MemLp (G a) 2 := by
    refine (memLp_indicator_iff_restrict measurable.nullMeasurableSet).mpr ?_
    exact (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp_memLp' ((memLp_congr_ae g'_eq).mp g_mem)
  have f_out {x : ℝ³} (x_out : x ∉ device.Ω) : f x = 0 := indicator_of_notMem x_out _
  have G_out (a) {x : ℝ³} (x_out : x ∉ device.Ω) : G a x = 0 := indicator_of_notMem x_out _
  have f_eq : f =ᵐ[MeasureTheory.volume.restrict device.Ω] e := by
    filter_upwards [e'_eq, ae_restrict_mem measurable] with x x_eq x_mem
    exact (indicator_of_mem x_mem _).trans x_eq.symm
  have G_eq (a) : G a =ᵐ[MeasureTheory.volume.restrict device.Ω] fun x => g x a := by
    filter_upwards [g'_eq, ae_restrict_mem measurable] with x x_eq x_mem
    exact (indicator_of_mem x_mem _).trans (congrArg (fun v : ℝ³ => v a) x_eq.symm)
  have third_pos : κ / 3 ≠ 0 := (ENNReal.div_pos κ_pos (by norm_num)).ne'
  obtain ⟨T, T_pos, κ₁, κ₁_pos, first⟩ := exists_read_near smooth compact f_measurable G_measurable
    f_mem G_mem third_pos
  obtain ⟨t, t_mem, ν', smooth', compact', steps⟩ := step T T_pos
  obtain ⟨⟨Ψ₁, undoes₁⟩, first⟩ := first t t_mem
  obtain ⟨T', T'_pos, κ₂, κ₂_pos, second⟩ := exists_read_near smooth' compact' f_measurable
    G_measurable f_mem G_mem κ₁_pos
  obtain ⟨t', t'_mem, inner, P, B, inside, tight, closed, clear, meets, into, exits⟩ :=
    steps T' T'_pos
  obtain ⟨⟨Ψ₂, undoes₂⟩, second⟩ := second t' t'_mem
  -- a test field of the inner device, which is nothing behind the ports
  have below : MeasureTheory.volume.restrict inner.Ω ≤ MeasureTheory.volume.restrict device.Ω :=
    Measure.restrict_mono_set _ inside.sub
  obtain ⟨φ, test, values, slopes, bound⟩ := tight e g (e_mem.mono_measure below)
    (g_mem.mono_measure below) (inside.vanishesWeakly vanishes) κ₂ κ₂_pos
  have rests (i : σ) {x : ℝ³} (x_mem : x ∈ inner.port i) : φ =ᶠ[𝓝 x] 0 := by
    obtain ⟨ρ, stands⟩ := test.at_port
    filter_upwards [eventually_nhdsSet_iff_forall.mp (stands i) x x_mem] with y y_eq
    simpa [Device.untied, Reservoirs.none] using y_eq
  obtain ⟨θ, θ_smooth, within, one, zero⟩ := exists_share_between
    ((isClosed_tsupport φ).inter (isClosed_closure (s := inner.Ω))) closed
      (disjoint_left.mpr fun x x_mem x_B => by
        obtain ⟨i, x_port⟩ := meets x x_B x_mem.2
        exact notMem_tsupport_iff_eventuallyEq.mpr (rests i x_port) x_mem.1)
  let φ' (x : ℝ³) : ℝ := θ x * φ x
  have φ'_smooth : ContDiff ℝ ∞ φ' := θ_smooth.mul test.smooth
  have same {x : ℝ³} (x_mem : x ∈ closure inner.Ω) : φ' =ᶠ[𝓝 x] φ := by
    by_cases near : x ∈ tsupport φ
    · filter_upwards [one x ⟨near, x_mem⟩] with y y_one
      simp [φ', y_one]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp near] with y none
      simp [φ', none]
  have none {x : ℝ³} (x_mem : x ∈ B) : φ' =ᶠ[𝓝 x] 0 := by
    filter_upwards [zero x x_mem] with y y_zero
    simp [φ', y_zero]
  have inner_measurable : MeasurableSet inner.Ω := inner.open_Ω.measurableSet
  have union_measurable := inner_measurable.union closed.measurableSet
  have value_le : eLpNorm (fun x => φ' x - f x) 2
      (MeasureTheory.volume.restrict (inner.Ω ∪ B)) ≤ κ₂ := by
    refine (eLpNorm_le_of_zero inner_measurable union_measurable fun x x_mem x_out => ?_).trans
      ((eLpNorm_congr_ae ?_).trans_le values)
    · have x_B := x_mem.resolve_left x_out
      rw [(none x_B).self_of_nhds, f_out (clear x x_B)]
      simp
    · filter_upwards [ae_mono below f_eq, ae_restrict_mem inner_measurable] with x x_eq x_mem
      rw [x_eq, (same (subset_closure x_mem)).self_of_nhds]
  have slope_le (a : Fin 3) : eLpNorm (fun x => fderiv ℝ φ' x (EuclideanSpace.single a 1) - G a x) 2
      (MeasureTheory.volume.restrict (inner.Ω ∪ B)) ≤ κ₂ := by
    refine (eLpNorm_le_of_zero inner_measurable union_measurable fun x x_mem x_out => ?_).trans
      (le_trans ?_ slopes)
    · have x_B := x_mem.resolve_left x_out
      have flat : fderiv ℝ φ' x = 0 := by
        rw [(none x_B).fderiv_eq]
        exact fderiv_const_apply _
      rw [flat, G_out a (clear x x_B)]
      simp
    · refine eLpNorm_mono_ae ?_ ?_
      · exact ((((φ'_smooth.continuous_fderiv (by simp)).clm_apply
          continuous_const).stronglyMeasurable.sub (G_measurable a))).aestronglyMeasurable
      filter_upwards [ae_mono below (G_eq a), ae_restrict_mem inner_measurable] with x x_eq x_mem
      rw [x_eq, (same (subset_closure x_mem)).fderiv_eq, ← gradient_apply]
      exact PiLp.norm_apply_le (∇ φ x - g x) a
  -- read twice
  obtain ⟨values₂, slopes₂⟩ := second (nudge ν' t' ⁻¹' (inner.Ω ∪ B)) _
    (undoes₂.smooth.continuous.measurable union_measurable) (fun x x_mem => x_mem) φ' φ'_smooth
      value_le slope_le
  obtain ⟨values₁, slopes₁⟩ := first device.Ω _ measurable into (φ' ∘ nudge ν' t')
    (φ'_smooth.comp undoes₂.smooth) values₂ slopes₂
  let ψ : ℝ³ → ℝ := (φ' ∘ nudge ν' t') ∘ nudge ν t
  have ψ_smooth : ContDiff ℝ ∞ ψ := (φ'_smooth.comp undoes₂.smooth).comp undoes₁.smooth
  have back {Φ Ψ : ℝ³ → ℝ³} (undoes : Undoes Φ Ψ) {q : ℝ³ → ℝ} (q_compact : HasCompactSupport q) :
      HasCompactSupport (q ∘ Φ) :=
    q_compact.comp_homeomorph ⟨⟨Φ, Ψ, undoes.left, undoes.right⟩, undoes.smooth.continuous,
      undoes.smooth'.continuous⟩
  have moves : Continuous fun x => nudge ν' t' (nudge ν t x) :=
    undoes₂.smooth.continuous.comp undoes₁.smooth.continuous
  refine ⟨ψ, .of_const ψ_smooth (back undoes₁ (back undoes₂ (test.compact.mul_left (f := θ))))
    fun i => eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_, ?_, ?_, fun M M_nonneg le x => ?_⟩
  · rcases exits i x x_mem with behind | ⟨k, there⟩
    · filter_upwards [moves.continuousAt.eventually (none behind)] with y y_eq
      exact y_eq
    · filter_upwards [moves.continuousAt.eventually (rests k there)] with y y_eq
      exact (congrArg _ y_eq).trans (mul_zero _)
  · refine (eLpNorm_congr_ae ?_).trans_le (values₁.trans (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (by norm_num))))
    filter_upwards [f_eq] with x x_eq
    rw [x_eq]
    rfl
  · have whole : AEStronglyMeasurable (fun x => ∇ ψ x - g x)
        (MeasureTheory.volume.restrict device.Ω) :=
      (contDiff_gradient ψ_smooth).continuous.aestronglyMeasurable.sub g_mem.aestronglyMeasurable
    refine (eLpNorm_le_sum_apply whole).trans ((Finset.sum_le_sum fun a _ =>
      (eLpNorm_congr_ae ?_).trans_le (slopes₁ a)).trans_eq ?_)
    · filter_upwards [G_eq a] with x x_eq
      rw [x_eq, PiLp.sub_apply, gradient_apply]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  · have small := bound M M_nonneg (ae_mono below le) (nudge ν' t' (nudge ν t x))
    have share := within (nudge ν' t' (nudge ν t x))
    change |θ _ * φ _| ≤ M
    rw [abs_mul, abs_of_nonneg share.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) share.2).trans small

end Device

end MicroSimulator
