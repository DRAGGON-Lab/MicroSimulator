module

public import MicroSimulator.Flow.Steady.InFluid /- restrict_volume -/
public import MicroSimulator.Flow.Steady.Resistance /- weigh -/

/-!
# What is left of the forces on a shallow flow, along a run

The shallow solver converges at one rate for all times of a run if what the cells push with, less
what resists the fluid, follows the time in the mean square. The drag and the push of the cells have
no jump at any place, `exists_continuous_toLp`, and the flow has none in the mean square, so this
holds, `exists_continuous_left`. What the gap resists may jump from place to place, but it does not
change with time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MicroSimulator.Device

variable {σ X : Type*} {device : Device σ} [TopologicalSpace X]

/-- **A field without jumps** in the time and the place, up to the walls, follows the time in the
mean square, and in its greatest value. -/
theorem exists_continuous_toLp {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (bounded : Bornology.IsBounded device.Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] {h : X → ℝ³ → E}
    (continuous : ContinuousOn (fun z : X × ℝ³ => h z.1 z.2) (univ ×ˢ closure device.Ω)) :
    ∃ H : X → Lp E p device.volume, Continuous H ∧
      ∀ t, H t =ᵐ[device.volume] device.Ω.indicator (h t) := by
  have finite := device.isFiniteMeasure_volume bounded
  have compact := bounded.isCompact_closure
  have at_time (t : X) : ContinuousOn (h t) (closure device.Ω) :=
    continuous.comp (f := fun x : ℝ³ => (t, x)) (by fun_prop) fun x x_mem => ⟨mem_univ t, x_mem⟩
  have mem (t : X) : MemLp (device.Ω.indicator (h t)) p device.volume := by
    obtain ⟨B, le⟩ := compact.exists_bound_of_continuousOn (at_time t)
    refine .of_bound ?_ (max B 0) (.of_forall fun x => ?_)
    · have inside : AEStronglyMeasurable (device.Ω.indicator (h t)) :=
        (aestronglyMeasurable_indicator_iff device.open_Ω.measurableSet).mpr
          (((at_time t).mono subset_closure).aestronglyMeasurable device.open_Ω.measurableSet)
      exact device.aestronglyMeasurable_volume inside.restrict fun x x_notMem =>
        indicator_of_notMem x_notMem _
    · by_cases x_mem : x ∈ device.Ω
      · rw [indicator_of_mem x_mem]
        exact (le x (subset_closure x_mem)).trans (le_max_left _ _)
      · rw [indicator_of_notMem x_mem, norm_zero]
        exact le_max_right _ _
  refine ⟨fun t => (mem t).toLp, continuous_iff_continuousAt.mpr fun t₀ =>
    Metric.tendsto_nhds.mpr fun ε ε_pos => ?_, fun t => (mem t).coeFn_toLp⟩
  set c : ℝ := measureUnivNNReal device.volume ^ p.toReal⁻¹
  have c_nonneg : 0 ≤ c := by positivity
  obtain ⟨v, v_mem, near⟩ := compact.mem_uniformity_of_prod (f := h) (s := univ) (q := t₀)
    continuous (mem_univ _) (Metric.dist_mem_uniformity (by positivity : 0 < ε / (c + 1)))
  rw [nhdsWithin_univ] at v_mem
  filter_upwards [v_mem] with t t_mem
  rw [dist_eq_norm]
  refine (Lp.norm_le_of_ae_bound (C := ε / (c + 1)) (by positivity) ?_).trans_lt ?_
  · filter_upwards [Lp.coeFn_sub (mem t).toLp (mem t₀).toLp, (mem t).coeFn_toLp,
      (mem t₀).coeFn_toLp] with x less x_eq x_eq'
    rw [less, Pi.sub_apply, x_eq, x_eq']
    by_cases x_mem : x ∈ device.Ω
    · rw [indicator_of_mem x_mem, indicator_of_mem x_mem, ← dist_eq_norm]
      exact (near t t_mem x (subset_closure x_mem)).le
    · rw [indicator_of_notMem x_mem, indicator_of_notMem x_mem, sub_self, norm_zero]
      positivity
  · change c * (ε / (c + 1)) < ε
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith

/-- **What is left of the forces follows the time in the mean square**: the push `s` of the cells,
less what the gap and the drag `d` of the cells resist of the flow `u`. -/
theorem exists_continuous_left (bounded : Bornology.IsBounded device.Ω) {gap : ℝ³ → ℝ}
    (measurable : Measurable gap) {most : ℝ} (gap_le : ∀ x ∈ device.Ω, |gap x| ≤ most)
    {d : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³} {u : X → Lp ℝ³ 2 device.volume}
    (continuous_d : ContinuousOn (fun z : X × ℝ³ => d z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_s : ContinuousOn (fun z : X × ℝ³ => s z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_u : Continuous u) :
    ∃ f : X → Lp ℝ³ 2 device.volume, Continuous f ∧
      ∀ t, ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω,
        f t x = s t x - (gap x + d t x) • u t x := by
  obtain ⟨S, continuous_S, S_eq⟩ := exists_continuous_toLp bounded 2 continuous_s
  obtain ⟨D, continuous_D, D_eq⟩ := exists_continuous_toLp bounded ∞ continuous_d
  have mem : MemLp (device.Ω.indicator gap) ∞ device.volume := by
    refine memLp_top_of_bound (measurable.indicator
      device.open_Ω.measurableSet).aestronglyMeasurable (max most 0) (.of_forall fun x => ?_)
    by_cases x_mem : x ∈ device.Ω
    · rw [indicator_of_mem x_mem]
      exact (gap_le x x_mem).trans (le_max_left _ _)
    · rw [indicator_of_notMem x_mem, norm_zero]
      exact le_max_right _ _
  refine ⟨fun t => S t - weigh (mem.toLp + D t) (u t), continuous_S.sub
    ((((ContinuousLinearMap.lsmul ℝ ℝ).holderL device.volume ∞ 2 2).continuous.comp
      (continuous_const.add continuous_D)).clm_apply continuous_u), fun t => ?_⟩
  rw [← device.restrict_volume]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (S t) (weigh (mem.toLp + D t) (u t))),
    ae_restrict_of_ae (S_eq t), ae_restrict_of_ae (D_eq t), ae_restrict_of_ae mem.coeFn_toLp,
    ae_restrict_of_ae (coeFn_weigh (mem.toLp + D t) (u t)),
    ae_restrict_of_ae (Lp.coeFn_add mem.toLp (D t)), ae_restrict_mem device.open_Ω.measurableSet]
    with x less S_eq D_eq gap_eq weighed sum x_mem
  rw [less, Pi.sub_apply, weighed, sum, Pi.add_apply, S_eq, D_eq, gap_eq, indicator_of_mem x_mem,
    indicator_of_mem x_mem, indicator_of_mem x_mem]

end MicroSimulator.Device
