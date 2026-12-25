module

public import MicroSimulator.Device.Channel /- exists_ramps, isTestSolute_ramp -/
public import MicroSimulator.Device.Uniform /- uniformVelocity -/
public import MicroSimulator.Flow.Steady.Driven /- intake, sum_intake -/

/-!
# What pressures can drive through a slab

Let the ports of a device lie on the two sides of a slab `a < x < b` across one axis, and let one
pressure stand on each side. This module bounds what flows from the one side to the other,
`Device.IsSteady.sum_intake_le`:

  `Q ≤ D V / (r (b - a)²)`,

for a difference `D` between the pressures, the volume `V` of the fluid in the slab, and a
resistance that takes at least `r u²` from a fluid of the speed `u`.

A flow carries the same amount through every cross-section of the slab. So `Q (b - a)` is the
integral of the velocity along the axis over the slab, `Device.inner_slope_of_slab`, and `Q² (b -
a)²` is at most `V ∫ u²` by the inequality of Cauchy and Schwarz. The ports do the work `D Q` on the
fluid, and the resistance takes all of it, so `r ∫ u² ≤ D Q`. The two together are the bound. In a
straight channel, where the velocity is the same everywhere, both are equalities.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {axis : Fin 3} {a b : ℝ} {level : σ → ℝ} {low high : ℝ}

variable (device axis a b) in
/-- **The fluid in the slab** `a < x < b` across an axis. -/
def slab : Set ℝ³ := device.Ω ∩ {x | x axis ∈ Ioo a b}

/-- It can be measured. -/
theorem measurableSet_slab : MeasurableSet (device.slab axis a b) :=
  device.open_Ω.measurableSet.inter
    (measurableSet_Ioo.preimage (contDiff_coordinate axis).continuous.measurable)

/-- **A field does to a flow what the straight slope across a slab does**, where every port lies
before the slab or beyond it. -/
theorem inner_slope_of_slab (bounded : Bornology.IsBounded device.Ω) (ordered : a < b)
    (sides : ∀ i, ∀ x ∈ device.port i,
      x axis ≤ a ∧ level i = low ∨ b ≤ x axis ∧ level i = high) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes level) (w : device.Flow) :
    ⟪q.snd, w.1⟫ = (high - low) / (b - a) *
      ∫ x in device.slab axis a b, ⟪w.1 x, EuclideanSpace.single axis 1⟫ ∂device.volume := by
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded.closure
  obtain ⟨h, C, smooth, at_low, at_high, slope_le, tends⟩ := exists_ramps ordered low high
  let e : ℝ³ := EuclideanSpace.single axis 1
  let s : ℝ := (high - low) / (b - a)
  have test (n) := isTestSolute_ramp sides χ_smooth χ_compact
    (fun i x x_mem => χ_one x (frontier_subset_closure (device.port_subset i x_mem)))
      (smooth n) (at_low n) (at_high n)
  -- where fluid is the slope of a ramp is that of its height
  have slope (n) {x : ℝ³} (x_mem : x ∈ closure device.Ω) :
      ∇ (fun x => χ x * h n (x axis)) x = deriv (h n) (x axis) • e := by
    refine HasGradientAt.gradient ?_
    have outer := ((smooth n).differentiable (by simp) (x axis)).hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (outer.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp [e, EuclideanSpace.inner_single_left]
    · filter_upwards [χ_one x x_mem] with y one
      simp [one]
  -- on both sides of the slab it is zero
  have flat (n) {t : ℝ} (outside : t ∉ Ioo a b) : deriv (h n) t = 0 := by
    rcases le_or_gt t a with before | after
    · exact (Filter.EventuallyEq.deriv_eq
        (eventually_nhdsSet_iff_forall.mp (at_low n) t before)).trans (deriv_const _ _)
    · have beyond : b ≤ t := not_lt.mp fun before => outside ⟨after, before⟩
      exact (Filter.EventuallyEq.deriv_eq
        (eventually_nhdsSet_iff_forall.mp (at_high n) t beyond)).trans (deriv_const _ _)
  -- so it is at the mouth of a reservoir, which lies in a port
  have where_flat : ∀ᵐ x ∂device.volume, x ∉ device.slab axis a b → x axis ∉ Ioo a b := by
    refine ae_add_measure_iff.mpr ⟨?_, device.reservoirs.ae_measure fun j j_mem _ => ?_⟩
    · filter_upwards [ae_restrict_mem device.open_Ω.measurableSet] with x x_mem outside within
      exact outside ⟨x_mem, within⟩
    · obtain ⟨i, mem⟩ := device.reservoirs.mouth_mem j j_mem
      rcases sides i _ mem with ⟨before, _⟩ | ⟨beyond, _⟩
      · exact fun within => within.1.not_ge before
      · exact fun within => within.2.not_ge beyond
  have each (n) : ⟪q.snd, w.1⟫ = ∫ x, deriv (h n) (x axis) * ⟪w.1 x, e⟫ ∂device.volume := by
    rw [inner_slope_eq q_mem (test n).pair_mem w, real_inner_comm, (test n).inner_slope]
    refine integral_congr_ae ?_
    filter_upwards [device.ae_closure] with x x_mem
    simp only [slope n x_mem, real_inner_smul_right]
  have integrable : Integrable (fun x => ⟪w.1 x, e⟫) device.volume :=
    ((Lp.memLp w.1).integrable one_le_two).inner_const e
  have limit : Tendsto (fun n => ∫ x, deriv (h n) (x axis) * ⟪w.1 x, e⟫ ∂device.volume) atTop
      (𝓝 (∫ x, (device.slab axis a b).indicator (fun x => s * ⟪w.1 x, e⟫) x ∂device.volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖⟪w.1 x, e⟫‖) (fun n => ?_)
      (integrable.norm.const_mul C) (fun n => .of_forall fun x => ?_) ?_
    · exact ((((smooth n).continuous_deriv (by simp)).comp
        (contDiff_coordinate axis).continuous).aestronglyMeasurable).mul integrable.1
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (slope_le n _) (norm_nonneg _)
    · filter_upwards [where_flat] with x outside
      by_cases x_mem : x ∈ device.slab axis a b
      · rw [indicator_of_mem x_mem]
        exact (tends _ x_mem.2).mul_const _
      · simp only [indicator_of_notMem x_mem, flat _ (outside x_mem), zero_mul]
        exact tendsto_const_nhds
  rw [tendsto_nhds_unique (tendsto_const_nhds.congr each) limit,
    integral_indicator measurableSet_slab, integral_const_mul]

/-- **A flow carries no more across a slab** than its energy there allows. -/
theorem sq_integral_slab_le (bounded : Bornology.IsBounded device.Ω)
    (w : Lp ℝ³ 2 device.volume) :
    (∫ x in device.slab axis a b, ⟪w x, EuclideanSpace.single axis 1⟫ ∂device.volume) ^ 2 ≤
      MeasureTheory.volume.real (device.slab axis a b) * ‖w‖ ^ 2 := by
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
  let v : Lp ℝ³ 2 device.volume := indicatorConstLp 2
    (s := device.slab axis a b) measurableSet_slab (measure_ne_top device.volume _)
      (EuclideanSpace.single axis 1)
  have carried : ∫ x in device.slab axis a b, ⟪w x, EuclideanSpace.single axis 1⟫ ∂device.volume =
      ⟪v, w⟫ := by
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    exact integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
  have size : ‖v‖ ^ 2 = MeasureTheory.volume.real (device.slab axis a b) := by
    have same : device.volume (device.slab axis a b) =
        MeasureTheory.volume (device.slab axis a b) := by
      have inside : device.slab axis a b ⊆ device.Ω := inter_subset_left
      rw [← Measure.restrict_eq_self _ inside, restrict_volume, Measure.restrict_eq_self _ inside]
    rw [← real_inner_self_eq_norm_sq, L2.inner_indicatorConstLp_indicatorConstLp]
    simpa [Measure.real] using congrArg ENNReal.toReal same
  rw [carried, ← size, ← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ * ‖w‖)]
  exact abs_real_inner_le_norm v w

variable [DecidableEq σ] {F A : Finset σ} {R : Resistance device} {P : σ → ℝ} {U : R.free}

/-- **The most that pressures drive through a slab.** On each side of it all ports hold one
pressure, and those in `A`, on one side, hold no more than `D` above the others. -/
theorem IsSteady.sum_intake_le (steady : IsSteady R P U) (closed : ∀ i ∉ F, device.port i = ∅)
    (stands : ∀ level, (device.untied.solutes level).Nonempty)
    (bounded : Bornology.IsBounded device.Ω) (ordered : a < b) (A_subset : A ⊆ F)
    (sides : (∀ i, ∀ x ∈ device.port i, x axis ≤ a ∧ i ∈ A ∨ b ≤ x axis ∧ i ∉ A) ∨
      ∀ i, ∀ x ∈ device.port i, x axis ≤ a ∧ i ∉ A ∨ b ≤ x axis ∧ i ∈ A)
    {inner outer D : ℝ} (within : ∀ i ∈ A, P i = inner) (others : ∀ i ∈ F, i ∉ A → P i = outer)
    (D_nonneg : 0 ≤ D) (above : inner - outer ≤ D) {r : ℝ} (r_pos : 0 < r)
    (takes : r * ‖U.1.fst‖ ^ 2 ≤ ⟪R.op U.1, U.1⟫) :
    ∑ i ∈ A, device.intake i (R.velocity U) ≤
      D * MeasureTheory.volume.real (device.slab axis a b) / (r * (b - a) ^ 2) := by
  set w := R.velocity U
  set Q := ∑ i ∈ A, device.intake i w with Q_eq
  have wide : 0 < b - a := sub_pos.mpr ordered
  have V_nonneg : 0 ≤ MeasureTheory.volume.real (device.slab axis a b) := measureReal_nonneg
  -- what enters is what crosses the slab
  let level (i : σ) : ℝ := if i ∈ A then 1 else 0
  obtain ⟨q, q_mem⟩ := stands level
  have enters : ⟪q.snd, w.1⟫ = -Q := by
    rw [inner_slope_eq_sum closed stands q_mem, Q_eq]
    simp only [level, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr A_subset]
  have crosses : (Q * (b - a)) ^ 2 ≤
      MeasureTheory.volume.real (device.slab axis a b) * ‖w.1‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (sq_integral_slab_le (axis := axis) (a := a) (b := b) bounded w.1)
    rcases sides with sides | sides
    · have along := inner_slope_of_slab (low := 1) (high := 0) bounded ordered
        (fun i x x_mem => (sides i x x_mem).imp (fun ⟨side, mem⟩ => ⟨side, ite_eq_left mem⟩)
          fun ⟨side, mem⟩ => ⟨side, ite_eq_right mem⟩) q_mem w
      rw [enters, div_mul_eq_mul_div, eq_div_iff wide.ne'] at along
      exact congrArg (· ^ 2) (by linarith)
    · have along := inner_slope_of_slab (low := 0) (high := 1) bounded ordered
        (fun i x x_mem => (sides i x x_mem).imp (fun ⟨side, mem⟩ => ⟨side, ite_eq_right mem⟩)
          fun ⟨side, mem⟩ => ⟨side, ite_eq_left mem⟩) q_mem w
      rw [enters, div_mul_eq_mul_div, eq_div_iff wide.ne'] at along
      exact (congrArg (· ^ 2) (by linarith)).trans (neg_sq _)
  -- the ports do work on it, and the resistance takes that
  have work : ⟪R.op U.1, U.1⟫ = (inner - outer) * Q := by
    obtain ⟨p, p_mem⟩ := stands P
    have all := sum_intake closed stands bounded w
    rw [steady.energy p_mem]
    refine (congrArg Neg.neg (inner_slope_eq_sum closed stands p_mem w)).trans ?_
    rw [neg_neg, ← Finset.sum_sdiff A_subset]
    rw [← Finset.sum_sdiff A_subset, ← Q_eq] at all
    rw [Finset.sum_congr rfl fun i i_mem => by
        rw [others i (Finset.mem_sdiff.mp i_mem).1 (Finset.mem_sdiff.mp i_mem).2],
      Finset.sum_congr (s₁ := A) rfl fun i i_mem => by rw [within i i_mem],
      ← Finset.mul_sum, ← Finset.mul_sum, ← Q_eq]
    linear_combination outer * all
  rcases le_or_gt Q 0 with none | Q_pos
  · exact none.trans (by positivity)
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ Q_pos
  have energy : r * ‖w.1‖ ^ 2 ≤ D * Q :=
    (takes.trans_eq work).trans (mul_le_mul_of_nonneg_right above Q_pos.le)
  calc Q * (r * (b - a) ^ 2) * Q = r * (Q * (b - a)) ^ 2 := by ring
    _ ≤ r * (MeasureTheory.volume.real (device.slab axis a b) * ‖w.1‖ ^ 2) := by gcongr
    _ = MeasureTheory.volume.real (device.slab axis a b) * (r * ‖w.1‖ ^ 2) := by ring
    _ ≤ MeasureTheory.volume.real (device.slab axis a b) * (D * Q) := by gcongr
    _ = D * MeasureTheory.volume.real (device.slab axis a b) * Q := by ring

end MicroSimulator.Device
