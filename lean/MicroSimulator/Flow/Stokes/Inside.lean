module

public import Mathlib.Geometry.Manifold.PartitionOfUnity /- smooth functions between closed sets -/
public import MicroSimulator.Flow.Stokes.Carried /- carried, carriedSlope -/

/-!
# A device that nearly fills another

Lay plates on the walls of a device. The fluid that is left is a device inside the first, and its
ports may be smaller, `Inside`. A test velocity of the inner device is nothing near the plates, so
it is a test velocity of the outer one once it is taken to be nothing in them.

Suppose that the inner device has tests, `HasTests`, and that the motions of the outer device are
carried into it by a small nudge, or by two of them one after the other. Then the outer device has
tests as well, `hasTests_of_carried`. For what is carried is near the motion, and a test velocity
is near what is carried.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient Manifold RealInnerProductSpace

namespace MicroSimulator

/-- **A smooth share between two closed sets**, one near the first and zero near the second. -/
theorem exists_share_between {A B : Set ℝ³} (closed_A : IsClosed A) (closed_B : IsClosed B)
    (apart : Disjoint A B) : ∃ θ : ℝ³ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, θ y = 1) ∧ ∀ x ∈ B, ∀ᶠ y in 𝓝 x, θ y = 0 := by
  obtain ⟨θ, zero, one, within⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ³) closed_B closed_A
      apart.symm
  exact ⟨θ, θ.contMDiff.contDiff, within, eventually_nhdsSet_iff_forall.mp one,
    eventually_nhdsSet_iff_forall.mp zero⟩

/-- **What is small in one set** and nothing in the rest of a larger one is small in that. -/
theorem eLpNorm_le_of_zero {A B : Set ℝ³} (measurable : MeasurableSet A)
    (measurable' : MeasurableSet B) {f : ℝ³ → ℝ} (zero : ∀ x ∈ B, x ∉ A → f x = 0) :
    eLpNorm f 2 (volume.restrict B) ≤ eLpNorm f 2 (volume.restrict A) := by
  have same : f =ᵐ[volume.restrict B] A.indicator f := by
    filter_upwards [ae_restrict_mem measurable'] with x x_mem
    by_cases x_inner : x ∈ A
    · rw [indicator_of_mem x_inner]
    · rw [indicator_of_notMem x_inner, zero x x_mem x_inner]
  rw [eLpNorm_congr_ae same, eLpNorm_indicator_eq_eLpNorm_restrict measurable.nullMeasurableSet]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_measure Measure.restrict_le_self _)

namespace Device

variable {σ : Type*} {device inner : Device σ} {axis : σ → Fin 3} {P : Set ℝ³}

variable (inner device) in
/-- **A device inside another**, which plates that fill `P` keep off its walls. -/
structure Inside (P : Set ℝ³) : Prop where
  /-- the plates hold their edges -/
  closed : IsClosed P
  /-- the fluid is fluid of the other -/
  sub : inner.Ω ⊆ device.Ω
  /-- the rest is taken up by the plates -/
  rest : ∀ x ∈ device.Ω, x ∉ inner.Ω → x ∈ P
  /-- a port is part of a port -/
  port_sub : ∀ i, inner.port i ⊆ device.port i
  /-- the rest of the port is wall or covered -/
  port_rest : ∀ i, ∀ x ∈ device.port i, x ∈ inner.port i ∨ x ∈ closure inner.wall ∨ x ∈ P
  /-- the ports have the same normals -/
  normal : inner.n = device.n
  /-- the walls are walls or covered -/
  wall_rest : ∀ x ∈ closure device.wall, x ∈ closure inner.wall ∨ x ∈ P
  /-- the fluid meets the plates in walls alone -/
  meets : ∀ x ∈ P, x ∈ closure inner.Ω → x ∈ closure inner.wall
  /-- no port opens onto a reservoir -/
  alone : inner.reservoirs = .none inner.port

namespace Inside

variable (inside : Inside device inner P)
include inside

/-- **A field that is nothing near the inner walls** can be cut off smoothly at the plates. -/
theorem exists_cut {K : Set ℝ³} (closed : IsClosed K) (off : Disjoint K (closure inner.wall)) :
    ∃ θ : ℝ³ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x ∈ K, x ∈ closure inner.Ω → ∀ᶠ y in 𝓝 x, θ y = 1) ∧ ∀ x ∈ P, ∀ᶠ y in 𝓝 x, θ y = 0 := by
  obtain ⟨θ, smooth, within, one, zero⟩ := exists_share_between (closed.inter isClosed_closure)
    inside.closed (disjoint_left.mpr fun x x_mem x_P =>
      disjoint_left.mp off x_mem.1 (inside.meets x x_P x_mem.2))
  exact ⟨θ, smooth, within, fun x x_mem x_closure => one x ⟨x_mem, x_closure⟩, zero⟩

/-- **A test velocity of the inner device** is one of the outer device, once it is nothing in the
plates. -/
theorem exists_isTestVelocity {φ : ℝ³ → ℝ³} (test : inner.IsTestVelocity φ) :
    ∃ φ', device.IsTestVelocity φ' ∧ (∀ x ∈ inner.Ω, φ' =ᶠ[𝓝 x] φ) ∧
      ∀ x ∈ P, φ' =ᶠ[𝓝 x] 0 := by
  obtain ⟨θ, smooth, -, one, zero⟩ := inside.exists_cut (isClosed_tsupport φ) test.no_slip
  let φ' (x : ℝ³) : ℝ³ := θ x • φ x
  have same {x : ℝ³} (x_mem : x ∈ closure inner.Ω) : φ' =ᶠ[𝓝 x] φ := by
    by_cases near : x ∈ tsupport φ
    · filter_upwards [one x near x_mem] with y y_one
      simp [φ', y_one]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp near] with y none
      simp [φ', none]
  have none {x : ℝ³} (x_mem : x ∈ P) : φ' =ᶠ[𝓝 x] 0 := by
    filter_upwards [zero x x_mem] with y y_zero
    simp [φ', y_zero]
  have still {x : ℝ³} (x_mem : x ∈ closure inner.wall) : φ' =ᶠ[𝓝 x] 0 := by
    have off := disjoint_right.mp test.no_slip x_mem
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with y none
    simp [φ', none]
  refine ⟨φ', ⟨smooth.smul test.smooth, test.compact.smul_left (f := θ), ?_, fun x x_mem => ?_,
    fun i x x_mem => ?_⟩, fun x x_mem => same (subset_closure x_mem),
      fun x x_mem => none x_mem⟩
  · refine disjoint_left.mpr fun x x_near x_mem => ?_
    have zero : φ' =ᶠ[𝓝 x] 0 := (inside.wall_rest x x_mem).elim still none
    exact notMem_tsupport_iff_eventuallyEq.mpr zero x_near
  · by_cases x_inner : x ∈ inner.Ω
    · rw [div, (same (subset_closure x_inner)).fderiv_eq]
      exact test.incompressible x x_inner
    · have flat : fderiv ℝ φ' x = 0 := by
        rw [(none (inside.rest x x_mem x_inner)).fderiv_eq]
        exact fderiv_const_apply _
      simp [div, flat]
  · rcases inside.port_rest i x x_mem with here | walled | covered
    · obtain ⟨k, k_eq⟩ := test.normal i x here
      refine ⟨k, ?_⟩
      rw [(same (frontier_subset_closure (inner.port_subset i here))).self_of_nhds, k_eq,
        inside.normal]
    · exact ⟨0, by rw [(still walled).self_of_nhds, zero_smul, Pi.zero_apply]⟩
    · exact ⟨0, by rw [(none covered).self_of_nhds, zero_smul, Pi.zero_apply]⟩

/-- **A test velocity of the outer device near a motion of the inner one.** -/
theorem exists_test (has : inner.HasTests axis) {u : ℝ³ → ℝ³} {G : ℝ³ → VelocityGradient}
    (u_mem : MemLp u 2) (G_mem : MemLp G 2) (zero : ∀ x ∉ inner.Ω, u x = 0)
    (zero' : ∀ x ∉ inner.Ω, G x = 0) (conserves : inner.Conserves u) {κ : ℝ≥0∞} (κ_pos : κ ≠ 0) :
    ∃ φ, device.IsTestVelocity φ ∧
      (∀ a, eLpNorm (fun x => φ x a - u x a) 2 (MeasureTheory.volume.restrict device.Ω) ≤ κ) ∧
        (inner.HasSlope axis u G → ∀ j a, eLpNorm (fun x => velocityGradient φ x j a - G x j a) 2
          (MeasureTheory.volume.restrict device.Ω) ≤ κ) := by
  have measure := inner.volume_eq_of_alone inside.alone
  have first : MemLp u 2 inner.volume := measure ▸ u_mem.restrict _
  have second : MemLp G 2 inner.volume := measure ▸ G_mem.restrict _
  let W : inner.VelocityField := WithLp.toLp 2 (first.toLp, second.toLp)
  have W_fst : W.fst =ᵐ[MeasureTheory.volume.restrict inner.Ω] u := by
    rw [← measure]
    exact first.coeFn_toLp
  have W_snd : W.snd =ᵐ[MeasureTheory.volume.restrict inner.Ω] G := by
    rw [← measure]
    exact second.coeFn_toLp
  have passes : inner.Passes W.fst := passes_iff_conserves.mpr (conserves.congr W_fst.symm)
  obtain ⟨φ, test, values, slopes⟩ := has W passes κ κ_pos
  obtain ⟨φ', test', same, none⟩ := inside.exists_isTestVelocity test
  refine ⟨φ', test', fun a => ?_, fun slope j a => ?_⟩
  · refine (eLpNorm_le_of_zero inner.open_Ω.measurableSet device.open_Ω.measurableSet
      fun x x_mem x_out => ?_).trans ((eLpNorm_congr_ae ?_).trans_le
      (values a))
    · rw [(none x (inside.rest x x_mem x_out)).self_of_nhds, zero x x_out]
      simp
    · filter_upwards [ae_restrict_mem inner.open_Ω.measurableSet, W_fst] with x x_mem x_eq
      rw [(same x x_mem).self_of_nhds, x_eq]
  · refine (eLpNorm_le_of_zero inner.open_Ω.measurableSet device.open_Ω.measurableSet
      fun x x_mem x_out => ?_).trans ((eLpNorm_congr_ae ?_).trans_le
      (slopes ⟨slope.congr W_fst.symm W_snd.symm, passes⟩ j a))
    · rw [velocityGradient, (none x (inside.rest x x_mem x_out)).fderiv_eq, zero' x x_out]
      simp
    · filter_upwards [ae_restrict_mem inner.open_Ω.measurableSet, W_snd] with x x_mem x_eq
      rw [velocityGradient, (same x x_mem).fderiv_eq, x_eq]
      rfl

end Inside

/-- A field whose parts have a finite energy has one. -/
private theorem memLp_of_apply {E : Type*} [NormedAddCommGroup E]
    {f : ℝ³ → PiLp 2 fun _ : Fin 3 => E} (measurable : AEStronglyMeasurable f)
    (each : ∀ a, MemLp (fun x => f x a) 2) : MemLp f 2 :=
  (eLpNorm_le_sum_apply measurable).trans_lt
    (ENNReal.sum_lt_top.mpr fun a _ => (each a).eLpNorm_lt_top)

/-- What is near a field of finite energy has one. -/
private theorem memLp_of_near {f g : ℝ³ → ℝ} (mem : MemLp g 2)
    (near : eLpNorm (fun x => f x - g x) 2 ≤ 1) : MemLp f 2 := by
  have rest : MemLp (fun x => f x - g x) 2 := near.trans_lt ENNReal.one_lt_top
  exact (memLp_congr_ae (.of_forall fun x => sub_add_cancel (f x) (g x))).mp (rest.add mem)

variable (device inner axis) in
/-- **A nudge carries the motions of a device** into another. -/
def CarriedBy (ν : ℝ³ → ℝ³) (t : ℝ) : Prop :=
  ∀ Ψ, Undoes (nudge ν t) Ψ → CarriesMotion device inner axis (nudge ν t) Ψ

/-- **A motion and what it is carried to.** -/
private theorem exists_step {ν : ℝ³ → ℝ³} (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν)
    {u : ℝ³ → ℝ³} {G : ℝ³ → VelocityGradient} (u_measurable : StronglyMeasurable u)
    (G_measurable : StronglyMeasurable G) (u_mem : MemLp u 2) (G_mem : MemLp G 2)
    (zero : ∀ x ∉ device.Ω, u x = 0) (zero' : ∀ x ∉ device.Ω, G x = 0)
    (conserves : device.Conserves u) {κ : ℝ≥0∞} (κ_pos : κ ≠ 0) :
    ∃ T > 0, ∀ t ∈ Ioc 0 T, ∀ inner, CarriedBy device inner axis ν t →
      ∃ (u' : ℝ³ → ℝ³) (G' : ℝ³ → VelocityGradient), StronglyMeasurable u' ∧
        StronglyMeasurable G' ∧ MemLp u' 2 ∧ MemLp G' 2 ∧ (∀ x ∉ inner.Ω, u' x = 0) ∧
          (∀ x ∉ inner.Ω, G' x = 0) ∧ inner.Conserves u' ∧
            (device.HasSlope axis u G → inner.HasSlope axis u' G') ∧
              (∀ a, eLpNorm (fun x => u' x a - u x a) 2 ≤ κ) ∧
                ∀ j a, eLpNorm (fun x => G' x j a - G x j a) 2 ≤ κ := by
  obtain ⟨T, T_pos, near⟩ := exists_carried_near smooth compact u_measurable G_measurable u_mem
    G_mem (κ := min κ 1) (lt_min (pos_iff_ne_zero.mpr κ_pos) one_pos).ne'
  obtain ⟨T', T'_pos, undoes⟩ := exists_undoes smooth compact
  refine ⟨min T T', lt_min T_pos T'_pos, fun t t_mem inner by_nudge => ?_⟩
  obtain ⟨⟨u'_measurable, G'_measurable⟩, values, slopes⟩ :=
    near t ⟨t_mem.1, t_mem.2.trans (min_le_left _ _)⟩
  obtain ⟨Ψ, undoes⟩ := undoes t ⟨t_mem.1.le, t_mem.2.trans (min_le_right _ _)⟩
  have carries := by_nudge Ψ undoes
  have out {x : ℝ³} (x_out : x ∉ inner.Ω) : nudge ν t x ∉ device.Ω :=
    fun x_in => x_out (carries.into x x_in)
  refine ⟨carried (nudge ν t) u, carriedSlope (nudge ν t) u G, u'_measurable, G'_measurable,
    memLp_of_apply u'_measurable.aestronglyMeasurable fun a => memLp_of_near
      ((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp_memLp' u_mem)
        ((values a).trans (min_le_right _ _)),
    memLp_of_apply G'_measurable.aestronglyMeasurable fun j => memLp_of_apply
      ((PiLp.continuous_apply 2 _ j).comp_stronglyMeasurable
        G'_measurable).aestronglyMeasurable fun a => memLp_of_near
          (((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp
            (PiLp.proj 2 (fun _ : Fin 3 => ℝ³) j : VelocityGradient →L[ℝ] ℝ³)).comp_memLp' G_mem)
          ((slopes j a).trans (min_le_right _ _)),
    fun x x_out => ?_, fun x x_out => ?_, conserves.carried undoes carries zero,
    fun slope => slope.carried undoes carries zero zero',
    fun a => (values a).trans (min_le_left _ _), fun j a => (slopes j a).trans (min_le_left _ _)⟩
  · ext a
    simp [carried, displaced, zero _ (out x_out)]
  · ext j a
    simp [carriedSlope, zero _ (out x_out), zero' _ (out x_out)]

/-- **A device has tests** if two small nudges, one after the other, carry its motions into a device
inside it that has tests. -/
theorem hasTests_of_carried {ν : ℝ³ → ℝ³} (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν)
    (step : ∀ T > 0, ∃ t ∈ Ioc 0 T, ∃ (middle : Device σ) (ν' : ℝ³ → ℝ³),
      CarriedBy device middle axis ν t ∧ ContDiff ℝ ∞ ν' ∧ HasCompactSupport ν' ∧
        ∀ T' > 0, ∃ t' ∈ Ioc 0 T', ∃ (inner : Device σ) (P : Set ℝ³),
          CarriedBy middle inner axis ν' t' ∧ Inside device inner P ∧ inner.HasTests axis) :
    device.HasTests axis := by
  intro W passes κ κ_pos
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  have third_pos : κ / 3 ≠ 0 := (ENNReal.div_pos κ_pos (by norm_num)).ne'
  -- the motion as a field that is nothing outside the fluid
  let u : ℝ³ → ℝ³ := device.Ω.indicator W.fst
  let G : ℝ³ → VelocityGradient := device.Ω.indicator W.snd
  have finite {F : Type} [NormedAddCommGroup F] (E : Lp F 2 device.volume) :
      MemLp (device.Ω.indicator E) 2 := by
    refine (memLp_indicator_iff_restrict measurable.nullMeasurableSet).mpr ?_
    rw [← device.restrict_volume]
    exact (Lp.memLp E).restrict _
  have same {F : Type} [NormedAddCommGroup F] (f : ℝ³ → F) :
      f =ᵐ[MeasureTheory.volume.restrict device.Ω] device.Ω.indicator f := by
    filter_upwards [ae_restrict_mem measurable] with x x_mem
    rw [indicator_of_mem x_mem]
  obtain ⟨T, T_pos, first⟩ := exists_step (axis := axis) smooth compact
    ((Lp.stronglyMeasurable W.fst).indicator measurable)
    ((Lp.stronglyMeasurable W.snd).indicator measurable) (finite W.fst) (finite W.snd)
    (fun x x_out => indicator_of_notMem x_out _) (fun x x_out => indicator_of_notMem x_out _)
    ((passes_iff_conserves.mp passes).congr (same _)) third_pos
  obtain ⟨t, t_mem, middle, ν', by_nudge, smooth', compact', steps⟩ := step T T_pos
  obtain ⟨u₁, G₁, u₁_measurable, G₁_measurable, u₁_mem, G₁_mem, zero₁, zero₁', conserves₁, slope₁,
    values₁, slopes₁⟩ := first t t_mem middle by_nudge
  obtain ⟨T', T'_pos, second⟩ := exists_step (axis := axis) smooth' compact' u₁_measurable
    G₁_measurable u₁_mem G₁_mem zero₁ zero₁' conserves₁ third_pos
  obtain ⟨t', t'_mem, inner, P, by_nudge', inside, has⟩ := steps T' T'_pos
  obtain ⟨u₂, G₂, u₂_measurable, G₂_measurable, u₂_mem, G₂_mem, zero₂, zero₂', conserves₂, slope₂,
    values₂, slopes₂⟩ := second t' t'_mem inner by_nudge'
  obtain ⟨φ, test, values, slopes⟩ := inside.exists_test has u₂_mem G₂_mem zero₂ zero₂' conserves₂
    third_pos
  -- three small steps
  have three {f f₂ f₁ f₀ : ℝ³ → ℝ}
      (one : eLpNorm (fun x => f x - f₂ x) 2 (MeasureTheory.volume.restrict device.Ω) ≤ κ / 3)
      (two : eLpNorm (fun x => f₂ x - f₁ x) 2 ≤ κ / 3)
      (last : eLpNorm (fun x => f₁ x - device.Ω.indicator f₀ x) 2 ≤ κ / 3) :
      eLpNorm (fun x => f x - f₀ x) 2 (MeasureTheory.volume.restrict device.Ω) ≤ κ := by
    have split : (fun x => f x - f₀ x) =ᵐ[MeasureTheory.volume.restrict device.Ω]
        ((fun x => f x - f₂ x) + fun x => f₂ x - f₁ x) +
          fun x => f₁ x - device.Ω.indicator f₀ x := by
      filter_upwards [same f₀] with x x_eq
      rw [Pi.add_apply, Pi.add_apply, ← x_eq]
      ring
    rw [eLpNorm_congr_ae split]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans
      (add_le_add one ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans two)))
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans last)).trans_eq
          (ENNReal.add_thirds κ))
  have cut {F E : Type} [Zero F] [Zero E] (f : ℝ³ → F) (part : F → E) (none : part 0 = 0) (x : ℝ³) :
      part (device.Ω.indicator f x) = device.Ω.indicator (fun x => part (f x)) x := by
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem, none]
  refine ⟨φ, test, fun a => three (values a) (values₂ a) ?_, fun clings j a =>
    three (slopes (slope₂ (slope₁ ?_)) j a) (slopes₂ j a) ?_⟩
  · simpa only [cut W.fst (fun v : ℝ³ => v a) rfl] using values₁ a
  · exact HasSlope.congr clings.gradient (same _) (same _)
  · simpa only [cut W.snd (fun S : VelocityGradient => S j a) rfl] using slopes₁ j a

end Device

end MicroSimulator
