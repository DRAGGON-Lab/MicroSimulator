module

public import MicroSimulator.Coupling.Exchange.Spread /- spread, sum_abs_sub_siteMean_le -/
public import Mathlib.MeasureTheory.Function.ContinuousMapDense /- compact support -/

/-!
# The means of a field come back to it

The field that a fine grid makes of its means over the sites is near the field itself by amount, and
equally so for all fields of a compact family, such as a signal at all times of a run,
`FluidGrid.exists_spread_siteMean_le`. A continuous field changes little over a site. Others are
near continuous ones, and means do not add to the amount of a difference.
-/

@[expose] public section

open MeasureTheory Set Topology

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {o : ℝ³} {Ω : Set ℝ³} {f f' : ℝ³ → ℝ}

/-- **Means do not add to the amount of a field.** -/
theorem integral_abs_spread_siteMean_le (h_pos : ∀ a, 0 < g.h a)
    (integrable : IntegrableOn f (g.filled o)) :
    ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o f i) x| ≤ ∫ x in g.filled o, |f x| := by
  rw [← sum_eq_integral_spread h_pos (fun y => |y|) continuous_abs]
  have := sum_abs_sub_siteMean_le (y := 0) h_pos integrable
  have none (x : ℝ³) : g.spread o (0 : g.FluidSite → ℝ) x = 0 := by simp [spread]
  simpa only [none, Pi.zero_apply, zero_sub, abs_neg] using this

/-- **The means of two fields** differ by no more than the fields, by amount. -/
theorem sum_abs_siteMean_sub_le (h_pos : ∀ a, 0 < g.h a) (integrable : IntegrableOn f (g.filled o))
    (integrable' : IntegrableOn f' (g.filled o)) :
    (∏ a, g.h a) * ∑ i : g.FluidSite, |g.siteMean o f i - g.siteMean o f' i| ≤
      ∫ x in g.filled o, |f x - f' x| := by
  have difference : IntegrableOn (fun x => f x - f' x) (g.filled o) := integrable.sub integrable'
  have kept := integral_abs_spread_siteMean_le h_pos difference
  rw [← sum_eq_integral_spread h_pos (fun y => |y|) continuous_abs] at kept
  refine le_trans (le_of_eq ?_) kept
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  have within := subset_iUnion (fun i : g.FluidSite => g.tile o i) i
  simp only [siteMean, setAverage_eq, smul_eq_mul]
  rw [integral_sub (integrable.mono_set within) (integrable'.mono_set within), mul_sub]

/-- The field that a grid makes of numbers is linear in them. -/
theorem spread_sub (y y' : g.FluidSite → ℝ) (x : ℝ³) :
    g.spread o (y - y') x = g.spread o y x - g.spread o y' x := by
  simp only [spread, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases x_mem : x ∈ g.tile o i <;> simp [x_mem]

/-- **The means of near fields come back near each other.** -/
theorem integral_abs_spread_siteMean_sub_le (h_pos : ∀ a, 0 < g.h a)
    (integrable : IntegrableOn f (g.filled o)) (integrable' : IntegrableOn f' (g.filled o)) :
    ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o f i) x - f x| ≤
      2 * (∫ x in g.filled o, |f x - f' x|) +
        ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o f' i) x - f' x| := by
  have within (i : g.FluidSite) : g.tile o i ⊆ g.filled o :=
    subset_iUnion (fun i : g.FluidSite => g.tile o i) i
  have means (i : g.FluidSite) : g.siteMean o (fun x => f x - f' x) i =
      g.siteMean o f i - g.siteMean o f' i := by
    simp only [siteMean, setAverage_eq, smul_eq_mul]
    rw [integral_sub (integrable.mono_set (within i)) (integrable'.mono_set (within i)), mul_sub]
  have difference : IntegrableOn (fun x => f x - f' x) (g.filled o) := integrable.sub integrable'
  have kept := integral_abs_spread_siteMean_le h_pos difference
  have held (y : g.FluidSite → ℝ) := integrableOn_spread (o := o) (y := y) h_pos
  let a (x : ℝ³) := g.spread o (fun i : g.FluidSite => g.siteMean o (fun x => f x - f' x) i) x
  let b (x : ℝ³) := g.spread o (fun i => g.siteMean o f' i) x - f' x
  have a_int : IntegrableOn (fun x => |a x|) (g.filled o) := (held _).abs
  have b_int : IntegrableOn (fun x => |b x|) (g.filled o) := ((held _).sub integrable').abs
  have d_int : IntegrableOn (fun x => |f x - f' x|) (g.filled o) := difference.abs
  have split (x : ℝ³) : g.spread o (fun i => g.siteMean o f i) x - f x =
      a x + b x - (f x - f' x) := by
    have := spread_sub (o := o) (fun i : g.FluidSite => g.siteMean o f i)
      (fun i => g.siteMean o f' i) x
    have same : (fun i : g.FluidSite => g.siteMean o (fun x => f x - f' x) i) =
        (fun i : g.FluidSite => g.siteMean o f i) - fun i : g.FluidSite => g.siteMean o f' i :=
      funext means
    simp only [a, b]
    rw [same, this]
    ring
  calc ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o f i) x - f x|
      ≤ ∫ x in g.filled o, (|a x| + |b x| + |f x - f' x|) :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((a_int.add b_int).add d_int)
          (.of_forall fun x => by
            simp only [split]
            exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _))
    _ = (∫ x in g.filled o, |a x|) + (∫ x in g.filled o, |b x|) +
        ∫ x in g.filled o, |f x - f' x| := by
      have sum : IntegrableOn (fun x => |a x| + |b x|) (g.filled o) := a_int.add b_int
      rw [integral_add sum d_int, integral_add a_int b_int]
    _ ≤ _ := by linarith

/-- **The means of a continuous field** on a bounded device come back near it. -/
theorem exists_spread_siteMean_continuous (bounded : Bornology.IsBounded Ω)
    (continuous : Continuous f) {ε : ℝ} (ε_pos : 0 < ε) : ∃ δ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³},
      (∀ a, 0 < g.h a) → (∀ t, g.fluid t → g.tile o t ⊆ Ω) → ∑ a, g.h a ≤ δ →
        ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o f i) x - f x| ≤ ε := by
  have finite : volume Ω ≠ ⊤ := bounded.measure_lt_top.ne
  let ω : ℝ := ε / (volume.real Ω + 1)
  have ω_pos : 0 < ω := by positivity
  obtain ⟨δ, δ_pos, near⟩ := Metric.uniformContinuousOn_iff.mp
    (bounded.isCompact_closure.uniformContinuousOn_of_continuous continuous.continuousOn) ω ω_pos
  refine ⟨δ / 2, half_pos δ_pos, fun {g o} h_pos inside h_le => ?_⟩
  have pointwise : ∀ x ∈ g.filled o, |g.spread o (fun i => g.siteMean o f i) x - f x| ≤ ω := by
    intro x x_mem
    obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
    rw [spread_eq h_pos x_mem]
    refine abs_siteMean_sub_le h_pos continuous fun x' x'_mem => ?_
    have apart : dist x' x ≤ ∑ a, g.h a := dist_le_of_mem_closure_tile h_pos x'_mem
      (subset_closure x_mem)
    exact (near x' (closure_mono (inside i i.2) x'_mem) x (subset_closure (inside i i.2 x_mem))
      (by linarith)).le
  have small := measureReal_mono (filled_subset (o := o) inside) finite
  calc _ ≤ ∫ _ in g.filled o, ω := integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        (integrableOn_const (volume_filled_ne_top h_pos))
        ((ae_restrict_iff' measurableSet_filled).mpr (.of_forall pointwise))
    _ = volume.real (g.filled o) * ω := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (volume.real Ω + 1) * ω := mul_le_mul_of_nonneg_right (by linarith) ω_pos.le
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **The means of the fields of a compact family** come back near them, for all alike. The family
has to vary continuously by amount. -/
theorem exists_spread_siteMean_le {X : Type*} [TopologicalSpace X] (bounded : Bornology.IsBounded Ω)
    {K : Set X} (compact : IsCompact K) {F : X → ℝ³ → ℝ}
    (integrable : ∀ t ∈ K, IntegrableOn (F t) Ω) (steady : ∀ t ∈ K, ∀ ω > 0, ∀ᶠ t' in 𝓝[K] t,
      ∫ x in Ω, |F t' x - F t x| ≤ ω) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ Ω) → ∑ a, g.h a ≤ δ → ∀ t ∈ K,
        ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o (F t) i) x - F t x| ≤ ε := by
  have finite : volume Ω ≠ ⊤ := bounded.measure_lt_top.ne
  -- one spacing serves near one of the fields
  have each : ∀ t ∈ K, ∃ δ > 0, ∀ᶠ t' in 𝓝[K] t, t' ∈ K → ∀ {g : FluidGrid ℝ} {o : ℝ³},
      (∀ a, 0 < g.h a) → (∀ i, g.fluid i → g.tile o i ⊆ Ω) → ∑ a, g.h a ≤ δ →
        ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o (F t') i) x - F t' x| ≤ ε := by
    intro t t_mem
    obtain ⟨φ, -, φ_near, continuous, φ_int⟩ :=
      (integrable t t_mem).exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 8)
    obtain ⟨δ, δ_pos, back⟩ := exists_spread_siteMean_continuous bounded continuous (half_pos ε_pos)
    refine ⟨δ, δ_pos, ?_⟩
    filter_upwards [steady t t_mem (ε / 8) (by positivity)] with t' first t'_mem g o h_pos inside
      h_le
    have within : volume.restrict (g.filled o) ≤ volume.restrict Ω :=
      Measure.restrict_mono (filled_subset inside) le_rfl
    have f_int := integrable t t_mem
    have f'_int := integrable t' t'_mem
    have one : IntegrableOn (fun x => |F t' x - F t x|) Ω := (f'_int.sub f_int).abs
    have two : IntegrableOn (fun x => |F t x - φ x|) Ω := (f_int.sub φ_int).abs
    have whole : ∫ x in Ω, |F t' x - φ x| ≤ ε / 4 := by
      refine (integral_mono (f'_int.sub φ_int).abs (one.add two) fun x =>
        abs_sub_le _ _ _).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add one two]
      have second : ∫ x in Ω, |F t x - φ x| ≤ ε / 8 := φ_near
      linarith
    have part : ∫ x in g.filled o, |F t' x - φ x| ≤ ε / 4 :=
      (integral_mono_measure within (.of_forall fun _ => abs_nonneg _)
        (f'_int.sub φ_int).abs).trans whole
    have := integral_abs_spread_siteMean_sub_le h_pos (f'_int.mono_set (filled_subset inside))
      (φ_int.mono_measure within)
    linarith [back h_pos inside h_le (o := o)]
  choose! δ δ_pos near using each
  obtain ⟨centers, inside, covers⟩ := compact.elim_nhdsWithin_subcover
    (fun t => {t' | t' ∈ K → ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ i, g.fluid i → g.tile o i ⊆ Ω) → ∑ a, g.h a ≤ δ t →
        ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o (F t') i) x - F t' x| ≤ ε}) near
  rcases centers.eq_empty_or_nonempty with none | some
  · refine ⟨1, one_pos, fun _ _ _ t t_mem => absurd (covers t_mem) ?_⟩
    simp [none]
  · refine ⟨centers.inf' some δ, (Finset.lt_inf'_iff some).mpr fun t t_mem =>
      δ_pos t (inside t t_mem), fun h_pos within h_le t t_mem => ?_⟩
    obtain ⟨center, center_mem, t_near⟩ := mem_iUnion₂.mp (covers t_mem)
    exact t_near t_mem h_pos within (h_le.trans (Finset.inf'_le δ center_mem))

end MicroSimulator.FluidGrid
