module

public import MicroSimulator.Coupling.Corners.Tight /- IsTight, IsTestFlux -/
public import MicroSimulator.Flow.Stokes.Sheltered /- setIntegral_mul_div_add_eq_zero -/
public import MicroSimulator.Transport.Signals.Flows /- differences_induction -/

/-!
# Smooth fluxes come near every flux that balances

A signal at a corner has a flux `q` that is only square-integrable, and what is made less what
gathers of it, `f`, balances the flux in the sense of integrals,

  `∫ f w + ⟪q, ∇w⟫ = 0`   for each difference `w` of concentrations.

This module proves that smooth fluxes `Q` that vanish near the walls come near such a pair, with
their divergences near `f`, in a tight device, `IsTight.exists_flux_near`. A scheme on a grid can
then be compared with `Q`, whose divergence over a site is what crosses the sides of the site.

A reservoir gains what crosses its ports. What crosses them of a smooth flux is told by a field `χ`
that is one near these ports and zero near all others: it is `∫ div (χ Q)`, `Device.passes`. With
that for its value in the reservoirs, `Device.gain`, a smooth flux balances too.

The proof is by projection. What is orthogonal to all pairs of a gain and a flux is a field with a
weak gradient. Less its values in the reservoirs, spread by the fields `χ`, it is weakly zero in
all ports. So in a tight device it is a difference of concentrations, and the pair `(f, q)` is
orthogonal to those.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

namespace IsTestFlux

variable {Q Q' : ℝ³ → ℝ³}

/-- No flux is a test flux. -/
theorem zero : device.IsTestFlux 0 where
  smooth := contDiff_const
  compact := .zero
  sealed := by simp

/-- Test fluxes add. -/
theorem add (test : device.IsTestFlux Q) (test' : device.IsTestFlux Q') :
    device.IsTestFlux (Q + Q') where
  smooth := test.smooth.add test'.smooth
  compact := test.compact.add test'.compact
  sealed := (test.sealed.union_left test'.sealed).mono_left (tsupport_add Q Q')

/-- So do their multiples. -/
theorem const_smul (test : device.IsTestFlux Q) (a : ℝ) : device.IsTestFlux (a • Q) where
  smooth := test.smooth.const_smul a
  compact := test.compact.smul_left (f := fun _ => a)
  sealed := test.sealed.mono_left (closure_mono (Function.support_const_smul_subset a Q))

/-- The divergence is continuous. -/
theorem continuous_div (test : device.IsTestFlux Q) : Continuous (div Q) := by
  unfold div
  refine continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp ?_
  exact (test.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- It vanishes far away. -/
theorem compact_div (test : device.IsTestFlux Q) : HasCompactSupport (div Q) :=
  (test.compact.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : ℝ³ →L[ℝ] ℝ³ => ∑ i, L (EuclideanSpace.single i 1) i) (by simp)

/-- The flux is square-integrable. -/
theorem memLp (test : device.IsTestFlux Q) : MemLp Q 2 device.volume :=
  test.smooth.continuous.memLp_of_hasCompactSupport test.compact

/-- So is its divergence. -/
theorem memLp_div (test : device.IsTestFlux Q) : MemLp (div Q) 2 device.volume :=
  test.continuous_div.memLp_of_hasCompactSupport test.compact_div

/-- It is zero on the walls. -/
theorem eq_zero (test : device.IsTestFlux Q) {x : ℝ³} (x_mem : x ∈ closure device.wall) :
    Q x = 0 :=
  image_eq_zero_of_notMem_tsupport fun near => disjoint_left.mp test.sealed near x_mem

end IsTestFlux

/-! ### Fields at the reservoirs -/

variable (device) in
/-- **A field that has given values near the ports of the reservoirs**, and is zero near all other
ports. -/
noncomputable def fill (a : ℕ → ℝ) : device.SoluteField :=
  ∑ j ∈ device.reservoirs.held, a j • device.plug j

/-- **It is a test field**, with the value `a j` near the ports of the reservoir `j`. Its size is in
proportion to these values. -/
theorem exists_fill (apart : device.reservoirs.AreApart) : ∃ K ≥ 0, ∀ a : ℕ → ℝ,
    ∃ φ, ∃ test : device.IsTestSolute 0 φ, device.fill a = test.pair ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (device.port i), φ x = (device.reservoirs.behind i).elim 0 a) ∧
        ∀ M ≥ 0, (∀ j ∈ device.reservoirs.held, |a j| ≤ M) → ∀ x, |φ x| ≤ K * M := by
  classical
  choose χ test same near using fun j : device.reservoirs.held => exists_plug apart j.2
  choose X X_le using fun j => (test j).compact.exists_bound_of_continuous
    (test j).smooth.continuous
  refine ⟨∑ j, |X j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a => ?_⟩
  obtain ⟨sum, pair⟩ := IsTestSolute.exists_sum Finset.univ (fun j => a j.1) test
  have none : ∑ j : device.reservoirs.held, a j.1 • (0 : σ → ℝ) = 0 := by simp
  have value (x : ℝ³) : (∑ j : device.reservoirs.held, a j.1 • χ j) x = ∑ j, a j.1 * χ j x := by
    simp [Finset.sum_apply]
  refine ⟨_, none ▸ sum, ?_, fun i => ?_, fun M M_nonneg a_le x => ?_⟩
  · have whole : device.fill a = sum.pair := by
      rw [pair, fill, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ => by rw [same]
    exact whole
  · filter_upwards [Filter.eventually_all.mpr fun j => near j i] with x at_x
    rw [value]
    simp only [at_x, mul_ite, mul_one, mul_zero]
    cases onto : device.reservoirs.behind i with
    | none => simp
    | some j =>
      have j_mem := apart.1 i j onto
      rw [Finset.sum_eq_single (⟨j, j_mem⟩ : device.reservoirs.held)
        (fun k _ other => ite_eq_right fun eq => other (Subtype.ext (Option.some.inj eq).symm))
          (by simp)]
      simp
  · rw [value, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul ((X_le j x).trans (le_abs_self _)) (a_le j j.2) (abs_nonneg _) (abs_nonneg _)

/-- What is `a j` near the ports of the reservoir `j` is that at its mouth. -/
theorem eq_at_mouth (apart : device.reservoirs.AreApart) {φ : ℝ³ → ℝ} {a : ℕ → ℝ} {b : σ → ℝ}
    (near : ∀ i, ∀ᶠ x in 𝓝ˢ (device.port i), φ x = (device.reservoirs.behind i).elim (b i) a)
    {j : ℕ} (j_mem : j ∈ device.reservoirs.held) :
    φ =ᶠ[𝓝 (device.reservoirs.mouth j)] fun _ => a j := by
  obtain ⟨i, onto, mem⟩ := (apart.2 j j_mem).1
  filter_upwards [eventually_nhdsSet_iff_forall.mp (near i) _ mem] with x same
  rw [same, onto, Option.elim_some]

/-- **A test field has no slope in a reservoir.** -/
theorem IsTestSolute.gradient_mouth (apart : device.reservoirs.AreApart) {level : σ → ℝ}
    {φ : ℝ³ → ℝ} (test : device.IsTestSolute level φ) :
    ∀ᵐ x ∂device.reservoirs.measure, ∇ φ x = 0 := by
  obtain ⟨ρ, near⟩ := test.at_port
  refine device.reservoirs.ae_measure fun j j_mem => ?_
  rw [gradient, (eq_at_mouth apart near j_mem).fderiv_eq]
  simp

variable (device) in
/-- **The fields that have no slope in the reservoirs.** -/
noncomputable def levelFields : Submodule ℝ device.SoluteField :=
  LinearMap.ker ((LpToLpRestrictCLM ℝ³ ℝ³ ℝ device.volume 2 device.Ωᶜ).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ
      (Lp ℝ 2 device.volume) (Lp ℝ³ 2 device.volume)).toContinuousLinearMap)).toLinearMap

/-- They are those whose slope is zero there. -/
theorem mem_levelFields {W : device.SoluteField} :
    W ∈ device.levelFields ↔ ∀ᵐ x ∂device.reservoirs.measure, W.snd x = 0 := by
  change LpToLpRestrictCLM ℝ³ ℝ³ ℝ device.volume 2 device.Ωᶜ W.snd = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero, ← restrict_compl_volume]
  exact eventually_congr ((LpToLpRestrictCLM_coeFn ℝ device.Ωᶜ W.snd).mono fun x same => by
    rw [same]; rfl)

/-- They are a closed set. -/
theorem isClosed_levelFields : IsClosed (device.levelFields : Set device.SoluteField) :=
  ContinuousLinearMap.isClosed_ker _

/-- A test field is one of them. -/
theorem IsTestSolute.pair_mem_levelFields (apart : device.reservoirs.AreApart) {level : σ → ℝ}
    {φ : ℝ³ → ℝ} (test : device.IsTestSolute level φ) : test.pair ∈ device.levelFields := by
  refine mem_levelFields.mpr ?_
  filter_upwards [ae_mono (Measure.le_add_left le_rfl) test.memLp_gradient.coeFn_toLp,
    test.gradient_mouth apart] with x same zero
  exact same.trans zero

/-- **So is each field that the device allows.** -/
theorem solutes_subset_levelFields (apart : device.reservoirs.AreApart) (level : σ → ℝ) :
    device.solutes level ⊆ device.levelFields := by
  refine closure_minimal ?_ isClosed_levelFields
  rintro c ⟨φ, test, value, slope⟩
  exact test.eq_pair value slope ▸ test.pair_mem_levelFields apart

/-! ### The gain of a flux -/

variable (device) in
/-- **What passes the ports of a reservoir** of a flux that vanishes near the walls, out of the
fluid: `∫ div (χ Q)` for the plug `χ` of the reservoir. -/
noncomputable def passes (j : ℕ) (Q : ℝ³ → ℝ³) : ℝ :=
  ∫ x in device.Ω, (device.plug j).fst x * div Q x + ⟪(device.plug j).snd x, Q x⟫

variable (device) in
/-- **What a flux drains at each place**: its divergence in the fluid, and in a reservoir what
crosses the ports from it, by its volume. -/
noncomputable def drain (Q : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  device.Ω.indicator (div Q) x +
    device.atMouths (fun j => -((device.reservoirs.size j : ℝ)⁻¹ * device.passes j Q)) x

/-- In the fluid it is the divergence. -/
theorem drain_of_mem {Q : ℝ³ → ℝ³} {x : ℝ³} (x_mem : x ∈ device.Ω) :
    device.drain Q x = div Q x := by
  rw [drain, indicator_of_mem x_mem, atMouths_of_mem _ x_mem, add_zero]

/-- In a reservoir it is what passes from it. -/
theorem drain_mouth (apart : device.reservoirs.AreApart) {Q : ℝ³ → ℝ³} {j : ℕ}
    (j_mem : j ∈ device.reservoirs.held) : device.drain Q (device.reservoirs.mouth j) =
      -((device.reservoirs.size j : ℝ)⁻¹ * device.passes j Q) := by
  rw [drain, atMouths_mouth apart _ j_mem, indicator_of_notMem
    (device.reservoirs.of_ae_measure device.ae_reservoirs_notMem j_mem), zero_add]

namespace IsTestFlux

variable {Q Q' : ℝ³ → ℝ³}

/-- The divergence of a combination is that of its parts. -/
theorem div_combine (test : device.IsTestFlux Q) (test' : device.IsTestFlux Q') (a b : ℝ)
    (x : ℝ³) : div (a • Q + b • Q') x = a * div Q x + b * div Q' x := by
  have first := test.smooth.differentiable (by simp) x
  have second := test'.smooth.differentiable (by simp) x
  exact (div_add (first.const_smul a) (second.const_smul b)).trans
    (congrArg₂ (· + ·) (div_const_smul a first) (div_const_smul b second))

/-- What a field makes of a test flux is integrable. -/
theorem integrable_inner (test : device.IsTestFlux Q) (W : device.SoluteField) :
    Integrable (fun x => W.fst x * div Q x + ⟪W.snd x, Q x⟫) device.volume :=
  ((Lp.memLp W.fst).integrable_mul test.memLp_div).add
    ((L2.integrable_inner (𝕜 := ℝ) W.snd test.memLp.toLp).congr
      (test.memLp.coeFn_toLp.mono fun x same => congrArg (⟪W.snd x, ·⟫) same))

/-- So it is over the fluid. -/
theorem integrableOn_inner (test : device.IsTestFlux Q) (W : device.SoluteField) :
    IntegrableOn (fun x => W.fst x * div Q x + ⟪W.snd x, Q x⟫) device.Ω :=
  (test.integrable_inner W).mono_measure device.restrict_le_volume

/-- What passes adds. -/
theorem passes_combine (test : device.IsTestFlux Q) (test' : device.IsTestFlux Q') (a b : ℝ)
    (j : ℕ) : device.passes j (a • Q + b • Q') =
      a * device.passes j Q + b * device.passes j Q' := by
  unfold passes
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((test.integrableOn_inner _).const_mul a)
      ((test'.integrableOn_inner _).const_mul b)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [test.div_combine test', Pi.add_apply, Pi.smul_apply, inner_add_right,
    inner_smul_right]
  ring

/-- So does the drain. -/
theorem drain_combine (test : device.IsTestFlux Q) (test' : device.IsTestFlux Q') (a b : ℝ)
    (x : ℝ³) : device.drain (a • Q + b • Q') x = a * device.drain Q x + b * device.drain Q' x := by
  have parts : device.Ω.indicator (div (a • Q + b • Q')) x =
      a * device.Ω.indicator (div Q) x + b * device.Ω.indicator (div Q') x := by
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem, test.div_combine test']
  simp only [drain, parts, test.passes_combine test', atMouths, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- It is square-integrable. -/
theorem memLp_drain (test : device.IsTestFlux Q) : MemLp (device.drain Q) 2 device.volume :=
  (test.memLp_div.indicator device.open_Ω.measurableSet.nullMeasurableSet).add
    ((Lp.memLp _).ae_eq (coeFn_sum_spot _))

/-- The flux within the fluid is square-integrable. -/
theorem memLp_inside (test : device.IsTestFlux Q) : MemLp (device.Ω.indicator Q) 2 device.volume :=
  test.memLp.indicator device.open_Ω.measurableSet.nullMeasurableSet

/-- **A test flux with its drain.** -/
noncomputable def pair (test : device.IsTestFlux Q) : device.SoluteField :=
  WithLp.toLp 2 (test.memLp_drain.toLp, test.memLp_inside.toLp)

/-- **What a test flux makes of a field** is an integral over the fluid, less what passes into the
reservoirs times the field there. -/
theorem inner_pair (test : device.IsTestFlux Q) (apart : device.reservoirs.AreApart)
    (W : device.SoluteField) :
    ⟪test.pair, W⟫ = (∫ x in device.Ω, W.fst x * div Q x + ⟪W.snd x, Q x⟫) -
      ∑ j ∈ device.reservoirs.held, W.fst (device.reservoirs.mouth j) * device.passes j Q := by
  have measurable := device.open_Ω.measurableSet
  let spots (x : ℝ³) : ℝ :=
    device.atMouths (fun j => -((device.reservoirs.size j : ℝ)⁻¹ * device.passes j Q)) x
  have spots_mem : MemLp spots 2 device.volume := (Lp.memLp _).ae_eq (coeFn_sum_spot _)
  have held : ∫ x, spots x * W.fst x ∂device.volume = -∑ j ∈ device.reservoirs.held,
      W.fst (device.reservoirs.mouth j) * device.passes j Q := by
    rw [integral_atMouths_mul apart, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j j_mem => ?_
    have := (NNReal.coe_pos.mpr (device.reservoirs.size_pos j j_mem)).ne'
    field_simp
  change ⟪test.pair.fst, W.fst⟫ + ⟪test.pair.snd, W.snd⟫ = _
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _)
    (L2.integrable_inner (𝕜 := ℝ) _ _), sub_eq_add_neg, ← held, ← restrict_volume,
    ← integral_indicator measurable]
  refine Eq.trans ?_ (integral_add ((test.integrable_inner W).indicator measurable)
    (spots_mem.integrable_mul (Lp.memLp W.fst)))
  refine integral_congr_ae ?_
  filter_upwards [test.memLp_drain.coeFn_toLp, test.memLp_inside.coeFn_toLp] with x x_eq x_eq'
  change ⟪(test.memLp_drain.toLp : ℝ³ → ℝ) x, W.fst x⟫ +
    ⟪(test.memLp_inside.toLp : ℝ³ → ℝ³) x, _⟫ = _
  rw [x_eq, x_eq', real_inner_comm (W.snd x)]
  by_cases x_mem : x ∈ device.Ω
  · simp only [drain, x_mem, indicator_of_mem, RCLike.inner_apply, conj_trivial, spots]
    ring
  · simp only [drain, x_mem, not_false_eq_true, indicator_of_notMem, RCLike.inner_apply,
      conj_trivial, inner_zero_right, spots]
    ring

/-- Its value and its slope determine it. -/
theorem eq_pair (test : device.IsTestFlux Q) {E : device.SoluteField}
    (value : E.fst =ᵐ[device.volume] device.drain Q)
    (slope : E.snd =ᵐ[device.volume] device.Ω.indicator Q) : E = test.pair :=
  (WithLp.equiv 2 _).injective (Prod.ext (Lp.ext (value.trans test.memLp_drain.coeFn_toLp.symm))
    (Lp.ext (slope.trans test.memLp_inside.coeFn_toLp.symm)))

/-- **The pair of a combination** is the combination of the pairs. -/
theorem pair_combine (test : device.IsTestFlux Q) (test' : device.IsTestFlux Q') (a b : ℝ) :
    ((test.const_smul a).add (test'.const_smul b)).pair = a • test.pair + b • test'.pair := by
  refine (((test.const_smul a).add (test'.const_smul b)).eq_pair ?_ ?_).symm
  · filter_upwards [test.memLp_drain.coeFn_toLp, test'.memLp_drain.coeFn_toLp,
      Lp.coeFn_add (a • test.pair.fst) (b • test'.pair.fst), Lp.coeFn_smul a test.pair.fst,
      Lp.coeFn_smul b test'.pair.fst] with x h₁ h₂ h₃ h₄ h₅
    have h₁ : test.pair.fst x = _ := h₁
    have h₂ : test'.pair.fst x = _ := h₂
    refine h₃.trans ?_
    rw [Pi.add_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply, h₁, h₂, test.drain_combine test']
    rfl
  · filter_upwards [test.memLp_inside.coeFn_toLp, test'.memLp_inside.coeFn_toLp,
      Lp.coeFn_add (a • test.pair.snd) (b • test'.pair.snd), Lp.coeFn_smul a test.pair.snd,
      Lp.coeFn_smul b test'.pair.snd] with x h₁ h₂ h₃ h₄ h₅
    have h₁ : test.pair.snd x = _ := h₁
    have h₂ : test'.pair.snd x = _ := h₂
    refine h₃.trans ?_
    rw [Pi.add_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply, h₁, h₂]
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]

/-- **A sum of multiples of test fluxes** is a test flux, and its pair is the sum of theirs. -/
theorem exists_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) {F : ι → ℝ³ → ℝ³}
    (test : ∀ i, device.IsTestFlux (F i)) : ∃ sum : device.IsTestFlux (∑ i ∈ s, a i • F i),
      sum.pair = ∑ i ∈ s, a i • (test i).pair := by
  classical
  have none : (zero : device.IsTestFlux 0).pair = 0 := by
    have := (zero : device.IsTestFlux 0).pair_combine zero 0 0
    simpa using this
  refine Finset.induction_on s ⟨zero, none⟩ fun i s i_notMem ⟨sum, same⟩ => ?_
  simp only [Finset.sum_insert i_notMem, ← same]
  have both := ((test i).const_smul (a i)).add (sum.const_smul 1)
  have pair := (test i).pair_combine sum (a i) 1
  simp only [one_smul] at both pair
  exact ⟨both, pair⟩

end IsTestFlux

/-! ### Orthogonal to all of them -/

/-- **What a test flux makes of a field** is what it makes of the field less its values in the
reservoirs, over the fluid. -/
private theorem inner_pair_eq (apart : device.reservoirs.AreApart) {Q : ℝ³ → ℝ³}
    (test : device.IsTestFlux Q) (W : device.SoluteField) : ⟪test.pair, W⟫ =
      ∫ x in device.Ω, (W - device.fill fun j => W.fst (device.reservoirs.mouth j)).fst x *
        div Q x + ⟪(W - device.fill fun j => W.fst (device.reservoirs.mouth j)).snd x, Q x⟫ := by
  -- both sides are linear in the field
  let through : device.SoluteField →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∫ x in device.Ω, F.fst x * div Q x + ⟪F.snd x, Q x⟫
      map_add' := fun F G => by
        rw [← integral_add (test.integrableOn_inner F) (test.integrableOn_inner G)]
        refine integral_congr_ae ?_
        filter_upwards [ae_mono device.restrict_le_volume (Lp.coeFn_add F.fst G.fst),
          ae_mono device.restrict_le_volume (Lp.coeFn_add F.snd G.snd)] with x value slope
        rw [WithLp.add_fst, WithLp.add_snd, value, slope, Pi.add_apply, Pi.add_apply,
          inner_add_left]
        ring
      map_smul' := fun a F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_mono device.restrict_le_volume (Lp.coeFn_smul a F.fst),
          ae_mono device.restrict_le_volume (Lp.coeFn_smul a F.snd)] with x value slope
        rw [WithLp.smul_fst, WithLp.smul_snd, value, slope, Pi.smul_apply, Pi.smul_apply,
          real_inner_smul_left, smul_eq_mul]
        ring }
  rw [test.inner_pair apart]
  change through W - _ = through (W - _)
  rw [map_sub, fill, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- **A test flux makes nothing of a difference of concentrations.** -/
theorem IsTestFlux.inner_eq_zero (apart : device.reservoirs.AreApart) {Q : ℝ³ → ℝ³}
    (test : device.IsTestFlux Q) {W : device.SoluteField} (W_mem : W ∈ device.differences) :
    ⟪test.pair, W⟫ = 0 := by
  obtain ⟨_, -, fills⟩ := exists_fill apart
  refine differences_induction (P := fun w => ⟪test.pair, w.1⟫ = 0)
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const)
    (fun φ test' => ?_) ⟨W, W_mem⟩
  have held : ∀ᵐ x ∂device.reservoirs.measure, test'.pair.fst x = φ x :=
    ae_mono (Measure.le_add_left le_rfl) test'.memLp.coeFn_toLp
  obtain ⟨ψ, test'', same, near, -⟩ :=
    fills fun j => test'.pair.fst (device.reservoirs.mouth j)
  obtain ⟨ρ, at_port⟩ := test'.at_port
  change ⟪test.pair, test'.pair⟫ = 0
  rw [inner_pair_eq apart, same]
  have rest : test'.pair - test''.pair = (test'.combine test'' 1 (-1)).pair := by
    rw [test'.pair_combine, one_smul, neg_one_smul, sub_eq_add_neg]
  rw [rest]
  refine Eq.trans (integral_congr_ae ?_) (setIntegral_mul_div_add_eq_zero (device := device)
    test.smooth test.compact (test'.combine test'' 1 (-1)).smooth fun x x_mem => ?_)
  · filter_upwards [ae_mono device.restrict_le_volume
      (test'.combine test'' 1 (-1)).memLp.coeFn_toLp, ae_mono device.restrict_le_volume
        (test'.combine test'' 1 (-1)).memLp_gradient.coeFn_toLp] with x value slope
    rw [real_inner_comm]
    exact congrArg₂ (fun a b => a * div Q x + ⟪Q x, b⟫) value slope
  · by_cases port : x ∈ ⋃ i, device.port i
    · obtain ⟨i, port⟩ := mem_iUnion.mp port
      left
      filter_upwards [eventually_nhdsSet_iff_forall.mp (at_port i) x port,
        eventually_nhdsSet_iff_forall.mp (near i) x port] with y one two
      simp only [Pi.add_apply, Pi.smul_apply, one, two, Pi.zero_apply]
      cases onto : device.reservoirs.behind i with
      | none => simp
      | some j =>
        have j_mem := apart.1 i j onto
        have value := device.reservoirs.of_ae_measure held j_mem
        rw [(eq_at_mouth apart at_port j_mem).eq_of_nhds] at value
        simp [value]
    · exact .inr (notMem_tsupport_iff_eventuallyEq.mp fun near =>
        disjoint_left.mp test.sealed near (subset_closure ⟨x_mem, port⟩))

/-- **A field that all test fluxes make nothing of is near a test field**, in a tight device. The
test field is no larger than a multiple of the field. In the reservoirs the field has no slope. -/
theorem IsTight.exists_near (tight : device.IsTight) (apart : device.reservoirs.AreApart) :
    ∃ K ≥ 0, ∀ {W : device.SoluteField},
      (∀ Q, ∀ test : device.IsTestFlux Q, ⟪test.pair, W⟫ = 0) →
      W ∈ device.levelFields → ∀ {ε : ℝ}, 0 < ε →
        ∃ (φ : ℝ³ → ℝ) (test : device.IsTestSolute 0 φ), ‖test.pair - W‖ < ε ∧
          ∀ M ≥ 0, (∀ᵐ x ∂device.volume, |W.fst x| ≤ M) → ∀ x, |φ x| ≤ K * M := by
  obtain ⟨K, K_nonneg, fills⟩ := exists_fill apart
  refine ⟨1 + 2 * K, by positivity, fun {W} none level {ε} ε_pos => ?_⟩
  have within : device.reservoirs.measure ≤ device.volume := Measure.le_add_left le_rfl
  obtain ⟨ψ, test', same, near, ψ_le⟩ := fills fun j => W.fst (device.reservoirs.mouth j)
  let e := W - test'.pair
  have vanishes : device.VanishesWeakly e.fst e.snd := fun Q test => by
    have := inner_pair_eq apart test W
    rw [none Q test, same] at this
    exact this.symm
  obtain ⟨φ, test₀, value, slope, no_larger⟩ := tight e.fst e.snd
    ((Lp.memLp e.fst).mono_measure device.restrict_le_volume)
    ((Lp.memLp e.snd).mono_measure device.restrict_le_volume) vanishes (ENNReal.ofReal (ε / 3))
      (by simpa using ε_pos)
  obtain ⟨_, at_port⟩ := test₀.at_port
  have test : device.IsTestSolute 0 φ := .of_const test₀.smooth test₀.compact at_port
  let whole := test.combine test' 1 1
  have pair : whole.pair - W = test.pair - e := by
    rw [show whole.pair = _ from test.pair_combine test' 1 1, one_smul, one_smul]
    simp only [e]
    abel
  have levels : (1 : ℝ) • (0 : σ → ℝ) + (1 : ℝ) • 0 = 0 := by simp
  refine ⟨(1 : ℝ) • φ + (1 : ℝ) • ψ, levels ▸ whole, ?_, fun M M_nonneg W_le x => ?_⟩
  · have size : ‖whole.pair - W‖ < ε := by
      rw [pair]
      have close {F : Type} [NormedAddCommGroup F] (A B : Lp F 2 device.volume) {f : ℝ³ → F}
          (f_eq : B =ᵐ[device.volume] f) (held : ∀ᵐ x ∂device.reservoirs.measure, f x - A x = 0)
          (le : eLpNorm (fun x => f x - A x) 2 (MeasureTheory.volume.restrict device.Ω) ≤
            ENNReal.ofReal (ε / 3)) : ‖B - A‖ ≤ ε / 3 := by
        rw [Lp.norm_def]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_eq_of_le ?_ le)
        rw [← device.eLpNorm_volume held]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub B A, f_eq] with x split at_x
        rw [split, Pi.sub_apply, at_x]
      have one := close e.fst test.pair.fst test.memLp.coeFn_toLp ?_ value
      on_goal 1 => have two := close e.snd test.pair.snd test.memLp_gradient.coeFn_toLp ?_ slope
      · have parts (A : device.SoluteField) : ‖A‖ ≤ ‖A.fst‖ + ‖A.snd‖ := by
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [WithLp.prod_norm_sq_eq_of_L2]
          nlinarith [norm_nonneg A.fst, norm_nonneg A.snd]
        refine (parts _).trans_lt ((add_le_add one two).trans_lt ?_)
        linarith
      · filter_upwards [ae_mono within (Lp.coeFn_sub W.snd test'.pair.snd),
          mem_levelFields.mp level, test.gradient_mouth apart, test'.gradient_mouth apart,
          ae_mono within test'.memLp_gradient.coeFn_toLp] with x split none flat flat' slope
        have slope : test'.pair.snd x = _ := slope
        have split : e.snd x = _ := split
        rw [split, Pi.sub_apply, none, flat, slope, flat', sub_zero, sub_zero]
      · have held := ae_mono within (Lp.coeFn_sub W.fst test'.pair.fst)
        have own := ae_mono within test'.memLp.coeFn_toLp
        refine device.reservoirs.ae_measure fun j j_mem => ?_
        have split : e.fst (device.reservoirs.mouth j) = _ :=
          device.reservoirs.of_ae_measure held j_mem
        have own : test'.pair.fst (device.reservoirs.mouth j) = _ :=
          device.reservoirs.of_ae_measure own j_mem
        obtain ⟨i, onto, mem⟩ := (apart.2 j j_mem).1
        have zero := (eventually_nhdsSet_iff_forall.mp (at_port i) _ mem).self_of_nhds
        rw [split, Pi.sub_apply, own, (eq_at_mouth apart near j_mem).eq_of_nhds, zero]
        simp
    convert size
    exact levels.symm
  · have held : ∀ j ∈ device.reservoirs.held, |W.fst (device.reservoirs.mouth j)| ≤ M :=
      fun j j_mem => device.reservoirs.of_ae_measure (ae_mono within W_le) j_mem
    have ψ_le := ψ_le M M_nonneg held
    have e_le : ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, |e.fst x| ≤ M + K * M := by
      filter_upwards [ae_mono device.restrict_le_volume W_le, ae_mono device.restrict_le_volume
        (Lp.coeFn_sub W.fst test'.pair.fst), ae_mono device.restrict_le_volume
          test'.memLp.coeFn_toLp] with x le split own
      have own : test'.pair.fst x = ψ x := own
      have split : e.fst x = _ := split
      rw [split, Pi.sub_apply, own]
      exact (abs_sub _ _).trans (add_le_add le (ψ_le x))
    have φ_le := no_larger _ (by positivity) e_le x
    simp only [Pi.add_apply, one_smul]
    linarith [abs_add_le (φ x) (ψ x), ψ_le x]

/-- **So it is a difference of concentrations.** -/
theorem IsTight.mem_differences (tight : device.IsTight) (apart : device.reservoirs.AreApart)
    {W : device.SoluteField} (none : ∀ Q, ∀ test : device.IsTestFlux Q, ⟪test.pair, W⟫ = 0)
    (level : W ∈ device.levelFields) : W ∈ device.differences := by
  obtain ⟨_, -, fields⟩ := tight.exists_near apart
  refine Metric.mem_closure_iff.mpr fun ε ε_pos => ?_
  obtain ⟨φ, test, near, -⟩ := fields none level ε_pos
  refine ⟨test.pair, ⟨φ, test, test.memLp.coeFn_toLp, test.memLp_gradient.coeFn_toLp⟩, ?_⟩
  rwa [dist_comm, dist_eq_norm]

/-! ### Fluxes near a balance -/

variable (device) in
/-- **A field without its slope in the reservoirs.** -/
noncomputable def still (W : device.SoluteField) : device.SoluteField :=
  WithLp.toLp 2 (W.fst, (((Lp.memLp W.snd).indicator
    device.open_Ω.measurableSet.nullMeasurableSet).toLp : Lp ℝ³ 2 device.volume))

/-- Its slope is zero there, and that of the field elsewhere. -/
theorem still_snd (W : device.SoluteField) :
    (device.still W).snd =ᵐ[device.volume] device.Ω.indicator W.snd :=
  ((Lp.memLp W.snd).indicator device.open_Ω.measurableSet.nullMeasurableSet).coeFn_toLp

/-- What has no slope in the reservoirs does not see what another field has there. -/
theorem inner_still {E : device.SoluteField}
    (level : E ∈ device.levelFields) (W : device.SoluteField) :
    ⟪E, device.still W⟫ = ⟪E, W⟫ := by
  change ⟪E.fst, W.fst⟫ + ⟪E.snd, (device.still W).snd⟫ = ⟪E.fst, W.fst⟫ + ⟪E.snd, W.snd⟫
  rw [L2.inner_def, L2.inner_def (𝕜 := ℝ) E.snd]
  refine congrArg _ (integral_congr_ae ?_)
  have cut : ∀ᵐ x ∂device.volume, x ∈ device.Ω ∨ E.snd x = 0 :=
    ae_add_measure_iff.mpr ⟨(ae_restrict_mem device.open_Ω.measurableSet).mono fun _ => .inl,
      (mem_levelFields.mp level).mono fun _ => .inr⟩
  filter_upwards [still_snd W, cut] with x same place
  rw [same]
  rcases place with x_mem | none
  · rw [indicator_of_mem x_mem]
  · rw [none, inner_zero_left, inner_zero_left]

/-- **A flux that balances is near a test flux**, with its drain, in a tight device. -/
theorem IsTight.exists_flux_near (tight : device.IsTight) (apart : device.reservoirs.AreApart)
    {E : device.SoluteField} (level : E ∈ device.levelFields)
    (balance : ∀ w ∈ device.differences, ⟪E, w⟫ = 0) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ (Q : ℝ³ → ℝ³) (test : device.IsTestFlux Q), ‖test.pair - E‖ < ε := by
  have within : device.reservoirs.measure ≤ device.volume := Measure.le_add_left le_rfl
  let pairs : Submodule ℝ device.SoluteField :=
    { carrier := {F | ∃ (Q : ℝ³ → ℝ³) (test : device.IsTestFlux Q), test.pair = F}
      add_mem' := by
        rintro _ _ ⟨Q, test, rfl⟩ ⟨Q', test', rfl⟩
        exact ⟨_, (test.const_smul 1).add (test'.const_smul 1), by
          rw [test.pair_combine test', one_smul, one_smul]⟩
      zero_mem' := ⟨_, (IsTestFlux.zero.const_smul 0).add (IsTestFlux.zero.const_smul 0), by
        rw [IsTestFlux.zero.pair_combine .zero, zero_smul, add_zero]⟩
      smul_mem' := by
        rintro a _ ⟨Q, test, rfl⟩
        exact ⟨_, (test.const_smul a).add (test.const_smul 0), by
          rw [test.pair_combine test, zero_smul, add_zero]⟩ }
  have E_mem : E ∈ pairs.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun W W_mem => ?_
    rw [real_inner_comm, ← inner_still level]
    refine balance _ (tight.mem_differences apart (fun Q test => ?_) ?_)
    · have flat : test.pair ∈ device.levelFields := by
        refine mem_levelFields.mpr ?_
        filter_upwards [ae_mono within test.memLp_inside.coeFn_toLp, device.ae_reservoirs_notMem]
          with x same x_notMem
        exact same.trans (indicator_of_notMem x_notMem _)
      rw [inner_still flat]
      exact (Submodule.mem_orthogonal _ _).mp W_mem _ ⟨Q, test, rfl⟩
    · refine mem_levelFields.mpr ?_
      filter_upwards [ae_mono within (still_snd W), device.ae_reservoirs_notMem]
        with x same x_notMem
      exact same.trans (indicator_of_notMem x_notMem _)
  obtain ⟨_, ⟨Q, test, rfl⟩, near⟩ := Metric.mem_closure_iff.mp E_mem ε ε_pos
  exact ⟨Q, test, by rwa [← dist_eq_norm, dist_comm]⟩

end MicroSimulator.Device
