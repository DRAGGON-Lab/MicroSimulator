module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- a smooth cutoff -/
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct /- balls of space -/
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff /- zero against tests -/
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule /- orthogonal complements -/
public import Mathlib.MeasureTheory.Measure.SeparableMeasure /- countably many are near all -/
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator /- compact support -/
public import MicroSimulator.Device.Fields /- SoluteField, solutes -/

/-!
# The concentrations of a device

`Device.solutes level` holds the concentrations with a gradient that stand at their levels in the
ports. The differences of two such concentrations are those that are zero in the ports. They form a
closed linear space, `Device.differences`, and the equation of a signal is tested with them. Every
square-integrable field is a limit of them, `Device.denseRange_value`, so two states that no test
tells apart are the same.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ}

/-- The gradient of a smooth field is smooth. -/
theorem contDiff_gradient {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (∇ φ) :=
  (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearEquiv.contDiff.comp
    (smooth.fderiv_right (by simp))

namespace Device.IsTestSolute

variable {level level' : σ → ℝ} {φ ψ : ℝ³ → ℝ}

/-- A test field is square-integrable. -/
theorem memLp (test : device.IsTestSolute level φ) : MemLp φ 2 device.volume :=
  test.smooth.continuous.memLp_of_hasCompactSupport test.compact

/-- So is its gradient. -/
theorem memLp_gradient (test : device.IsTestSolute level φ) : MemLp (∇ φ) 2 device.volume := by
  refine (contDiff_gradient test.smooth).continuous.memLp_of_hasCompactSupport ?_
  exact (test.compact.fderiv (𝕜 := ℝ)).comp_left
    (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _)

/-- **A test field with its gradient.** -/
noncomputable def pair (test : device.IsTestSolute level φ) : device.SoluteField :=
  WithLp.toLp 2 (test.memLp.toLp, test.memLp_gradient.toLp)

/-- It is one of the concentrations. -/
theorem pair_mem (test : device.IsTestSolute level φ) : test.pair ∈ device.solutes level :=
  subset_closure ⟨φ, test, test.memLp.coeFn_toLp, test.memLp_gradient.coeFn_toLp⟩

/-- **Combinations of test fields** are test fields. -/
theorem combine (test : device.IsTestSolute level φ) (test' : device.IsTestSolute level' ψ)
    (a b : ℝ) : device.IsTestSolute (a • level + b • level') (a • φ + b • ψ) where
  smooth := (contDiff_const.smul test.smooth).add (contDiff_const.smul test'.smooth)
  compact := (test.compact.smul_left (f := fun _ => a)).add
    (test'.compact.smul_left (f := fun _ => b))
  at_port := by
    obtain ⟨ρ, at_port⟩ := test.at_port
    obtain ⟨ρ', at_port'⟩ := test'.at_port
    refine ⟨a • ρ + b • ρ', fun i => ?_⟩
    filter_upwards [at_port i, at_port' i] with x first second
    simp only [Pi.add_apply, Pi.smul_apply, first, second]
    cases device.reservoirs.behind i <;> rfl

/-- A pair of the values and the slopes of a test field is that of the field. -/
theorem eq_pair (test : device.IsTestSolute level φ) {c : device.SoluteField}
    (value : c.fst =ᵐ[device.volume] φ) (slope : c.snd =ᵐ[device.volume] ∇ φ) : c = test.pair :=
  (WithLp.equiv 2 _).injective (Prod.ext (Lp.ext (value.trans test.memLp.coeFn_toLp.symm))
    (Lp.ext (slope.trans test.memLp_gradient.coeFn_toLp.symm)))

/-- The pair of a combination is the combination of the pairs. -/
theorem pair_combine (test : device.IsTestSolute level φ) (test' : device.IsTestSolute level' ψ)
    (a b : ℝ) : (test.combine test' a b).pair = a • test.pair + b • test'.pair := by
  refine ((test.combine test' a b).eq_pair ?_ ?_).symm
  · filter_upwards [test.memLp.coeFn_toLp, test'.memLp.coeFn_toLp,
      Lp.coeFn_add (a • test.pair.fst) (b • test'.pair.fst), Lp.coeFn_smul a test.pair.fst,
      Lp.coeFn_smul b test'.pair.fst] with x h₁ h₂ h₃ h₄ h₅
    have h₁ : test.pair.fst x = φ x := h₁
    have h₂ : test'.pair.fst x = ψ x := h₂
    refine h₃.trans ?_
    simp only [Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂]
  · filter_upwards [test.memLp_gradient.coeFn_toLp, test'.memLp_gradient.coeFn_toLp,
      Lp.coeFn_add (a • test.pair.snd) (b • test'.pair.snd), Lp.coeFn_smul a test.pair.snd,
      Lp.coeFn_smul b test'.pair.snd] with x h₁ h₂ h₃ h₄ h₅
    have h₁ : test.pair.snd x = ∇ φ x := h₁
    have h₂ : test'.pair.snd x = ∇ ψ x := h₂
    refine h₃.trans ?_
    simp only [Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂]
    have first := test.smooth.differentiable (by simp) x
    have second := test'.smooth.differentiable (by simp) x
    unfold gradient
    rw [fderiv_add (first.const_smul a) (second.const_smul b), fderiv_const_smul first,
      fderiv_const_smul second, map_add, map_smul, map_smul]

/-- **A sum of multiples of test fields** is a test field, and its pair is the sum of theirs. -/
theorem exists_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) {stand : ι → σ → ℝ} {f : ι → ℝ³ → ℝ}
    (test : ∀ i, device.IsTestSolute (stand i) (f i)) :
    ∃ sum : device.IsTestSolute (∑ i ∈ s, a i • stand i) (∑ i ∈ s, a i • f i),
      sum.pair = ∑ i ∈ s, a i • (test i).pair := by
  classical
  have none : device.IsTestSolute 0 0 :=
    .of_const (c := 0) contDiff_const .zero fun _ => .of_forall fun _ => rfl
  refine Finset.induction_on s ⟨none, (none.eq_pair (c := 0) (Lp.coeFn_zero _ _ _) ?_).symm⟩
    fun i s i_notMem ⟨sum, same⟩ => ?_
  · refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => ?_)
    simp [gradient]
  · simp only [Finset.sum_insert i_notMem, ← same]
    have both := (test i).combine sum (a i) 1
    have pair := (test i).pair_combine sum (a i) 1
    simp only [one_smul] at both pair
    exact ⟨both, pair⟩

/-- A test field is bounded. -/
theorem exists_abs_le (test : device.IsTestSolute level φ) :
    ∃ B, ∀ᵐ x ∂device.volume, |test.pair.fst x| ≤ B := by
  obtain ⟨B, le⟩ := test.compact.exists_bound_of_continuous test.smooth.continuous
  refine ⟨B, ?_⟩
  filter_upwards [test.memLp.coeFn_toLp] with x same
  exact (congrArg abs same).trans_le (le x)

end Device.IsTestSolute

namespace Device

/-- **Combinations of concentrations** are concentrations. -/
theorem combine_mem {level level' : σ → ℝ} {c c' : device.SoluteField}
    (c_mem : c ∈ device.solutes level) (c'_mem : c' ∈ device.solutes level') (a b : ℝ) :
    a • c + b • c' ∈ device.solutes (a • level + b • level') := by
  have continuous : Continuous fun q : device.SoluteField × device.SoluteField =>
      a • q.1 + b • q.2 := by fun_prop
  refine map_mem_closure₂ (f := fun c c' => a • c + b • c') continuous c_mem c'_mem ?_
  rintro c ⟨φ, test, value, slope⟩ c' ⟨ψ, test', value', slope'⟩
  have same : a • c + b • c' = (test.combine test' a b).pair := by
    rw [test.pair_combine test', ← test.eq_pair value slope, ← test'.eq_pair value' slope']
  exact ⟨_, test.combine test' a b, same ▸ (test.combine test' a b).memLp.coeFn_toLp,
    same ▸ (test.combine test' a b).memLp_gradient.coeFn_toLp⟩

variable (device) in
/-- **The differences of concentrations** that stand at the same levels: those that are zero in the
ports. -/
def differences : Submodule ℝ device.SoluteField where
  carrier := device.solutes 0
  add_mem' {c c'} c_mem c'_mem := by
    have := combine_mem c_mem c'_mem 1 1
    simpa using this
  zero_mem' := by
    refine subset_closure ⟨0, .of_const contDiff_const .zero fun i => .of_forall fun _ => rfl,
      Lp.coeFn_zero _ _ _, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ³ 2 device.volume] with x zero
    refine zero.trans ?_
    exact (gradient_const x (0 : ℝ)).symm
  smul_mem' r c c_mem := by
    have := combine_mem c_mem c_mem r 0
    simpa using this

/-- They are closed. -/
instance : CompleteSpace device.differences :=
  (isClosed_closure : IsClosed (device.solutes 0)).completeSpace_coe

/-- Countably many of them are near all. -/
instance : TopologicalSpace.SeparableSpace device.differences := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have fields : SecondCountableTopology (Lp ℝ 2 device.volume) := inferInstance
  have slopes : SecondCountableTopology (Lp ℝ³ 2 device.volume) := inferInstance
  have both : SecondCountableTopology device.SoluteField := inferInstance
  exact inferInstance

/-- The difference of two concentrations is zero in a port where they stand at one level. -/
theorem sub_mem {level level' : σ → ℝ} {c c' : device.SoluteField}
    (c_mem : c ∈ device.solutes level) (c'_mem : c' ∈ device.solutes level') :
    c - c' ∈ device.solutes (level - level') := by
  have := combine_mem c_mem c'_mem 1 (-1)
  simpa [sub_eq_add_neg] using this

variable (device) in
/-- **The value of a difference**, without its gradient. -/
noncomputable def value : device.differences →L[ℝ] Lp ℝ 2 device.volume :=
  (WithLp.fstL 2 ℝ _ _).comp device.differences.subtypeL

/-- **Every square-integrable field is a limit of differences**, because a field that no test field
tells from zero is zero. -/
theorem denseRange_value (apart : device.reservoirs.AreApart) : DenseRange device.value := by
  have trivial : (LinearMap.range device.value.toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun f f_mem => ?_
    have orthogonal {φ : ℝ³ → ℝ} (test : device.IsTestSolute 0 φ) :
        ∫ x, φ x • f x ∂device.volume = 0 := by
      have zero : ⟪device.value ⟨test.pair, test.pair_mem⟩, f⟫ = 0 :=
        (Submodule.mem_orthogonal _ f).mp f_mem _ ⟨_, rfl⟩
      rw [← zero, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [test.memLp.coeFn_toLp] with x value
      exact (mul_comm _ _).trans (congrArg (f x * ·) value.symm)
    have f_integrable (φ : ℝ³ → ℝ) (test : device.IsTestSolute 0 φ) :
        Integrable (fun x => φ x • f x) device.volume := test.memLp.integrable_mul (Lp.memLp f)
    -- in the fluid it is zero, since there are test fields around every point
    have fluid : ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, f x = 0 := by
      refine (ae_restrict_iff' device.open_Ω.measurableSet).mpr ?_
      have locally_integrable := ((Lp.memLp f).locallyIntegrable one_le_two).mono_measure
        (Measure.le_add_right le_rfl : MeasureTheory.volume.restrict device.Ω ≤ device.volume)
      refine device.open_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (locallyIntegrableOn_of_locallyIntegrable_restrict locally_integrable)
          fun φ smooth compact inside => ?_
      have outside {x : ℝ³} (x_out : x ∉ device.Ω) : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun x_in => x_out (inside x_in)
      have beside (i : σ) : ∀ x ∈ device.port i, x ∉ device.Ω := fun x x_mem x_in =>
        (disjoint_interior_frontier (s := device.Ω)).ne_of_mem
          (device.open_Ω.interior_eq.symm ▸ x_in) (device.port_subset i x_mem) rfl
      have test : device.IsTestSolute 0 φ := by
        refine .of_const smooth compact fun i => ?_
        have apart : device.port i ⊆ (tsupport φ)ᶜ := fun x x_mem x_in =>
          beside i x x_mem (inside x_in)
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhdsSet.mpr apart] with x x_out
        exact image_eq_zero_of_notMem_tsupport x_out
      have whole : ∫ x, φ x • f x = ∫ x in device.Ω, φ x • f x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x x_out => by
          rw [outside x_out, zero_smul]).symm
      have held : ∫ x, φ x • f x ∂device.reservoirs.measure = 0 :=
        integral_eq_zero_of_ae (device.reservoirs.ae_measure fun j j_mem => by
          obtain ⟨i, mouth_mem⟩ := device.reservoirs.mouth_mem j j_mem
          change φ _ • f _ = 0
          rw [outside (beside i _ mouth_mem), zero_smul])
      have none := orthogonal test
      have integrable := integrable_add_measure.mp (f_integrable φ test)
      rwa [integral_add_measure integrable.1 integrable.2, held, add_zero, ← whole] at none
    -- in a reservoir it is zero, since there is a test field that is one there
    refine (Lp.eq_zero_iff_ae_eq_zero).mpr (ae_add_measure_iff.mpr ⟨fluid,
      device.reservoirs.ae_measure fun j j_mem => ?_⟩)
    obtain ⟨-, φ, smooth, compact, near⟩ := apart.2 j j_mem
    have test : device.IsTestSolute 0 φ := by
      refine ⟨smooth, compact, fun k => if k = j then 1 else 0, fun i => ?_⟩
      filter_upwards [near i] with x same
      rw [same]
      cases device.reservoirs.behind i <;> simp
    have value (k : ℕ) (k_mem : k ∈ device.reservoirs.held) :
        φ (device.reservoirs.mouth k) = if k = j then 1 else 0 := by
      obtain ⟨⟨i, behind, mouth_mem⟩, -⟩ := apart.2 k k_mem
      rw [(eventually_nhdsSet_iff_forall.mp (near i) _ mouth_mem).self_of_nhds, behind]
      simp
    have none := orthogonal test
    have integrable := integrable_add_measure.mp (f_integrable φ test)
    rw [integral_add_measure integrable.1 integrable.2, integral_eq_zero_of_ae
      (fluid.mono fun x zero => (congrArg (φ x • ·) zero).trans (smul_zero _)), zero_add,
      Reservoirs.integral_measure, Finset.sum_eq_single_of_mem j j_mem fun k k_mem ne => by
        rw [value k k_mem, ite_eq_right ne, zero_smul, mul_zero], value j j_mem] at none
    simpa [(device.reservoirs.size_pos j j_mem).ne'] using none
  have := Submodule.topologicalClosure_eq_top_iff.mpr trivial
  rw [Submodule.eq_top_iff'] at this
  exact fun f => this f

/-- A test field times a square-integrable field can be integrated. -/
theorem IsTestSolute.integrable_mul [IsFiniteMeasure device.volume]
    {φ : ℝ³ → ℝ} (test : device.IsTestSolute 0 φ) (f : Lp ℝ 2 device.volume) :
    Integrable (fun x => f x * φ x) device.volume := by
  obtain ⟨M, le⟩ := test.compact.exists_bound_of_continuous test.smooth.continuous
  exact (((Lp.memLp f).integrable one_le_two).mul_bdd (c := M)
    test.smooth.continuous.aestronglyMeasurable (.of_forall le))

/-- A test field that is one all over a bounded device without ports. -/
theorem exists_isTestSolute_one [IsEmpty σ] {device : Device σ}
    (bounded : Bornology.IsBounded device.Ω) :
    ∃ φ, device.IsTestSolute 0 φ ∧ ∀ x ∈ device.Ω, φ x = 1 ∧ ∇ φ x = 0 := by
  obtain ⟨R, inside⟩ := bounded.subset_ball 0
  let bump : ContDiffBump (0 : ℝ³) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  refine ⟨bump, .of_const bump.contDiff bump.hasCompactSupport isEmptyElim, fun x x_mem => ?_⟩
  have near : x ∈ Metric.ball 0 (max R 1) :=
    Metric.ball_subset_ball (le_max_left _ _) (inside x_mem)
  have one := bump.eventuallyEq_one_of_mem_ball near
  refine ⟨one.self_of_nhds, ?_⟩
  rw [one.gradient_eq]
  exact gradient_const x 1

end Device

end MicroSimulator
