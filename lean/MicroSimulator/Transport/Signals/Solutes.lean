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
  at_port i := by
    filter_upwards [test.at_port i, test'.at_port i] with x first second
    simp only [Pi.add_apply, Pi.smul_apply, first, second]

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
  refine ⟨a • φ + b • ψ, test.combine test' a b, ?_, ?_⟩
  · filter_upwards [value, value', Lp.coeFn_add (a • c.fst) (b • c'.fst), Lp.coeFn_smul a c.fst,
      Lp.coeFn_smul b c'.fst] with x h₁ h₂ h₃ h₄ h₅
    refine h₃.trans ?_
    simp only [Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂]
  · filter_upwards [slope, slope', Lp.coeFn_add (a • c.snd) (b • c'.snd), Lp.coeFn_smul a c.snd,
      Lp.coeFn_smul b c'.snd] with x h₁ h₂ h₃ h₄ h₅
    refine h₃.trans ?_
    simp only [Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂]
    have first := test.smooth.differentiable (by simp) x
    have second := test'.smooth.differentiable (by simp) x
    unfold gradient
    rw [fderiv_add (first.const_smul a) (second.const_smul b), fderiv_const_smul first,
      fderiv_const_smul second, map_add, map_smul, map_smul]

variable (device) in
/-- **The differences of concentrations** that stand at the same levels: those that are zero in the
ports. -/
def differences : Submodule ℝ device.SoluteField where
  carrier := device.solutes 0
  add_mem' {c c'} c_mem c'_mem := by
    have := combine_mem c_mem c'_mem 1 1
    simpa using this
  zero_mem' := by
    refine subset_closure ⟨0, ⟨contDiff_const, .zero, fun i => .of_forall fun _ => rfl⟩,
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
theorem denseRange_value : DenseRange device.value := by
  have trivial : (LinearMap.range device.value.toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun f f_mem => ?_
    refine (Lp.eq_zero_iff_ae_eq_zero).mpr ((ae_restrict_iff' device.open_Ω.measurableSet).mpr ?_)
    refine device.open_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp f).locallyIntegrable one_le_two)) fun φ smooth compact inside => ?_
    have test : device.IsTestSolute 0 φ := by
      refine ⟨smooth, compact, fun i => ?_⟩
      have apart : device.port i ⊆ (tsupport φ)ᶜ := fun x x_mem x_in =>
        (disjoint_interior_frontier (s := device.Ω)).ne_of_mem
          (device.open_Ω.interior_eq.symm ▸ inside x_in) (device.port_subset i x_mem) rfl
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhdsSet.mpr apart] with x x_out
      exact image_eq_zero_of_notMem_tsupport x_out
    have zero : ⟪device.value ⟨test.pair, test.pair_mem⟩, f⟫ = 0 :=
      (Submodule.mem_orthogonal _ f).mp f_mem _ ⟨_, rfl⟩
    have whole : ∫ x, φ x • f x = ∫ x in device.Ω, φ x • f x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x x_out => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun x_in => x_out (inside x_in), zero_smul]
    rw [whole, ← zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [test.memLp.coeFn_toLp] with x value
    exact (mul_comm _ _).trans (congrArg (f x * ·) value.symm)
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
  refine ⟨bump, ⟨bump.contDiff, bump.hasCompactSupport, isEmptyElim⟩, fun x x_mem => ?_⟩
  have near : x ∈ Metric.ball 0 (max R 1) :=
    Metric.ball_subset_ball (le_max_left _ _) (inside x_mem)
  have one := bump.eventuallyEq_one_of_mem_ball near
  refine ⟨one.self_of_nhds, ?_⟩
  rw [one.gradient_eq]
  exact gradient_const x 1

end Device

end MicroSimulator
