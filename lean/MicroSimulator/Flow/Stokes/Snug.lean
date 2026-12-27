module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule /- closures and complements -/
public import MicroSimulator.Flow.Steady.InFluid /- integral_inner_gradient -/
public import MicroSimulator.Flow.Stokes.Smoothed /- Smoothed, imbalance -/
public import MicroSimulator.Flow.Stokes.WeakFlow /- IsWeakFlow -/

/-!
# Smooth fields come near every weak flow

A flow in a device with sharp edges is known by its weak law alone, `Device.IsWeakFlow`. The motions
that a device admits are the limits of test velocities, so a test velocity comes near the flow. This
module proves that a smooth stress and a smooth pressure do too, `IsWeakFlow.exists_smoothed`, so
that what `Smoothed` asks for exists.

It needs one property of the device. A motion can be said to cling to the walls in two ways. It may
be a limit of test velocities. Or it may do no work against any test stress and any test pressure,
which says that its gradient is its own, that it is not compressed, and that it vanishes at the
walls, all in the sense of integrals, `Device.ClingsWeakly`. A device is *snug* if the second
implies the first, `Device.IsSnug`. A wall without thickness would break this, since fluid on
its two sides could move apart while no integral over the device tells that there is a wall between.

The proof is by projection. Consider the pairs of the force `∇q - div S` that a stress and a
pressure exert and the stress `S` itself. What is orthogonal to all such pairs clings weakly to the
walls. In a snug device it is a motion that the device admits, and the weak law says that the force
and the gradient of the flow do no work on that. So the pair of the flow is orthogonal to everything
that is orthogonal to the smooth pairs, and hence a limit of them.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3}

variable (device) in
/-- **A motion clings weakly to the walls**: its gradient is its own, it is not compressed, and it
vanishes at the walls, as far as integrals against smooth fields tell. -/
structure ClingsWeakly (axis : σ → Fin 3) (W : device.VelocityField) : Prop where
  /-- the gradient is that of the velocity -/
  gradient : ∀ S, device.IsTestStress axis S →
    ∫ x in device.Ω, ⟪S x, W.snd x⟫ + ⟪stressDiv S x, W.fst x⟫ = 0
  /-- as much fluid leaves every place as enters it -/
  passes : device.Passes W.fst

variable (device) in
/-- **A snug device**: every motion that clings weakly to its walls is a limit of test
velocities. -/
def IsSnug (axis : σ → Fin 3) : Prop :=
  ∀ W, device.ClingsWeakly axis W → ∃ W' ∈ device.clinging,
    W'.fst =ᵐ[MeasureTheory.volume.restrict device.Ω] W.fst ∧
      W'.snd =ᵐ[MeasureTheory.volume.restrict device.Ω] W.snd

/-! ### Test stresses -/

namespace IsTestStress

variable {S S' : ℝ³ → VelocityGradient}

/-- Test stresses add. -/
theorem add (test : device.IsTestStress axis S) (test' : device.IsTestStress axis S') :
    device.IsTestStress axis (S + S') where
  smooth := test.smooth.add test'.smooth
  compact := test.compact.add test'.compact
  free i x x_mem := by
    filter_upwards [test.free i x x_mem, test'.free i x x_mem] with y zero zero'
    simp [zero, zero']

/-- So do their multiples. -/
theorem const_smul (test : device.IsTestStress axis S) (a : ℝ) :
    device.IsTestStress axis (a • S) where
  smooth := test.smooth.const_smul a
  compact := test.compact.smul_left (f := fun _ => a)
  free i x x_mem := by
    filter_upwards [test.free i x x_mem] with y zero
    simp [zero]

/-- The divergence of a stress is continuous. -/
theorem continuous_stressDiv (test : device.IsTestStress axis S) : Continuous (stressDiv S) := by
  unfold stressDiv
  refine continuous_finsetSum _ fun j _ => (PiLp.continuous_apply 2 _ j).comp ?_
  exact (test.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- It vanishes far away. -/
theorem compact_stressDiv (test : device.IsTestStress axis S) :
    HasCompactSupport (stressDiv S) :=
  (test.compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ³ →L[ℝ] VelocityGradient =>
    ∑ j, L (EuclideanSpace.single j 1) j) (by simp)

/-- The divergences of stresses add. -/
theorem stressDiv_add (test : device.IsTestStress axis S) (test' : device.IsTestStress axis S')
    (x : ℝ³) : stressDiv (S + S') x = stressDiv S x + stressDiv S' x := by
  unfold stressDiv
  rw [fderiv_add (test.smooth.differentiable (by simp) x)
    (test'.smooth.differentiable (by simp) x), ← Finset.sum_add_distrib]
  rfl

/-- The divergence of a multiple. -/
theorem stressDiv_const_smul (test : device.IsTestStress axis S) (a : ℝ) (x : ℝ³) :
    stressDiv (a • S) x = a • stressDiv S x := by
  unfold stressDiv
  rw [fderiv_const_smul (test.smooth.differentiable (by simp) x), Finset.smul_sum]
  rfl

end IsTestStress

/-! ### The forces of smooth stresses and pressures -/

variable (device) in
/-- **The pairs of a force and the stress that exerts it**, for smooth stresses and for smooth
pressures that are zero in all ports but those of `T`. -/
noncomputable def smoothForces (axis : σ → Fin 3) (T : Set σ) :
    Submodule ℝ device.VelocityField where
  carrier := {E | ∃ S q P, device.IsTestStress axis S ∧ ((∀ i ∉ T, P i = 0) ∧
    device.untied.IsTestSolute P q) ∧
    E.fst =ᵐ[device.volume] device.Ω.indicator (fun x => ∇ q x - stressDiv S x) ∧
      E.snd =ᵐ[device.volume] device.Ω.indicator S}
  zero_mem' := by
    refine ⟨0, 0, 0, ⟨contDiff_const, .zero, by simp⟩,
      ⟨fun _ _ => rfl, contDiff_const, .zero, 0, by simp⟩, ?_, ?_⟩
    · refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => ?_)
      have flat : ∇ (0 : ℝ³ → ℝ) x = 0 := gradient_const x 0
      have none : stressDiv 0 x = 0 := by simp [stressDiv]
      by_cases x_mem : x ∈ device.Ω
      · rw [indicator_of_mem x_mem, flat, none, sub_zero]
        rfl
      · rw [indicator_of_notMem x_mem]
        rfl
    · exact (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => by simp)
  add_mem' := by
    rintro E E' ⟨S, q, P, stress, ⟨off, solute⟩, first, second⟩
      ⟨S', q', P', stress', ⟨off', solute'⟩, first', second'⟩
    have whole := solute.combine solute' 1 1
    simp only [one_smul] at whole
    refine ⟨S + S', q + q', P + P', stress.add stress',
      ⟨fun i i_mem => by simp [off i i_mem, off' i i_mem], whole⟩, ?_, ?_⟩
    · filter_upwards [first, first', Lp.coeFn_add E.fst E'.fst] with x same same' sum
      refine sum.trans ?_
      rw [Pi.add_apply, same, same']
      by_cases x_mem : x ∈ device.Ω
      · have rise : ∇ (q + q') x = ∇ q x + ∇ q' x := by
          simp only [gradient, fderiv_add (solute.smooth.differentiable (by simp) x)
            (solute'.smooth.differentiable (by simp) x), map_add]
        simp only [indicator_of_mem x_mem, rise, stress.stressDiv_add stress']
        abel
      · simp [x_mem]
    · filter_upwards [second, second', Lp.coeFn_add E.snd E'.snd] with x same same' sum
      refine sum.trans ?_
      rw [Pi.add_apply, same, same', indicator_add']
      rfl
  smul_mem' := by
    rintro a E ⟨S, q, P, stress, ⟨off, solute⟩, first, second⟩
    have whole := solute.combine solute a 0
    simp only [zero_smul, add_zero] at whole
    refine ⟨a • S, a • q, a • P, stress.const_smul a,
      ⟨fun i i_mem => by simp [off i i_mem], whole⟩, ?_, ?_⟩
    · filter_upwards [first, Lp.coeFn_smul a E.fst] with x same scaled
      refine scaled.trans ?_
      rw [Pi.smul_apply, same]
      by_cases x_mem : x ∈ device.Ω
      · have rise : ∇ (a • q) x = a • ∇ q x := by
          simp only [gradient, fderiv_const_smul (solute.smooth.differentiable (by simp) x),
            map_smul]
        simp only [indicator_of_mem x_mem, rise, stress.stressDiv_const_smul, smul_sub]
      · simp [x_mem]
    · filter_upwards [second, Lp.coeFn_smul a E.snd] with x same scaled
      refine scaled.trans ?_
      rw [Pi.smul_apply, same]
      exact (indicator_const_smul_apply device.Ω a S x).symm

/-- A force that is nothing outside the fluid does its work there. -/
theorem inner_eq_setIntegral {E W : device.VelocityField} {f : ℝ³ → ℝ³} {S : ℝ³ → VelocityGradient}
    (first : E.fst =ᵐ[device.volume] device.Ω.indicator f)
    (second : E.snd =ᵐ[device.volume] device.Ω.indicator S) :
    ⟪E, W⟫ = ∫ x in device.Ω, ⟪f x, W.fst x⟫ + ⟪S x, W.snd x⟫ := by
  have one := L2.integrable_inner (𝕜 := ℝ) E.fst W.fst
  have two := L2.integrable_inner (𝕜 := ℝ) E.snd W.snd
  change ⟪E.fst, W.fst⟫ + ⟪E.snd, W.snd⟫ = _
  rw [L2.inner_def, L2.inner_def, ← integral_add one two]
  have same : (fun x => ⟪E.fst x, W.fst x⟫ + ⟪E.snd x, W.snd x⟫) =ᵐ[device.volume]
      device.Ω.indicator fun x => ⟪f x, W.fst x⟫ + ⟪S x, W.snd x⟫ := by
    filter_upwards [first, second] with x x_eq x_eq'
    rw [x_eq, x_eq']
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]
  rw [integral_congr_ae same,
    device.integral_volume fun x x_notMem => indicator_of_notMem x_notMem _]
  exact setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => indicator_of_mem x_mem _

/-- The part of a square that lies in the fluid is no more than the whole. -/
theorem setIntegral_norm_sq_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E : Lp F 2 device.volume) : ∫ x in device.Ω, ‖E x‖ ^ 2 ≤ ‖E‖ ^ 2 := by
  have square := L2.integrable_inner (𝕜 := ℝ) E E
  simp only [real_inner_self_eq_norm_sq] at square
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← device.restrict_volume]
  simp only [real_inner_self_eq_norm_sq]
  exact setIntegral_le_integral square (.of_forall fun x => sq_nonneg _)

/-- The slope of a motion is no larger than the motion. -/
theorem norm_slope_le (U : device.VelocityField) : ‖U.snd‖ ≤ ‖U‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- What is bounded by two small fields at each place is small. -/
private theorem setIntegral_sq_le_of_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A B : Lp F 2 device.volume) {h : ℝ³ → F} {c r : ℝ} (A_le : ‖A‖ ≤ r)
    (B_le : ‖B‖ ≤ r) (le : ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω,
      ‖h x‖ ≤ ‖A x‖ + c * ‖B x‖) :
    ∫ x in device.Ω, ‖h x‖ ^ 2 ≤ 2 * (1 + c ^ 2) * r ^ 2 := by
  have square (E : Lp F 2 device.volume) : IntegrableOn (fun x => ‖E x‖ ^ 2) device.Ω := by
    have whole := L2.integrable_inner (𝕜 := ℝ) E E
    simp only [real_inner_self_eq_norm_sq] at whole
    rw [IntegrableOn, ← device.restrict_volume]
    exact whole.restrict
  have one := (square A).const_mul 2
  have two := (square B).const_mul (2 * c ^ 2)
  refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) (one.add two)
    (le.mono fun x x_le => ?_)).trans ?_
  · have whole := pow_le_pow_left₀ (norm_nonneg _) x_le 2
    change ‖h x‖ ^ 2 ≤ 2 * ‖A x‖ ^ 2 + 2 * c ^ 2 * ‖B x‖ ^ 2
    nlinarith [sq_nonneg (‖A x‖ - c * ‖B x‖)]
  · rw [integral_add' one two, integral_const_mul, integral_const_mul]
    have first := (setIntegral_norm_sq_le A).trans (pow_le_pow_left₀ (norm_nonneg _) A_le 2)
    have second := (setIntegral_norm_sq_le B).trans (pow_le_pow_left₀ (norm_nonneg _) B_le 2)
    have scaled := mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ 2 * c ^ 2)
    linarith

/-- What does no work against smooth forces, with its gradient turned around, clings weakly to the
walls, and does no work against a pressure in the ports of `T`. -/
private theorem clingsWeakly_of_orthogonal {T : Set σ} {W : device.VelocityField}
    (orthogonal : W ∈ (device.smoothForces axis T)ᗮ) :
    device.ClingsWeakly axis (WithLp.toLp 2 (W.fst, -W.snd)) ∧
      ∀ q P, (∀ i ∉ T, P i = 0) → device.untied.IsTestSolute P q →
        ∫ x in device.Ω, ⟪∇ q x, W.fst x⟫ = 0 := by
  have none {S : ℝ³ → VelocityGradient} {q : ℝ³ → ℝ} {P : σ → ℝ}
      (stress : device.IsTestStress axis S) (off : ∀ i ∉ T, P i = 0)
      (solute : device.untied.IsTestSolute P q) :
      ∫ x in device.Ω, ⟪∇ q x - stressDiv S x, W.fst x⟫ + ⟪S x, W.snd x⟫ = 0 := by
    have rise : Continuous (∇ q) := (contDiff_gradient solute.smooth).continuous
    have rise_compact : HasCompactSupport (∇ q) :=
      (solute.compact.fderiv (𝕜 := ℝ)).comp_left
        (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (by simp)
    have first := IsTestVelocity.memLp_indicator (device := device)
      (f := fun x => ∇ q x - stressDiv S x) (rise.sub stress.continuous_stressDiv)
      (rise_compact.comp₂_left (m := fun a b => a - b) stress.compact_stressDiv (sub_zero 0))
    have second := IsTestVelocity.memLp_indicator (device := device) stress.smooth.continuous
      stress.compact
    let E : device.VelocityField := WithLp.toLp 2 (first.toLp, second.toLp)
    have E_mem : E ∈ device.smoothForces axis T :=
      ⟨S, q, P, stress, ⟨off, solute⟩, first.coeFn_toLp, second.coeFn_toLp⟩
    rw [← inner_eq_setIntegral (E := E) first.coeFn_toLp second.coeFn_toLp]
    exact (Submodule.mem_orthogonal _ _).mp orthogonal E E_mem
  have negated : ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, (-W.snd) x = -W.snd x := by
    rw [← device.restrict_volume]
    exact ae_restrict_of_ae (Lp.coeFn_neg W.snd)
  have pressed (q : ℝ³ → ℝ) (P : σ → ℝ) (off : ∀ i ∉ T, P i = 0)
      (solute : device.untied.IsTestSolute P q) : ∫ x in device.Ω, ⟪∇ q x, W.fst x⟫ = 0 := by
    have still : device.IsTestStress axis (0 : ℝ³ → VelocityGradient) :=
      ⟨contDiff_const, .zero, by simp⟩
    have work := none still off solute
    have flat (x : ℝ³) : stressDiv 0 x = 0 := by simp [stressDiv]
    simpa [flat] using work
  refine ⟨⟨?_, fun q solute =>
    (solute.integral_inner_gradient _).trans (pressed q 0 (fun _ _ => rfl) solute)⟩, pressed⟩
  · intro S stress
    have nothing : device.untied.IsTestSolute 0 (0 : ℝ³ → ℝ) :=
      ⟨contDiff_const, .zero, 0, by simp⟩
    have work := none stress (fun _ _ => rfl) nothing
    have flat (x : ℝ³) : ∇ (0 : ℝ³ → ℝ) x = 0 := gradient_const x 0
    rw [← neg_eq_zero, ← integral_neg]
    refine Eq.trans (integral_congr_ae ?_) work
    filter_upwards [negated] with x x_eq
    change -(⟪S x, (-W.snd) x⟫ + ⟪stressDiv S x, W.fst x⟫) = _
    rw [x_eq, inner_neg_right, flat, zero_sub, inner_neg_left]
    ring

/-- **Smooth fields come near a weak flow** in a snug device: a stress and a pressure that nearly
balance the forces, with a stress near the gradient, together with every test velocity that is near
the motion. The pressure stands at that of each port that holds one, and at some level in the ports
of `T`, which state a speed. -/
theorem IsWeakFlow.exists_smoothed [DecidableEq σ] {T : Finset σ} {P : σ → ℝ} {d : ℝ³ → ℝ}
    {s : ℝ³ → ℝ³} {U : device.VelocityField}
    (flow : device.IsWeakFlow T P d s U) (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (continuous_d : ContinuousOn d (closure device.Ω))
    (continuous_s : ContinuousOn s (closure device.Ω)) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ (S : ℝ³ → VelocityGradient) (π : ℝ³ → ℝ) (P' : σ → ℝ), device.IsTestStress axis S ∧
      device.untied.IsTestSolute P' π ∧ (∀ i ∉ T, P' i = P i) ∧ ∃ r > 0, ∀ {φ : ℝ³ → ℝ³}
        (test : device.IsTestVelocity φ), ‖U - test.toMotion‖ < r →
          ∫ x in device.Ω, ‖imbalance d s φ S π x‖ ^ 2 ≤ ε ∧
            ∫ x in device.Ω, ‖velocityGradient φ x - S x‖ ^ 2 ≤ ε := by
  have compact : IsCompact (closure device.Ω) := bounded.isCompact_closure
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  obtain ⟨ψ, stands, balance⟩ := flow.balance
  obtain ⟨D, D_le⟩ := compact.exists_bound_of_continuousOn continuous_d
  obtain ⟨B, B_le⟩ := compact.exists_bound_of_continuousOn continuous_s
  have rise : Continuous (∇ ψ) := (contDiff_gradient stands.smooth).continuous
  have rise_compact : HasCompactSupport (∇ ψ) :=
    (stands.compact.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (by simp)
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
  -- the pair of the flow: the force that its stress must exert, and its gradient
  let f (x : ℝ³) : ℝ³ := s x - d x • U.fst x - ∇ ψ x
  have within {F : Type} [NormedAddCommGroup F] {h : ℝ³ → F}
      (continuous : ContinuousOn h (closure device.Ω)) :
      AEStronglyMeasurable (device.Ω.indicator h) device.volume := by
    refine device.aestronglyMeasurable_volume ?_ fun x x_notMem => indicator_of_notMem x_notMem _
    exact ((continuous.mono subset_closure).aestronglyMeasurable measurable).congr
      ((ae_restrict_mem measurable).mono fun x x_mem => (indicator_of_mem x_mem h).symm)
  have push : MemLp (device.Ω.indicator s) 2 device.volume :=
    .of_bound (within continuous_s) (max B 0) (.of_forall fun x => by
      by_cases x_mem : x ∈ device.Ω
      · rw [indicator_of_mem x_mem]
        exact (B_le x (subset_closure x_mem)).trans (le_max_left _ _)
      · simp [x_mem])
  have slowed : MemLp (fun x => device.Ω.indicator d x • U.fst x) 2 device.volume := by
    refine ((Lp.memLp U.fst).const_smul (max D 0)).mono
      ((within continuous_d).smul (Lp.aestronglyMeasurable U.fst)) (.of_forall fun x => ?_)
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_max_right D 0)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases x_mem : x ∈ device.Ω
    · rw [indicator_of_mem x_mem]
      exact (D_le x (subset_closure x_mem)).trans (le_max_left _ _)
    · simp [x_mem]
  have f_mem : MemLp (device.Ω.indicator f) 2 device.volume := by
    refine ((push.sub slowed).sub (IsTestVelocity.memLp_indicator (device := device) rise
      rise_compact)).ae_eq (.of_forall fun x => ?_)
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem, f]
  have G_mem : MemLp (device.Ω.indicator U.snd) 2 device.volume :=
    (Lp.memLp U.snd).indicator measurable.nullMeasurableSet
  let M : device.VelocityField := WithLp.toLp 2 (f_mem.toLp, G_mem.toLp)
  have near : M ∈ (device.smoothForces axis (T : Set σ)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun W W_mem => ?_
    obtain ⟨weakly, unpressed⟩ := clingsWeakly_of_orthogonal W_mem
    obtain ⟨V, V_mem, first, second⟩ := snug _ weakly
    have first' : V.fst =ᵐ[MeasureTheory.volume.restrict device.Ω] W.fst := first
    rw [real_inner_comm, inner_eq_setIntegral f_mem.coeFn_toLp G_mem.coeFn_toLp]
    have still := balance V V_mem fun i i_mem => by
      by_cases some : ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ
      · obtain ⟨χ, one⟩ := some
        rw [entering_of_mem_clinging one V_mem, neg_eq_zero,
          ← unpressed χ _ (fun k k_notMem => Pi.single_eq_of_ne
            (by rintro rfl; exact k_notMem i_mem) _) one]
        exact integral_congr_ae (first'.mono fun x x_eq => by simp only [x_eq])
      · -- without such a field nothing is said of the port
        have none : ¬(device.untied.solutes (Pi.single i 1)).Nonempty := fun ⟨q, q_mem⟩ => by
          obtain ⟨q', ⟨φ, test, -⟩⟩ := closure_nonempty_iff.mp ⟨q, q_mem⟩
          exact some ⟨φ, test⟩
        simp [entering, mark, none]
    rw [← neg_eq_zero, ← integral_neg]
    refine Eq.trans (integral_congr_ae ?_) still
    have negated : ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, (-W.snd) x = -W.snd x := by
      rw [← device.restrict_volume]
      exact ae_restrict_of_ae (Lp.coeFn_neg W.snd)
    filter_upwards [first, second, negated] with x x_eq x_eq' x_neg
    have x_eq' : V.snd x = -W.snd x := x_eq'.trans x_neg
    have x_eq : V.fst x = W.fst x := x_eq
    simp only [f, x_eq, x_eq', inner_neg_right, inner_sub_left, real_inner_smul_left]
    ring
  -- fields so near that the errors are small
  let r : ℝ := min ε (min 1 (ε / (2 * (1 + max D 0 ^ 2) + 4)))
  have r_pos : 0 < r := by positivity
  have r_small (c : ℝ) (c_le : c ≤ 2 * (1 + max D 0 ^ 2) + 4) : c * r ^ 2 ≤ ε := by
    have small : (2 * (1 + max D 0 ^ 2) + 4) * r ≤ ε := by
      refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans_eq ?_
      field_simp
    have one : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have square : r ^ 2 ≤ r := by nlinarith
    exact (mul_le_mul_of_nonneg_right c_le (sq_nonneg r)).trans
      ((mul_le_mul_of_nonneg_left square (by positivity)).trans small)
  obtain ⟨E, ⟨S, q, Q, stress, ⟨off, solute⟩, first, second⟩, E_near⟩ :=
    Metric.mem_closure_iff.mp near r r_pos
  rw [dist_eq_norm] at E_near
  have pressure : device.untied.IsTestSolute (P + Q) (ψ + q) := by
    have whole := stands.combine solute 1 1
    simpa only [one_smul] using whole
  refine ⟨S, ψ + q, P + Q, stress, pressure, fun i i_notMem => by simp [off i i_notMem], r, r_pos,
    fun {φ} test U_near => ⟨?_, ?_⟩⟩
  all_goals
    have restricted {p : ℝ³ → Prop} (holds : ∀ᵐ x ∂device.volume, p x) :
        ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, p x := by
      rw [← device.restrict_volume]
      exact ae_restrict_of_ae holds
  · refine (setIntegral_sq_le_of_add (M - E).fst (U - test.toMotion).fst (c := max D 0)
      ((norm_pace_le _).trans E_near.le) ((norm_pace_le _).trans U_near.le) ?_).trans
        (r_small _ (by linarith))
    filter_upwards [ae_restrict_mem measurable, restricted (Lp.coeFn_sub M.fst E.fst),
      restricted (Lp.coeFn_sub U.fst test.toMotion.fst), restricted f_mem.coeFn_toLp,
      restricted first, restricted test.coeFn_fst] with x x_mem x₁ x₂ x₃ x₄ x₅
    have x₁ : (M - E).fst x = f x - (∇ q x - stressDiv S x) := by
      refine x₁.trans ?_
      rw [Pi.sub_apply, x₄, indicator_of_mem x_mem]
      exact congrArg (· - _) (x₃.trans (indicator_of_mem x_mem _))
    have x₂ : (U - test.toMotion).fst x = U.fst x - φ x := by
      refine x₂.trans ?_
      rw [Pi.sub_apply, x₅, indicator_of_mem x_mem]
    have rise_add : ∇ (ψ + q) x = ∇ ψ x + ∇ q x := by
      simp only [gradient, fderiv_add (stands.smooth.differentiable (by simp) x)
        (solute.smooth.differentiable (by simp) x), map_add]
    have split : imbalance d s φ S (ψ + q) x =
        -((M - E).fst x + d x • (U - test.toMotion).fst x) := by
      rw [x₁, x₂, imbalance, rise_add]
      simp only [f, smul_sub]
      abel
    rw [split, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((D_le x (subset_closure x_mem)).trans (le_max_left _ _))
      (norm_nonneg _)
  · refine (setIntegral_sq_le_of_add (M - E).snd (U - test.toMotion).snd (c := 1)
      ((norm_slope_le _).trans E_near.le) ((norm_slope_le _).trans U_near.le) ?_).trans
        (r_small _ (by nlinarith [sq_nonneg (max D 0)]))
    filter_upwards [ae_restrict_mem measurable, restricted (Lp.coeFn_sub M.snd E.snd),
      restricted (Lp.coeFn_sub U.snd test.toMotion.snd), restricted G_mem.coeFn_toLp,
      restricted second, restricted test.coeFn_snd] with x x_mem x₁ x₂ x₃ x₄ x₅
    have x₁ : (M - E).snd x = U.snd x - S x := by
      refine x₁.trans ?_
      rw [Pi.sub_apply, x₄, indicator_of_mem x_mem]
      exact congrArg (· - _) (x₃.trans (indicator_of_mem x_mem _))
    have x₂ : (U - test.toMotion).snd x = U.snd x - velocityGradient φ x := by
      refine x₂.trans ?_
      rw [Pi.sub_apply, x₅, indicator_of_mem x_mem]
    have split : velocityGradient φ x - S x = (M - E).snd x - (U - test.toMotion).snd x := by
      rw [x₁, x₂]
      abel
    rw [split, one_mul]
    exact norm_sub_le _ _

end MicroSimulator.Device
