module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule /- closures and complements -/
public import MicroSimulator.Flow.Shallow.WeakFlow /- IsShallowFlow -/
public import MicroSimulator.Flow.Stokes.Carriers /- IsApproached -/

/-!
# The pressure of a shallow flow

A shallow flow is known by a law against other flows, in which its pressure does no work and does
not appear. This module finds the pressure. What the cells push with, less what resists the fluid,
does no work on any flow that brings in nothing where a speed is stated. So it is orthogonal to
everything that is orthogonal to the slopes of the smooth pressures, and is a limit of these slopes,
`IsShallowFlow.exists_pressure`. The pressures stand at those of the ports that hold one.

This is where the device enters: test velocities have to come near every velocity that conserves
volume, `Device.IsApproached`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

variable (device) in
/-- **The slopes of smooth pressures** that are zero in all ports but those of `T`. -/
noncomputable def smoothSlopes (T : Set σ) : Submodule ℝ (Lp ℝ³ 2 device.volume) where
  carrier := {f | ∃ q P, (∀ i ∉ T, P i = 0) ∧ device.untied.IsTestSolute P q ∧
    f =ᵐ[device.volume] ∇ q}
  zero_mem' := ⟨0, 0, fun _ _ => rfl, ⟨contDiff_const, .zero, 0, by simp⟩,
    (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => (gradient_const x 0).symm)⟩
  add_mem' := by
    rintro f f' ⟨q, P, off, test, same⟩ ⟨q', P', off', test', same'⟩
    have whole := test.combine test' 1 1
    simp only [one_smul] at whole
    refine ⟨q + q', P + P', fun i i_mem => by simp [off i i_mem, off' i i_mem], whole, ?_⟩
    filter_upwards [same, same', Lp.coeFn_add f f'] with x x_eq x_eq' sum
    rw [sum, Pi.add_apply, x_eq, x_eq']
    simp only [gradient, fderiv_add (test.smooth.differentiable (by simp) x)
      (test'.smooth.differentiable (by simp) x), map_add]
  smul_mem' := by
    rintro a f ⟨q, P, off, test, same⟩
    have whole := test.combine test a 0
    simp only [zero_smul, add_zero] at whole
    refine ⟨a • q, a • P, fun i i_mem => by simp [off i i_mem], whole, ?_⟩
    filter_upwards [same, Lp.coeFn_smul a f] with x x_eq scaled
    rw [scaled, Pi.smul_apply, x_eq]
    simp only [gradient, fderiv_const_smul (test.smooth.differentiable (by simp) x), map_smul]

/-- **A smooth pressure whose slope is near the force** that a shallow flow leaves over: what the
cells push with, less what resists the fluid. It stands at the pressure of each port that holds one,
and at some level in the ports of `T`, which state a speed. -/
theorem IsShallowFlow.exists_pressure [DecidableEq σ] (approached : device.IsApproached)
    {T : Finset σ} {P : σ → ℝ} {r : ℝ³ → ℝ} {s : ℝ³ → ℝ³} {u f : Lp ℝ³ 2 device.volume}
    (flow : device.IsShallowFlow T P r s u)
    (left : ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, f x = s x - r x • u x) {κ : ℝ}
    (κ_pos : 0 < κ) : ∃ q P', device.untied.IsTestSolute P' q ∧ (∀ i ∉ T, P' i = P i) ∧
      ∃ e : Lp ℝ³ 2 device.volume, e =ᵐ[device.volume] ∇ q ∧ ‖device.inFluid f - e‖ < κ := by
  obtain ⟨ψ, stands, law⟩ := flow.balance
  let rise : Lp ℝ³ 2 device.volume := (stands.memLp_gradient (device := device.untied)).toLp
  have rise_eq : rise =ᵐ[device.volume] ∇ ψ := MemLp.coeFn_toLp _
  have near : device.inFluid f - rise ∈
      (device.smoothSlopes (T : Set σ)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun w w_mem => ?_
    have none {q : ℝ³ → ℝ} {P : σ → ℝ} (off : ∀ i ∉ T, P i = 0)
        (test : device.untied.IsTestSolute P q) : ∫ x, ⟪w x, ∇ q x⟫ ∂device.volume = 0 := by
      have own := (Submodule.mem_orthogonal' _ _).mp w_mem
        ((test.memLp_gradient (device := device.untied)).toLp)
        ⟨q, P, off, test, MemLp.coeFn_toLp _⟩
      rw [← own, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(test.memLp_gradient (device := device.untied)).coeFn_toLp] with x x_eq
      exact congrArg _ x_eq.symm
    have cut_mem : device.inFluid w ∈ device.boundedFlows.topologicalClosure := by
      refine (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
        (approached w fun q test => none (fun _ _ => rfl) test)
      rintro _ ⟨_, ⟨φ, test, rfl⟩, rfl⟩
      exact test.fst_mem_flow
    have still := law _ cut_mem (fun i i_mem => ?_)
      ((coeFn_inFluid w).mono fun x x_eq x_notMem => by
      rw [x_eq, indicator_of_notMem x_notMem])
    · have first : ⟪w, device.inFluid f⟫ = ∫ x in device.Ω, ⟪s x - r x • u x, w x⟫ := by
        rw [real_inner_comm, L2.inner_def, ← setIntegral_eq_integral_of_ae_compl_eq_zero
          (s := device.Ω) ((coeFn_inFluid f).mono fun x x_eq x_notMem => by
            rw [x_eq, indicator_of_notMem x_notMem, inner_zero_left]), device.restrict_volume]
        refine integral_congr_ae ?_
        filter_upwards [left, inFluid_ae_eq f] with x x_eq same
        rw [same, x_eq]
      have second : ⟪w, rise⟫ = ∫ x in device.Ω, ⟪∇ ψ x, w x⟫ := by
        rw [← stands.integral_inner_gradient w, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [rise_eq] with x x_eq
        rw [x_eq]
      have summable (g : Lp ℝ³ 2 device.volume) :
          IntegrableOn (fun x => ⟪g x, w x⟫) device.Ω := by
        rw [IntegrableOn, ← device.restrict_volume]
        exact (L2.integrable_inner g w).restrict
      have within {p : ℝ³ → Prop} (holds : ∀ᵐ x ∂device.volume, p x) :
          ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, p x := by
        rw [← device.restrict_volume]
        exact ae_restrict_of_ae holds
      have summable₁ : IntegrableOn (fun x => ⟪s x - r x • u x, w x⟫) device.Ω :=
        (summable f).congr (left.mono fun x x_eq => by simp only [x_eq])
      have summable₂ : IntegrableOn (fun x => ⟪∇ ψ x, w x⟫) device.Ω :=
        (summable rise).congr ((within rise_eq).mono fun x x_eq => by simp only [x_eq])
      rw [inner_sub_right, first, second, ← integral_sub summable₁ summable₂, ← neg_eq_zero,
        ← integral_neg, ← still]
      refine integral_congr_ae ?_
      filter_upwards [inFluid_ae_eq w] with x x_eq
      rw [x_eq, inner_sub_left, real_inner_smul_left]
      ring
    · by_cases some : (device.untied.solutes (Pi.single i 1)).Nonempty
      · obtain ⟨_, ⟨χ, one, -⟩⟩ := closure_nonempty_iff.mp some
        have own := none (fun k k_notMem => Pi.single_eq_of_ne
          (by rintro rfl; exact k_notMem i_mem) _) one
        rw [← one.inner_slope (device := device.untied), ← inFluid_slope one.pair_mem,
          ← inner_inFluid, real_inner_comm] at own
        change -⟪(device.mark i).snd, device.inFluid w⟫ = 0
        rw [inner_slope_eq (mark_mem some) one.pair_mem ⟨_, cut_mem⟩, own, neg_zero]
      · -- without such a field nothing is said of the port
        simp [entering, mark, some]
  obtain ⟨e, ⟨q, Q, off, test, same⟩, e_near⟩ := Metric.mem_closure_iff.mp near κ κ_pos
  have whole := stands.combine test 1 1
  simp only [one_smul] at whole
  refine ⟨ψ + q, P + Q, whole, fun i i_notMem => by simp [off i i_notMem], rise + e, ?_, ?_⟩
  · filter_upwards [rise_eq, same, Lp.coeFn_add rise e] with x x_eq x_eq' sum
    rw [sum, Pi.add_apply, x_eq, x_eq']
    simp only [gradient, fderiv_add (stands.smooth.differentiable (by simp) x)
      (test.smooth.differentiable (by simp) x), map_add]
  · rwa [← sub_sub, ← dist_eq_norm]

end MicroSimulator.Device
