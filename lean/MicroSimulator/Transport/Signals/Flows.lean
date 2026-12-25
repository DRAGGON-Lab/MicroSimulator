module

public import Mathlib.Analysis.InnerProductSpace.ProdL2 /- pairs of fields -/
public import Mathlib.MeasureTheory.Function.Holder /- products of fields -/
public import MicroSimulator.Transport.Signals.Cut /- IsCut -/
public import MicroSimulator.Transport.Signals.Solutes /- differences -/

/-!
# Flows of finite energy

The velocity of a fluid has no upper bound where a wall turns a corner into the channel, but its
square can be integrated, because the energy of the fluid is finite. `Device.Flow` is the space of
such flows. In each of them as much fluid leaves as enters and none crosses a wall, which
`Device.Passes` says without a boundary: the flow makes nothing of a uniform concentration. And
each is a limit of bounded flows of this kind, in the square mean.

One fact about them carries the theory of signals. A flow moves a signal and makes none of it, so
it has no part in the balance of what a signal measures. The gradient of any concentration that is
zero in the ports is orthogonal to the flow, `Flow.inner_slope`. The flux `c u` of a bounded
signal `c` is therefore orthogonal to the gradient of `c`, `Flow.inner_flux`, because `c ∇c` is the
gradient of `c² / 2`. And the flux of any signal is orthogonal to the gradient of a cut of it,
`Flow.inner_flux_cut`. No bound on the velocity enters.

What a flow moves of one concentration along another it moves back of the other along the first,
`Flow.inner_flux_add`. So where two flows differ, what the difference carries of a signal is told by
the gradient of that signal.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ}

namespace Device

/-- **As much fluid leaves as enters**, and none crosses a wall: the flow `u` makes nothing of a
uniform concentration. -/
def Passes (u : Lp ℝ³ 2 device.volume) : Prop :=
  ∀ φ, device.IsTestSolute 0 φ → ∫ x in device.Ω, ⟪u x, ∇ φ x⟫ = 0

/-- The inner product with the gradient of a test field is an integral. -/
theorem IsTestSolute.inner_slope {level : σ → ℝ} {φ : ℝ³ → ℝ} (test : device.IsTestSolute level φ)
    (u : Lp ℝ³ 2 device.volume) : ⟪u, test.pair.snd⟫ = ∫ x in device.Ω, ⟪u x, ∇ φ x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [test.memLp_gradient.coeFn_toLp] with x same
  exact congrArg (⟪u x, ·⟫) same

/-- **The smooth test fields are dense** among the differences. -/
theorem dense_pairs : Dense {w : device.differences |
    ∃ (φ : ℝ³ → ℝ) (test : device.IsTestSolute 0 φ), w = ⟨test.pair, test.pair_mem⟩} := by
  intro w
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine closure_mono ?_ w.2
  rintro c ⟨φ, test, value, slope⟩
  refine ⟨⟨test.pair, test.pair_mem⟩, ⟨φ, test, rfl⟩, ?_⟩
  refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
  · exact Lp.ext (test.memLp.coeFn_toLp.trans value.symm)
  · exact Lp.ext (test.memLp_gradient.coeFn_toLp.trans slope.symm)

/-- What holds of the smooth test fields and is kept by limits holds of every difference. -/
theorem differences_induction {P : device.differences → Prop} (closed : IsClosed {w | P w})
    (smooth : ∀ φ (test : device.IsTestSolute 0 φ), P ⟨test.pair, test.pair_mem⟩)
    (w : device.differences) : P w := by
  refine closed.closure_subset_iff.mpr ?_ (dense_pairs w)
  rintro _ ⟨φ, test, rfl⟩
  exact smooth φ test

/-- **A flow that passes is orthogonal to the gradient** of every concentration that is zero in the
ports. -/
theorem Passes.inner_slope {u : Lp ℝ³ 2 device.volume} (passes : device.Passes u)
    (w : device.differences) : ⟪u, w.1.snd⟫ = 0 := by
  have continuous : Continuous fun w : device.differences => ⟪u, w.1.snd⟫ :=
    continuous_const.inner ((WithLp.continuous_snd 2 _ _).comp continuous_subtype_val)
  exact differences_induction (isClosed_eq continuous continuous_const)
    (fun _ test => (test.inner_slope u).trans (passes _ test)) w

variable (device) in
/-- **Bounded flows** in which as much fluid leaves as enters. -/
noncomputable def boundedFlows : Submodule ℝ (Lp ℝ³ 2 device.volume) where
  carrier := {u | (∃ U, ∀ᵐ x ∂device.volume, ‖u x‖ ≤ U) ∧ ∀ w : device.differences,
    ⟪u, w.1.snd⟫ = 0}
  zero_mem' := ⟨⟨0, by
    filter_upwards [Lp.coeFn_zero ℝ³ 2 device.volume] with x zero
    rw [zero, Pi.zero_apply, norm_zero]⟩, fun _ => inner_zero_left _⟩
  add_mem' := by
    rintro u u' ⟨⟨U, le⟩, passes⟩ ⟨⟨U', le'⟩, passes'⟩
    refine ⟨⟨U + U', ?_⟩, fun w => by rw [inner_add_left, passes, passes', add_zero]⟩
    filter_upwards [Lp.coeFn_add u u', le, le'] with x sum first second
    rw [sum]
    exact (norm_add_le _ _).trans (add_le_add first second)
  smul_mem' := by
    rintro r u ⟨⟨U, le⟩, passes⟩
    refine ⟨⟨|r| * U, ?_⟩, fun w => by rw [real_inner_smul_left, passes, mul_zero]⟩
    filter_upwards [Lp.coeFn_smul r u, le] with x scaled first
    rw [scaled, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left first (abs_nonneg r)

/-- **Flows of finite energy** through a device: the limits of bounded flows in which as much fluid
leaves as enters. -/
noncomputable abbrev Flow (device : Device σ) := device.boundedFlows.topologicalClosure

/-- A bounded flow that passes is one. -/
theorem mem_flow {u : Lp ℝ³ 2 device.volume} {U : ℝ} (u_le : ∀ᵐ x ∂device.volume, ‖u x‖ ≤ U)
    (passes : device.Passes u) : u ∈ device.boundedFlows.topologicalClosure :=
  Submodule.le_topologicalClosure _ ⟨⟨U, u_le⟩, passes.inner_slope⟩

namespace Flow

/-- What holds of bounded flows and is kept by limits holds of every flow. -/
theorem induction {P : Lp ℝ³ 2 device.volume → Prop} (closed : IsClosed {u | P u})
    (bounded : ∀ u ∈ device.boundedFlows, P u) (u : device.Flow) : P u.1 :=
  closed.closure_subset_iff.mpr bounded u.2

/-- **A flow is orthogonal to the gradient** of every concentration that is zero in the ports. -/
theorem inner_slope (u : device.Flow) (w : device.differences) : ⟪u.1, w.1.snd⟫ = 0 :=
  induction (P := fun u => ⟪u, w.1.snd⟫ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    (fun _ mem => mem.2 w) u

/-- As much fluid leaves in it as enters. -/
theorem passes (u : device.Flow) : device.Passes u.1 := fun _ test =>
  (test.inner_slope u.1).symm.trans (inner_slope u ⟨test.pair, test.pair_mem⟩)

end Flow

/-! ### Bounded fields -/

/-- What a bounded field of velocities carries of a concentration, `c u`. -/
noncomputable def carry (device : Device σ) :
    Lp ℝ³ ⊤ device.volume →L[ℝ] Lp ℝ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.holderL device.volume ⊤ 2 2

/-- At almost every place it is the product. -/
theorem coeFn_carry (u : Lp ℝ³ ⊤ device.volume) (f : Lp ℝ 2 device.volume) :
    device.carry u f =ᵐ[device.volume] fun x => f x • u x :=
  ContinuousLinearMap.coeFn_holder _ u f

/-- **A bounded flow is orthogonal to `w ∇w`**, which is the gradient of `w² / 2`. -/
theorem inner_carry_self {u : Lp ℝ³ 2 device.volume} {b : Lp ℝ³ ⊤ device.volume}
    (same : b =ᵐ[device.volume] u) (passes : ∀ w : device.differences, ⟪u, w.1.snd⟫ = 0)
    (w : device.differences) : ⟪device.carry b w.1.fst, w.1.snd⟫ = 0 := by
  have continuous : Continuous fun w : device.differences =>
      ⟪device.carry b w.1.fst, w.1.snd⟫ :=
    ((device.carry b).continuous.comp ((WithLp.continuous_fst 2 _ _).comp
      continuous_subtype_val)).inner ((WithLp.continuous_snd 2 _ _).comp continuous_subtype_val)
  refine differences_induction (P := fun w => ⟪device.carry b w.1.fst, w.1.snd⟫ = 0)
    (isClosed_eq continuous continuous_const) (fun φ test => ?_) w
  -- half the square of a test field is a test field
  have half : device.IsTestSolute 0 fun x => φ x ^ 2 / 2 := by
    refine ⟨(test.smooth.pow 2).div_const 2, ?_, fun i => ?_⟩
    · exact test.compact.comp_left (g := fun y : ℝ => y ^ 2 / 2) (by simp)
    · filter_upwards [test.at_port i] with x zero
      simp [zero]
  have none := passes ⟨half.pair, half.pair_mem⟩
  rw [half.inner_slope] at none
  rw [L2.inner_def, ← none]
  refine integral_congr_ae ?_
  filter_upwards [device.coeFn_carry b test.pair.fst, test.memLp.coeFn_toLp,
    test.memLp_gradient.coeFn_toLp, same] with x carried value slope same
  have value : test.pair.fst x = φ x := value
  have slope : test.pair.snd x = ∇ φ x := slope
  have square : ∇ (fun x => φ x ^ 2 / 2) x = φ x • ∇ φ x := by
    have inner := (test.smooth.differentiable (by simp) x).hasGradientAt
    refine HasGradientAt.gradient ?_
    have outer : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (φ x) (φ x) := by
      simpa using ((hasDerivAt_id (φ x)).pow 2).div_const 2
    have both := outer.comp_hasFDerivAt x inner.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact both
  rw [carried, value, slope, same, square, real_inner_smul_left, real_inner_smul_right]

namespace Flow

/-- **The flux of a bounded signal is orthogonal to the gradient of the signal**, if that is zero in
the ports. -/
theorem inner_flux (u : device.Flow) {w : device.differences} {M : ℝ}
    (w_le : ∀ᵐ x ∂device.volume, |w.1.fst x| ≤ M) {F : Lp ℝ³ 2 device.volume}
    (flux : F =ᵐ[device.volume] fun x => w.1.fst x • u.1 x) : ⟪F, w.1.snd⟫ = 0 := by
  have product : MemLp (fun x => w.1.fst x • w.1.snd x) 2 device.volume := by
    refine (Lp.memLp w.1.snd).of_le_mul (c := M) ((Lp.aestronglyMeasurable w.1.fst).smul
      (Lp.aestronglyMeasurable w.1.snd)) ?_
    filter_upwards [w_le] with x le
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  have moved {v F : Lp ℝ³ 2 device.volume}
      (flux : F =ᵐ[device.volume] fun x => w.1.fst x • v x) :
      ⟪F, w.1.snd⟫ = ⟪v, product.toLp⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [flux, product.coeFn_toLp] with x first second
    rw [first, second, real_inner_smul_left, real_inner_smul_right]
  rw [moved flux]
  refine induction (P := fun v => ⟪v, product.toLp⟫ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (fun v mem => ?_) u
  obtain ⟨⟨V, v_le⟩, passes⟩ := mem
  have limited : MemLp v ⊤ device.volume :=
    memLp_top_of_bound (Lp.aestronglyMeasurable v) V v_le
  rw [← moved ((device.coeFn_carry limited.toLp w.1.fst).trans ?_)]
  · exact inner_carry_self limited.coeFn_toLp passes w
  · filter_upwards [limited.coeFn_toLp] with x same
    rw [same]

end Flow

/-! ### Two concentrations in one flow -/

/-- The product of two test fields, of which one is zero in the ports, is a test field. -/
theorem IsTestSolute.mul {level : σ → ℝ} {φ ψ : ℝ³ → ℝ} (test : device.IsTestSolute level φ)
    (test' : device.IsTestSolute 0 ψ) : device.IsTestSolute 0 fun x => φ x * ψ x where
  smooth := test.smooth.mul test'.smooth
  compact := test'.compact.mul_left
  at_port i := by
    filter_upwards [test'.at_port i] with x zero
    simp [zero]

/-- **What a flow moves of one concentration along another** it moves back of the other along the
first, if one of them is zero in the ports: `∇(c e) = c ∇e + e ∇c`, and the flow makes nothing of
the product. Here the flow is bounded. -/
theorem inner_carry_add {u : Lp ℝ³ 2 device.volume} {b : Lp ℝ³ ⊤ device.volume}
    (same : b =ᵐ[device.volume] u) (passes : ∀ w : device.differences, ⟪u, w.1.snd⟫ = 0)
    {level : σ → ℝ} {c : device.SoluteField} (c_mem : c ∈ device.solutes level)
    (e : device.differences) :
    ⟪device.carry b c.fst, e.1.snd⟫ + ⟪device.carry b e.1.fst, c.snd⟫ = 0 := by
  have first : Continuous fun c : device.SoluteField => c.fst := WithLp.continuous_fst 2 _ _
  have second : Continuous fun c : device.SoluteField => c.snd := WithLp.continuous_snd 2 _ _
  have closed : IsClosed {c : device.SoluteField |
      ⟪device.carry b c.fst, e.1.snd⟫ + ⟪device.carry b e.1.fst, c.snd⟫ = 0} :=
    isClosed_eq ((((device.carry b).continuous.comp first).inner continuous_const).add
      (continuous_const.inner second)) continuous_const
  refine closed.closure_subset_iff.mpr ?_ c_mem
  rintro c ⟨φ, test, value, slope⟩
  have continuous : Continuous fun e : device.differences =>
      ⟪device.carry b c.fst, e.1.snd⟫ + ⟪device.carry b e.1.fst, c.snd⟫ :=
    (continuous_const.inner (second.comp continuous_subtype_val)).add
      (((device.carry b).continuous.comp (first.comp continuous_subtype_val)).inner
        continuous_const)
  refine differences_induction (P := fun e =>
    ⟪device.carry b c.fst, e.1.snd⟫ + ⟪device.carry b e.1.fst, c.snd⟫ = 0)
      (isClosed_eq continuous continuous_const) (fun ψ test' => ?_) e
  have none := passes ⟨(test.mul test').pair, (test.mul test').pair_mem⟩
  rw [(test.mul test').inner_slope] at none
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _), ← none]
  refine integral_congr_ae ?_
  filter_upwards [device.coeFn_carry b c.fst, device.coeFn_carry b test'.pair.fst, value, slope,
    test'.memLp.coeFn_toLp, test'.memLp_gradient.coeFn_toLp, same]
    with x carried carried' value slope value' slope' same
  have value' : test'.pair.fst x = ψ x := value'
  have slope' : test'.pair.snd x = ∇ ψ x := slope'
  have product : ∇ (fun x => φ x * ψ x) x = φ x • ∇ ψ x + ψ x • ∇ φ x := by
    refine HasGradientAt.gradient ?_
    have both := (test.smooth.differentiable (by simp) x).hasGradientAt.hasFDerivAt.mul
      (test'.smooth.differentiable (by simp) x).hasGradientAt.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
    exact both
  rw [carried, carried', value, slope, value', slope', same, product, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]

/-- **The same in every flow of finite energy**, for bounded concentrations. -/
theorem Flow.inner_flux_add (u : device.Flow) {level : σ → ℝ} {c : device.SoluteField}
    (c_mem : c ∈ device.solutes level) (e : device.differences) {M N : ℝ}
    (c_le : ∀ᵐ x ∂device.volume, |c.fst x| ≤ M) (e_le : ∀ᵐ x ∂device.volume, |e.1.fst x| ≤ N)
    {F G : Lp ℝ³ 2 device.volume} (F_eq : F =ᵐ[device.volume] fun x => c.fst x • u.1 x)
    (G_eq : G =ᵐ[device.volume] fun x => e.1.fst x • u.1 x) :
    ⟪F, e.1.snd⟫ + ⟪G, c.snd⟫ = 0 := by
  have limited {a : Lp ℝ 2 device.volume} {A : ℝ} (a_le : ∀ᵐ x ∂device.volume, |a x| ≤ A)
      (q : Lp ℝ³ 2 device.volume) : MemLp (fun x => a x • q x) 2 device.volume := by
    refine (Lp.memLp q).of_le_mul (c := A) ((Lp.aestronglyMeasurable a).smul
      (Lp.aestronglyMeasurable q)) ?_
    filter_upwards [a_le] with x le
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  have product := (limited c_le e.1.snd).add (limited e_le c.snd)
  have moved {v F G : Lp ℝ³ 2 device.volume} (F_eq : F =ᵐ[device.volume] fun x => c.fst x • v x)
      (G_eq : G =ᵐ[device.volume] fun x => e.1.fst x • v x) :
      ⟪F, e.1.snd⟫ + ⟪G, c.snd⟫ = ⟪v, product.toLp⟫ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
      (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [F_eq, G_eq, product.coeFn_toLp] with x first second third
    rw [first, second, third, Pi.add_apply, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  rw [moved F_eq G_eq]
  refine induction (P := fun v => ⟪v, product.toLp⟫ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (fun v mem => ?_) u
  obtain ⟨⟨V, v_le⟩, passes⟩ := mem
  have bounded : MemLp v ⊤ device.volume :=
    memLp_top_of_bound (Lp.aestronglyMeasurable v) V v_le
  have carried (f : Lp ℝ 2 device.volume) :
      device.carry bounded.toLp f =ᵐ[device.volume] fun x => f x • v x := by
    filter_upwards [device.coeFn_carry bounded.toLp f, bounded.coeFn_toLp] with x one two
    rw [one, two]
  rw [← moved (carried c.fst) (carried e.1.fst)]
  exact inner_carry_add bounded.coeFn_toLp passes c_mem e

end Device

/-- **The flux of a signal is orthogonal to the gradient of a cut of it**, if the signal is not
positive in the ports. -/
theorem Device.Flow.inner_flux_cut (u : device.Flow) {β : ℝ → ℝ} {K K₀ : ℝ} (cut : IsCut β K)
    (slope_le : ∀ y, |y * deriv β y| ≤ K₀) {level : σ → ℝ} (level_le : ∀ i, level i ≤ 0)
    {q : device.SoluteField} (q_mem : q ∈ device.solutes level) {F : Lp ℝ³ 2 device.volume}
    (flux : F =ᵐ[device.volume] fun x => q.fst x • u.1 x) : ⟪F, (cut.field q).snd⟫ = 0 := by
  obtain ⟨moved, moved_slope⟩ := cut.moved slope_le
  rw [← inner_slope u ⟨moved.field q, moved.field_mem level_le q_mem⟩, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [flux, (memLp_comp_smul cut.continuous_deriv cut.slope q.fst q.snd).coeFn_toLp,
    (memLp_comp_smul moved.continuous_deriv moved.slope q.fst q.snd).coeFn_toLp]
    with x first second third
  have second : (cut.field q).snd x = deriv β (q.fst x) • q.snd x := second
  have third : (moved.field q).snd x = _ • q.snd x := third
  rw [moved_slope] at third
  rw [first, second, third, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  ring

end MicroSimulator
