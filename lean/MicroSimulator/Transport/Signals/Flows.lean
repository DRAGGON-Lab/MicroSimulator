module

public import Mathlib.Analysis.InnerProductSpace.ProdL2 /- pairs of fields -/
public import Mathlib.MeasureTheory.Function.Holder /- products of fields -/
public import MicroSimulator.Transport.Signals.Cut /- IsCut -/
public import MicroSimulator.Transport.Signals.Overflow /- stir, current, Supplies -/

/-!
# Flows of finite energy

The velocity of a fluid has no upper bound where a wall turns a corner into the channel, but its
square can be integrated, because the energy of the fluid is finite. `Device.Flow` is the space of
such flows. In the fluid as much leaves as enters and nothing crosses a wall, which `Device.Passes`
says without a boundary. And each is a limit of bounded flows of this kind, in the square mean. A
flow may leave a reservoir with more or with less, so these tests give each port a pressure of its
own, whatever is behind it (`Device.untied`).

One fact about them carries the theory of signals. A flow moves a signal and makes none of it, so
it has no part in the balance of what a signal measures. The flow with what it draws from the
reservoirs, `Device.stir`, is orthogonal to every concentration that is zero in the ports, paired
with its gradient, `Flow.inner_stir`. So what a flow moves of one concentration along another it
moves back of the other along the first, `Flow.inner_flux_add`, because `c ∇e + e ∇c` is the
gradient of `c e`. No bound on the velocity enters.

`Device.IsMoved` is what a flow does to a signal `c`: it carries the flux `c u`, and what runs over
at a reservoir takes `c` with it. Where no reservoir runs dry this never adds to the energy of a
signal, `IsMoved.inner_self_le`, nor to a cut of it, `IsMoved.inner_cut_le`. So where two flows
differ, what the difference carries of a signal is told by the gradient of that signal.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ}

namespace Device

/-- **As much fluid leaves as enters**, and none crosses a wall. -/
def Passes (u : Lp ℝ³ 2 device.volume) : Prop :=
  ∀ φ, device.untied.IsTestSolute 0 φ → ∫ x, ⟪u x, ∇ φ x⟫ ∂device.volume = 0

/-- The inner product with the gradient of a test field is an integral. -/
theorem IsTestSolute.inner_slope {level : σ → ℝ} {φ : ℝ³ → ℝ} (test : device.IsTestSolute level φ)
    (u : Lp ℝ³ 2 device.volume) : ⟪u, test.pair.snd⟫ = ∫ x, ⟪u x, ∇ φ x⟫ ∂device.volume := by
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
  exact ⟨⟨test.pair, test.pair_mem⟩, ⟨φ, test, rfl⟩, (test.eq_pair value slope).symm⟩

/-- What holds of the smooth test fields and is kept by limits holds of every difference. -/
theorem differences_induction {P : device.differences → Prop} (closed : IsClosed {w | P w})
    (smooth : ∀ φ (test : device.IsTestSolute 0 φ), P ⟨test.pair, test.pair_mem⟩)
    (w : device.differences) : P w := by
  refine closed.closure_subset_iff.mpr ?_ (dense_pairs w)
  rintro _ ⟨φ, test, rfl⟩
  exact smooth φ test

/-- **A flow that passes is orthogonal to the gradient** of every field that is zero in the ports of
the device as the fluid sees it. -/
theorem Passes.inner_slope {u : Lp ℝ³ 2 device.volume} (passes : device.Passes u)
    (w : device.untied.differences) : ⟪u, w.1.snd⟫ = 0 := by
  have continuous : Continuous fun w : device.untied.differences => ⟪u, w.1.snd⟫ :=
    continuous_const.inner ((WithLp.continuous_snd 2 _ _).comp continuous_subtype_val)
  exact differences_induction (isClosed_eq continuous continuous_const)
    (fun _ test => (test.inner_slope (device := device.untied) u).trans (passes _ test)) w

variable (device) in
/-- **Bounded flows** in which as much fluid leaves as enters. -/
noncomputable def boundedFlows : Submodule ℝ (Lp ℝ³ 2 device.volume) where
  carrier := {u | (∃ U, ∀ᵐ x ∂device.volume, ‖u x‖ ≤ U) ∧ ∀ w : device.untied.differences,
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

/-- **A flow is orthogonal to the gradient** of every field that is zero in the ports of the device
as the fluid sees it. -/
theorem inner_slope (u : device.Flow) (w : device.untied.differences) : ⟪u.1, w.1.snd⟫ = 0 :=
  induction (P := fun u => ⟪u, w.1.snd⟫ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    (fun _ mem => mem.2 w) u

/-- As much fluid leaves in it as enters. -/
theorem passes (u : device.Flow) : device.Passes u.1 := fun _ test =>
  (test.inner_slope (device := device.untied) u.1).symm.trans
    (inner_slope u ⟨test.pair, test.pair_mem⟩)

end Flow

/-! ### What the reservoirs do -/

/-- **A field that is zero in the ports, less its values in the reservoirs**, is zero in every port
as the fluid sees it. -/
theorem sub_plugs_mem (apart : device.reservoirs.AreApart) {φ : ℝ³ → ℝ}
    (test : device.IsTestSolute 0 φ) : test.pair -
      ∑ j ∈ device.reservoirs.held, φ (device.reservoirs.mouth j) • device.plug j ∈
        device.untied.solutes 0 := by
  classical
  obtain ⟨ρ, at_port⟩ := test.at_port
  -- the field itself stands at the values of the reservoirs
  have first : test.pair ∈ device.untied.solutes
      fun i => (device.reservoirs.behind i).elim 0 ρ := by
    have test' : device.untied.IsTestSolute (fun i => (device.reservoirs.behind i).elim 0 ρ) φ :=
      ⟨test.smooth, test.compact, 0, at_port⟩
    exact test'.pair_mem
  have value {j : ℕ} (j_mem : j ∈ device.reservoirs.held) :
      φ (device.reservoirs.mouth j) = ρ j := by
    obtain ⟨⟨i, behind, mem⟩, -⟩ := apart.2 j j_mem
    have here := (eventually_nhdsSet_iff_forall.mp (at_port i) _ mem).self_of_nhds
    rwa [behind] at here
  have others (F : Finset ℕ) (F_le : F ⊆ device.reservoirs.held) :
      ∑ j ∈ F, φ (device.reservoirs.mouth j) • device.plug j ∈ device.untied.solutes
        fun i => ∑ j ∈ F, ρ j * if device.reservoirs.behind i = some j then 1 else 0 := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact device.untied.differences.zero_mem
    | insert j F j_notMem known =>
      obtain ⟨χ, test', same, near⟩ := exists_plug apart (F_le (Finset.mem_insert_self j F))
      have plugged : device.untied.IsTestSolute
          (fun i => if device.reservoirs.behind i = some j then 1 else 0) χ :=
        ⟨test'.smooth, test'.compact, 0, near⟩
      have both := combine_mem (device := device.untied) plugged.pair_mem
        (known ((Finset.subset_insert j F).trans F_le)) (ρ j) 1
      rw [Finset.sum_insert j_notMem, value (F_le (Finset.mem_insert_self j F)), same]
      simp only [Finset.sum_insert j_notMem]
      rw [one_smul, one_smul] at both
      exact both
  have both := Device.sub_mem (device := device.untied) first (others _ subset_rfl)
  refine (congrArg (fun level => _ ∈ device.untied.solutes level) (funext fun i => ?_)).mp both
  rw [Pi.sub_apply, Pi.zero_apply]
  rcases behind : device.reservoirs.behind i with _ | j
  · simp
  · simp [apart.1 i j behind]

/-- **A flow with what it draws is orthogonal** to every concentration that is zero in the ports:
together they leave a uniform concentration as it is. -/
theorem inner_stir (apart : device.reservoirs.AreApart) {u : Lp ℝ³ 2 device.volume}
    (passes : ∀ w : device.untied.differences, ⟪u, w.1.snd⟫ = 0) (w : device.differences) :
    ⟪device.stir u, w.1⟫ = 0 := by
  refine differences_induction (P := fun w => ⟪device.stir u, w.1⟫ = 0)
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const)
      (fun φ test => ?_) w
  have still := passes ⟨_, sub_plugs_mem apart test⟩
  have parts : (test.pair - ∑ j ∈ device.reservoirs.held,
      φ (device.reservoirs.mouth j) • device.plug j).snd = test.pair.snd -
        ∑ j ∈ device.reservoirs.held, φ (device.reservoirs.mouth j) • (device.plug j).snd := by
    let slope := WithLp.sndL 2 ℝ (Lp ℝ 2 device.volume) (Lp ℝ³ 2 device.volume)
    refine (map_sub slope _ _).trans (congrArg (slope test.pair - ·) ((map_sum slope _ _).trans ?_))
    exact Finset.sum_congr rfl fun j _ => map_smul slope _ _
  have still : ⟪u, (test.pair - ∑ j ∈ device.reservoirs.held,
      φ (device.reservoirs.mouth j) • device.plug j).snd⟫ = 0 := still
  rw [parts, inner_sub_right, inner_sum, sub_eq_zero] at still
  have drawn : ⟪device.draw u, test.pair.fst⟫ = ∫ x, device.draw u x * φ x ∂device.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [test.memLp.coeFn_toLp] with x same
    exact (mul_comm _ _).trans (congrArg (device.draw u x * ·) same)
  change ⟪device.draw u, test.pair.fst⟫ + ⟪u, test.pair.snd⟫ = 0
  rw [drawn, integral_draw_mul apart, still, neg_add_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, real_inner_comm, mul_comm]

/-- **A flow of finite energy with what it draws is orthogonal** to every concentration that is zero
in the ports. -/
theorem Flow.inner_stir (apart : device.reservoirs.AreApart) (u : device.Flow)
    (w : device.differences) : ⟪device.stir u.1, w.1⟫ = 0 :=
  Device.inner_stir apart (Flow.inner_slope u) w

/-- **A flow only thins a uniform concentration**, by what the reservoirs are fed. -/
theorem Flow.inner_current (apart : device.reservoirs.AreApart) (u : device.Flow)
    (w : device.differences) : ⟪device.current u.1, w.1⟫ = -⟪device.renewal, w.1.fst⟫ := by
  rw [current, inner_sub_left, inner_stir apart u w, zero_sub]
  change -(⟪device.renewal, w.1.fst⟫ + ⟪(0 : Lp ℝ³ 2 device.volume), w.1.snd⟫) = _
  rw [inner_zero_left, add_zero]

/-! ### Bounded fields -/

/-- What a bounded field `b` carries of a concentration, `c b`. -/
noncomputable def carry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (device : Device σ) :
    Lp E ⊤ device.volume →L[ℝ] Lp ℝ 2 device.volume →L[ℝ] Lp E 2 device.volume :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.holderL device.volume ⊤ 2 2

/-- At almost every place it is the product. -/
theorem coeFn_carry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Lp E ⊤ device.volume) (f : Lp ℝ 2 device.volume) :
    device.carry u f =ᵐ[device.volume] fun x => f x • u x :=
  ContinuousLinearMap.coeFn_holder _ u f

/-! ### Two concentrations in one flow -/

/-- The product of two test fields, of which one is zero in the ports, is a test field. -/
theorem IsTestSolute.mul {level : σ → ℝ} {φ ψ : ℝ³ → ℝ} (test : device.IsTestSolute level φ)
    (test' : device.IsTestSolute 0 ψ) : device.IsTestSolute 0 fun x => φ x * ψ x where
  smooth := test.smooth.mul test'.smooth
  compact := test'.compact.mul_left
  at_port := by
    obtain ⟨ρ, at_port⟩ := test.at_port
    obtain ⟨ρ', at_port'⟩ := test'.at_port
    refine ⟨ρ * ρ', fun i => ?_⟩
    filter_upwards [at_port i, at_port' i] with x first second
    rw [first, second]
    cases device.reservoirs.behind i <;> simp

/-- **What a flow moves of one concentration along another** it moves back of the other along the
first, if one of them is zero in the ports: `∇(c e) = c ∇e + e ∇c`, and the flow, with what it
draws, makes nothing of the product. Here the flow is bounded. -/
theorem inner_carry_add (apart : device.reservoirs.AreApart) {u : Lp ℝ³ 2 device.volume}
    {b : Lp ℝ³ ⊤ device.volume} (same : b =ᵐ[device.volume] u)
    (passes : ∀ w : device.untied.differences, ⟪u, w.1.snd⟫ = 0)
    {level : σ → ℝ} {c : device.SoluteField} (c_mem : c ∈ device.solutes level)
    (e : device.differences) :
    ⟪device.carry (memLp_draw u).toLp c.fst, e.1.fst⟫ + ⟪device.carry b c.fst, e.1.snd⟫ +
      ⟪device.carry b e.1.fst, c.snd⟫ = 0 := by
  have first : Continuous fun c : device.SoluteField => c.fst := WithLp.continuous_fst 2 _ _
  have second : Continuous fun c : device.SoluteField => c.snd := WithLp.continuous_snd 2 _ _
  let drawn := (memLp_draw u).toLp
  have closed : IsClosed {c : device.SoluteField | ⟪device.carry drawn c.fst, e.1.fst⟫ +
      ⟪device.carry b c.fst, e.1.snd⟫ + ⟪device.carry b e.1.fst, c.snd⟫ = 0} :=
    isClosed_eq (((((device.carry drawn).continuous.comp first).inner continuous_const).add
      (((device.carry b).continuous.comp first).inner continuous_const)).add
        (continuous_const.inner second)) continuous_const
  refine closed.closure_subset_iff.mpr ?_ c_mem
  rintro c ⟨φ, test, value, slope⟩
  have continuous : Continuous fun e : device.differences => ⟪device.carry drawn c.fst, e.1.fst⟫ +
      ⟪device.carry b c.fst, e.1.snd⟫ + ⟪device.carry b e.1.fst, c.snd⟫ :=
    ((continuous_const.inner (first.comp continuous_subtype_val)).add
      (continuous_const.inner (second.comp continuous_subtype_val))).add
        (((device.carry b).continuous.comp (first.comp continuous_subtype_val)).inner
          continuous_const)
  refine differences_induction (P := fun e => ⟪device.carry drawn c.fst, e.1.fst⟫ +
    ⟪device.carry b c.fst, e.1.snd⟫ + ⟪device.carry b e.1.fst, c.snd⟫ = 0)
      (isClosed_eq continuous continuous_const) (fun ψ test' => ?_) e
  have none : ⟪device.draw u, (test.mul test').pair.fst⟫ + ⟪u, (test.mul test').pair.snd⟫ = 0 :=
    inner_stir apart passes ⟨(test.mul test').pair, (test.mul test').pair_mem⟩
  rw [(test.mul test').inner_slope, L2.inner_def] at none
  rw [L2.inner_def, L2.inner_def, L2.inner_def, add_assoc, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _), ← none]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [device.coeFn_carry drawn c.fst, (memLp_draw u).coeFn_toLp, value,
      test'.memLp.coeFn_toLp, (test.mul test').memLp.coeFn_toLp]
      with x carried taken value value' product
    have value' : test'.pair.fst x = ψ x := value'
    have product : (test.mul test').pair.fst x = φ x * ψ x := product
    have taken : drawn x = device.draw u x := taken
    rw [carried, value, value', product, taken]
    change ψ x * (φ x * device.draw u x) = φ x * ψ x * device.draw u x
    ring
  · filter_upwards [device.coeFn_carry b c.fst, device.coeFn_carry b test'.pair.fst, value, slope,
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

/-- A bounded factor leaves a field square-integrable. -/
theorem memLp_smul_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Lp ℝ 2 device.volume} {A : ℝ} (a_le : ∀ᵐ x ∂device.volume, |a x| ≤ A)
    (q : Lp E 2 device.volume) : MemLp (fun x => a x • q x) 2 device.volume := by
  refine (Lp.memLp q).of_le_mul (c := A) ((Lp.aestronglyMeasurable a).smul
    (Lp.aestronglyMeasurable q)) ?_
  filter_upwards [a_le] with x le
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

/-- **The same in every flow of finite energy**, for bounded concentrations. -/
theorem Flow.inner_flux_add (apart : device.reservoirs.AreApart) (u : device.Flow) {level : σ → ℝ}
    {c : device.SoluteField} (c_mem : c ∈ device.solutes level) (e : device.differences) {M N : ℝ}
    (c_le : ∀ᵐ x ∂device.volume, |c.fst x| ≤ M) (e_le : ∀ᵐ x ∂device.volume, |e.1.fst x| ≤ N)
    {F G : Lp ℝ³ 2 device.volume} (F_eq : F =ᵐ[device.volume] fun x => c.fst x • u.1 x)
    (G_eq : G =ᵐ[device.volume] fun x => e.1.fst x • u.1 x) :
    (∫ x, device.draw u.1 x * (c.fst x * e.1.fst x) ∂device.volume) + ⟪F, e.1.snd⟫ +
      ⟪G, c.snd⟫ = 0 := by
  have square := memLp_smul_of_le c_le e.1.fst
  have product := (memLp_smul_of_le c_le e.1.snd).add (memLp_smul_of_le e_le c.snd)
  have drawn (v : Lp ℝ³ 2 device.volume) : ∫ x, device.draw v x * (c.fst x * e.1.fst x)
      ∂device.volume = ⟪device.draw v, square.toLp⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [square.coeFn_toLp] with x same
    rw [same]
    exact mul_comm _ _
  have moved {v F G : Lp ℝ³ 2 device.volume} (F_eq : F =ᵐ[device.volume] fun x => c.fst x • v x)
      (G_eq : G =ᵐ[device.volume] fun x => e.1.fst x • v x) :
      ⟪F, e.1.snd⟫ + ⟪G, c.snd⟫ = ⟪v, product.toLp⟫ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
      (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [F_eq, G_eq, product.coeFn_toLp] with x first second third
    rw [first, second, third, Pi.add_apply, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  rw [add_assoc, moved F_eq G_eq, drawn]
  refine induction (P := fun v => ⟪device.draw v, square.toLp⟫ + ⟪v, product.toLp⟫ = 0)
    (isClosed_eq ((device.draw.continuous.inner continuous_const).add
      (continuous_id.inner continuous_const)) continuous_const) (fun v mem => ?_) u
  obtain ⟨⟨V, v_le⟩, passes⟩ := mem
  have bounded : MemLp v ⊤ device.volume :=
    memLp_top_of_bound (Lp.aestronglyMeasurable v) V v_le
  have carried (f : Lp ℝ 2 device.volume) :
      device.carry bounded.toLp f =ᵐ[device.volume] fun x => f x • v x := by
    filter_upwards [device.coeFn_carry bounded.toLp f, bounded.coeFn_toLp] with x one two
    rw [one, two]
  rw [← moved (carried c.fst) (carried e.1.fst), ← add_assoc,
    ← inner_carry_add apart bounded.coeFn_toLp passes c_mem e, ← drawn, L2.inner_def]
  refine congrArg (· + _ + _) (integral_congr_ae ?_)
  filter_upwards [device.coeFn_carry (memLp_draw v).toLp c.fst, (memLp_draw v).coeFn_toLp]
    with x one two
  rw [one, two]
  change _ = e.1.fst x * (c.fst x * device.draw v x)
  ring

/-! ### What a flow does to a signal -/

/-- **What a flow does to a signal** `c`: it carries the flux `c u`, and `c` is lost where a
reservoir runs over. -/
structure IsMoved (c : Lp ℝ 2 device.volume) (u : device.Flow) (F : device.SoluteField) :
    Prop where
  /-- what runs over takes the signal with it -/
  fst : F.fst =ᵐ[device.volume] fun x => c x • (device.current u.1).fst x
  /-- the flow carries it along -/
  snd : F.snd =ᵐ[device.volume] fun x => c x • u.1 x

namespace IsMoved

variable {c c' : Lp ℝ 2 device.volume} {u : device.Flow} {F F' : device.SoluteField}

/-- It is linear in the signal. -/
theorem sub (moved : IsMoved c u F) (moved' : IsMoved c' u F') : IsMoved (c - c') u (F - F') where
  fst := by
    filter_upwards [moved.fst, moved'.fst, Lp.coeFn_sub F.fst F'.fst, Lp.coeFn_sub c c']
      with x one two three four
    rw [four, Pi.sub_apply, sub_smul, ← one, ← two]
    exact three
  snd := by
    filter_upwards [moved.snd, moved'.snd, Lp.coeFn_sub F.snd F'.snd, Lp.coeFn_sub c c']
      with x one two three four
    rw [four, Pi.sub_apply, sub_smul, ← one, ← two]
    exact three

/-- What is lost at the reservoirs, tested with a field. -/
theorem inner_fst (moved : IsMoved c u F) (e : Lp ℝ 2 device.volume) :
    ⟪F.fst, e⟫ = ∫ x, -(device.overflow u.1 x * (c x * e x)) ∂device.volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [moved.fst, Lp.coeFn_neg (device.overflow u.1)] with x same negative
  rw [same, fst_current, negative]
  change e x * (c x * -device.overflow u.1 x) = _
  ring

end IsMoved

/-- What runs over is what is fed and not drawn, at almost every place, and the feed is not
negative. -/
theorem Supplies.ae {u : Lp ℝ³ 2 device.volume} (supplies : device.Supplies u) :
    ∀ᵐ x ∂device.volume, 0 ≤ device.overflow u x ∧
      0 ≤ device.overflow u x + device.draw u x := by
  filter_upwards [(Lp.coeFn_nonneg _).mpr supplies.overflow_nonneg,
    (Lp.coeFn_nonneg _).mpr (renewal_nonneg (device := device)),
    Lp.coeFn_sub device.renewal (device.draw u)] with x over fed same
  have same : device.overflow u x = device.renewal x - device.draw u x := same
  exact ⟨over, by rw [same, sub_add_cancel]; exact fed⟩

/-- **A flow does not add to the energy of a bounded signal** that is zero in the ports, if no
reservoir runs dry. -/
theorem IsMoved.inner_self_le {u : device.Flow} (supplies : device.Supplies u.1)
    {w : device.differences} {M : ℝ} (w_le : ∀ᵐ x ∂device.volume, |w.1.fst x| ≤ M)
    {F : device.SoluteField} (moved : IsMoved w.1.fst u F) : ⟪F, w.1⟫ ≤ 0 := by
  have back := Flow.inner_flux_add supplies.apart u w.2 w w_le w_le moved.snd moved.snd
  have square := memLp_smul_of_le w_le w.1.fst
  have integrable (f : Lp ℝ 2 device.volume) :
      Integrable (fun x => f x * (w.1.fst x * w.1.fst x)) device.volume := by
    refine (L2.integrable_inner f square.toLp).congr ?_
    filter_upwards [square.coeFn_toLp] with x same
    rw [same]
    exact mul_comm _ _
  have less : 0 ≤ ∫ x, (device.overflow u.1 x * (w.1.fst x * w.1.fst x) +
      2⁻¹ * (device.draw u.1 x * (w.1.fst x * w.1.fst x))) ∂device.volume := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [supplies.ae] with x x_le
    have : 0 ≤ device.overflow u.1 x + 2⁻¹ * device.draw u.1 x := by linarith [x_le.1, x_le.2]
    change 0 ≤ _
    nlinarith [mul_nonneg this (mul_self_nonneg (w.1.fst x))]
  rw [integral_add (integrable _) ((integrable _).const_mul _), integral_const_mul] at less
  change ⟪F.fst, w.1.fst⟫ + ⟪F.snd, w.1.snd⟫ ≤ 0
  rw [moved.inner_fst, integral_neg]
  linarith

end Device

/-- A flow does something to every bounded signal. -/
theorem Device.exists_isMoved {c : Lp ℝ 2 device.volume} {M : ℝ}
    (c_le : ∀ᵐ x ∂device.volume, |c x| ≤ M) (u : device.Flow) : ∃ F, IsMoved c u F :=
  ⟨WithLp.toLp 2 ((memLp_smul_of_le c_le (device.current u.1).fst).toLp,
    (memLp_smul_of_le c_le u.1).toLp),
      (memLp_smul_of_le c_le (device.current u.1).fst).coeFn_toLp,
      (memLp_smul_of_le c_le u.1).coeFn_toLp⟩

/-- Near fields times one bounded signal are near. -/
private theorem norm_product_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Lp ℝ 2 device.volume} {M : ℝ} (c_le : ∀ᵐ x ∂device.volume, |c x| ≤ M)
    {f f' q q' : Lp E 2 device.volume} (first : f =ᵐ[device.volume] fun x => c x • q x)
    (second : f' =ᵐ[device.volume] fun x => c x • q' x) : ‖f - f'‖ ≤ M * ‖q - q'‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [first, second, Lp.coeFn_sub f f', Lp.coeFn_sub q q', c_le]
    with x one two three four le
  rw [three, four, Pi.sub_apply, Pi.sub_apply, one, two, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

/-- **Near flows do nearly the same** to a bounded signal. -/
theorem Device.IsMoved.norm_sub_le {c : Lp ℝ 2 device.volume} {M : ℝ} (M_nonneg : 0 ≤ M)
    (c_le : ∀ᵐ x ∂device.volume, |c x| ≤ M) {u u' : device.Flow} {F F' : device.SoluteField}
    (moved : IsMoved c u F) (moved' : IsMoved c u' F') :
    ‖F - F'‖ ≤ M * (‖device.stir‖ * ‖u - u'‖) := by
  have value : ‖(F - F').fst‖ ≤ M * ‖(device.current u.1 - device.current u'.1).fst‖ :=
    norm_product_sub_le c_le moved.fst moved'.fst
  have slope : ‖(F - F').snd‖ ≤ M * ‖(device.current u.1 - device.current u'.1).snd‖ := by
    have same : (device.current u.1 - device.current u'.1).snd = u.1 - u'.1 :=
      congrArg₂ (· - ·) (snd_current u.1) (snd_current u'.1)
    rw [same]
    exact norm_product_sub_le c_le moved.snd moved'.snd
  exact (norm_pair_le M_nonneg value slope).trans
    (mul_le_mul_of_nonneg_left (norm_current_sub_le _ _) M_nonneg)

/-- **What two flows do to two signals** acts on the difference of the signals only by the
difference of the flows. -/
theorem Device.IsMoved.inner_sub_le {u u' : device.Flow} (supplies : device.Supplies u.1)
    {c c' : device.SoluteField} {w : device.differences} (w_eq : w.1 = c - c') {M N : ℝ}
    (M_nonneg : 0 ≤ M) (c_le : ∀ᵐ x ∂device.volume, |c.fst x| ≤ N)
    (c'_le : ∀ᵐ x ∂device.volume, |c'.fst x| ≤ M) {F F' : device.SoluteField}
    (moved : IsMoved c.fst u F) (moved' : IsMoved c'.fst u' F') :
    ⟪F - F', w.1⟫ ≤ M * (‖device.stir‖ * ‖u - u'‖) * ‖w‖ := by
  -- what the first flow would do to the second signal
  obtain ⟨H, between⟩ := exists_isMoved c'_le u
  have still : ⟪F - H, w.1⟫ ≤ 0 := by
    refine IsMoved.inner_self_le supplies (M := N + M) ?_ (by
      rw [w_eq]
      exact moved.sub between)
    rw [w_eq]
    filter_upwards [c_le, c'_le, Lp.coeFn_sub c.fst c'.fst] with x first second difference
    have difference : (c - c').fst x = c.fst x - c'.fst x := difference
    exact (congrArg abs difference).trans_le ((abs_sub _ _).trans (add_le_add first second))
  have split : F - F' = (F - H) + (H - F') := (sub_add_sub_cancel _ _ _).symm
  rw [split, inner_add_left]
  refine (add_le_of_nonpos_left still).trans ((real_inner_le_norm _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (between.norm_sub_le M_nonneg c'_le moved') (norm_nonneg _)

/-- **A flow does not add to a cut of a signal** that is not positive in the ports, if no reservoir
runs dry. -/
theorem Device.IsMoved.inner_cut_le {u : device.Flow} (supplies : device.Supplies u.1)
    {β : ℝ → ℝ} {K K₀ : ℝ} (cut : IsCut β K) (mono : Monotone β)
    (slope_le : ∀ y, |y * deriv β y| ≤ K₀) {level : σ → ℝ} (level_le : ∀ i, level i ≤ 0)
    {q : device.SoluteField} (q_mem : q ∈ device.solutes level) {F : device.SoluteField}
    (moved : IsMoved q.fst u F) : ⟪F, cut.field q⟫ ≤ 0 := by
  obtain ⟨shift, shift_slope⟩ := cut.moved slope_le
  have still := Flow.inner_stir supplies.apart u ⟨shift.field q, shift.field_mem level_le q_mem⟩
  have still : ⟪device.draw u.1, (shift.field q).fst⟫ + ⟪u.1, (shift.field q).snd⟫ = 0 := still
  have same : ⟪F.snd, (cut.field q).snd⟫ = ⟪u.1, (shift.field q).snd⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [moved.snd,
      (memLp_comp_smul cut.continuous_deriv cut.slope q.fst q.snd).coeFn_toLp,
      (memLp_comp_smul shift.continuous_deriv shift.slope q.fst q.snd).coeFn_toLp]
      with x first second third
    have second : (cut.field q).snd x = deriv β (q.fst x) • q.snd x := second
    have third : (shift.field q).snd x = _ • q.snd x := third
    rw [shift_slope] at third
    rw [first, second, third, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  have lost : ⟪F.fst, (cut.field q).fst⟫ ≤ ⟪device.draw u.1, (shift.field q).fst⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [moved.fst, supplies.ae, Lp.coeFn_neg (device.overflow u.1),
      cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) q.fst,
      shift.lipschitz.coeFn_compLp (shift.zero 0 le_rfl) q.fst]
      with x taken x_le negative value value'
    have value : (cut.field q).fst x = β (q.fst x) := value
    have value' : (shift.field q).fst x = q.fst x * β (q.fst x) - areaUnder β (q.fst x) := value'
    rw [taken, value, value', fst_current, negative]
    change β (q.fst x) * (q.fst x * -device.overflow u.1 x) ≤
      (q.fst x * β (q.fst x) - areaUnder β (q.fst x)) * device.draw u.1 x
    obtain ⟨area_nonneg, area_le⟩ := cut.area_mem mono (q.fst x)
    nlinarith [mul_nonneg x_le.1 area_nonneg, mul_nonneg x_le.2 (sub_nonneg.mpr area_le)]
  change ⟪F.fst, (cut.field q).fst⟫ + ⟪F.snd, (cut.field q).snd⟫ ≤ 0
  linarith

end MicroSimulator
