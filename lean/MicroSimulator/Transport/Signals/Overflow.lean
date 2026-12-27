module

public import MicroSimulator.Transport.Signals.Solutes /- differences, pair -/

/-!
# What flows do to reservoirs

A pump may feed a reservoir with fresh liquid, and the ports onto it draw liquid from it or return
some. The volume of the reservoir stays the same, so what is fed and is not drawn runs over. That
carries off the solutes in it, and the *overflow* is the part of the reservoir that runs over in a
unit of time, `Device.overflow`. A reservoir from which more is drawn than it is fed would run
dry. A device *supplies* a flow if none does, `Device.Supplies`.

What the ports of a reservoir draw is told without a velocity in a port, which a flow of finite
energy need not have. Take a smooth field that is one near these ports and zero near all others,
`Device.plug`. A flow crosses the boundary only in ports, so what it does to the slope of this
field is what leaves through them, less what enters.

`Device.stir` pairs a flow with what it draws. The pair is what the flow does to a uniform
concentration of one: it moves along with the flow, and gains at a reservoir what is drawn there,
since the ports take that much of the solute along. Together these leave it as it is.
`Device.current` takes off what the reservoirs are fed, which dilutes them. It is the flow, with
less what runs over.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-! ### The overflow -/

variable (device)

open Classical in
/-- **A field that is one near the ports of a reservoir** and zero near all others, if there is
one. -/
noncomputable def plug (j : ℕ) : device.SoluteField :=
  if found : ∃ φ, ∃ _ : device.IsTestSolute 0 φ, ∀ i, ∀ᶠ x in 𝓝ˢ (device.port i),
    φ x = if device.reservoirs.behind i = some j then 1 else 0
  then found.choose_spec.choose.pair else 0

/-- The place of a reservoir as a field: one there and zero elsewhere. -/
noncomputable def spot (j : ℕ) : Lp ℝ 2 device.volume :=
  indicatorConstLp 2 (measurableSet_singleton (device.reservoirs.mouth j))
    (isCompact_singleton.measure_lt_top.ne) 1

/-- **What the ports of the reservoirs draw** in a flow, for each unit of their volumes. It is
negative where more is returned. -/
noncomputable def draw : Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ 2 device.volume :=
  -∑ j ∈ device.reservoirs.held,
    ((device.reservoirs.size j : ℝ)⁻¹ • innerSL ℝ (device.plug j).snd).smulRight (device.spot j)

/-- **What the reservoirs are fed**, for each unit of their volumes. -/
noncomputable def renewal : Lp ℝ 2 device.volume :=
  ∑ j ∈ device.reservoirs.held, (device.reservoirs.renewal j : ℝ) • device.spot j

/-- **What runs over** in a flow: what is fed and not drawn. -/
noncomputable def overflow (u : Lp ℝ³ 2 device.volume) : Lp ℝ 2 device.volume :=
  device.renewal - device.draw u

/-- **A flow with what it draws** from the reservoirs. -/
noncomputable def stir : Lp ℝ³ 2 device.volume →L[ℝ] device.SoluteField :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (device.draw.prod (.id ℝ _))

/-- **A flow with what it draws, less what the reservoirs are fed.** -/
noncomputable def current (u : Lp ℝ³ 2 device.volume) : device.SoluteField :=
  device.stir u - WithLp.toLp 2 (device.renewal, 0)

/-- **A device supplies a flow** if no reservoir runs dry, and the ports of each keep clear of all
others. -/
structure Supplies (u : Lp ℝ³ 2 device.volume) : Prop where
  /-- the ports of each reservoir keep clear of all others -/
  apart : device.reservoirs.AreApart
  /-- none is drawn from faster than it is fed -/
  overflow_nonneg : 0 ≤ device.overflow u

variable {device}

/-- The reservoirs lose what runs over. -/
theorem fst_current (u : Lp ℝ³ 2 device.volume) : (device.current u).fst = -device.overflow u :=
  (neg_sub _ _).symm

/-- The fluid moves with the flow. -/
theorem snd_current (u : Lp ℝ³ 2 device.volume) : (device.current u).snd = u :=
  sub_zero u

/-- It varies continuously with the flow. -/
theorem continuous_current : Continuous device.current :=
  device.stir.continuous.sub continuous_const

/-- It varies no faster than a multiple of the flow. -/
theorem norm_current_sub_le (u u' : Lp ℝ³ 2 device.volume) :
    ‖device.current u - device.current u'‖ ≤ ‖device.stir‖ * ‖u - u'‖ := by
  rw [current, current, sub_sub_sub_cancel_right, ← map_sub]
  exact device.stir.le_opNorm _

/-- It is bounded where the flow is. -/
theorem norm_current_le (u : Lp ℝ³ 2 device.volume) :
    ‖device.current u‖ ≤ ‖device.current 0‖ + ‖device.stir‖ * ‖u‖ := by
  have near := norm_current_sub_le u 0
  rw [sub_zero] at near
  linarith [norm_le_norm_add_norm_sub' (device.current u) (device.current 0)]

/-- What two flows lose differently is what they draw differently. -/
theorem fst_current_sub (u u' : Lp ℝ³ 2 device.volume) :
    (device.current u - device.current u').fst = device.draw (u - u') := by
  rw [map_sub]
  exact sub_sub_sub_cancel_right (device.draw u) (device.draw u') device.renewal

/-- A spot is one at the mouth of its reservoir and zero elsewhere. -/
theorem coeFn_spot (j : ℕ) : device.spot j =ᵐ[device.volume]
    ({device.reservoirs.mouth j} : Set ℝ³).indicator fun _ => 1 :=
  indicatorConstLp_coeFn

/-- The feed is not negative. -/
theorem renewal_nonneg : 0 ≤ device.renewal :=
  Finset.sum_nonneg fun j _ => by
    refine (Lp.coeFn_nonneg _).mp ?_
    filter_upwards [Lp.coeFn_smul (device.reservoirs.renewal j : ℝ) (device.spot j),
      device.coeFn_spot j] with x scaled same
    rw [scaled, Pi.smul_apply, same]
    exact smul_nonneg (NNReal.coe_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) x)

/-- Where there are no reservoirs, none runs dry. -/
theorem supplies_of_alone (alone : device.reservoirs = .none device.port)
    (u : Lp ℝ³ 2 device.volume) : device.Supplies u where
  apart := by
    rw [alone]
    exact ⟨nofun, by simp [Reservoirs.none]⟩
  overflow_nonneg := by
    have empty : device.reservoirs.held = ∅ := congrArg Reservoirs.held alone
    have none : device.overflow u = 0 := by simp [overflow, renewal, draw, empty]
    exact none.ge

/-- **There is a plug for each reservoir** whose ports keep clear of all others. -/
theorem exists_plug (apart : device.reservoirs.AreApart) {j : ℕ}
    (j_mem : j ∈ device.reservoirs.held) : ∃ χ, ∃ test : device.IsTestSolute 0 χ,
      device.plug j = test.pair ∧ ∀ i, ∀ᶠ x in 𝓝ˢ (device.port i),
        χ x = if device.reservoirs.behind i = some j then 1 else 0 := by
  have found : ∃ φ, ∃ _ : device.IsTestSolute 0 φ, ∀ i, ∀ᶠ x in 𝓝ˢ (device.port i),
      φ x = if device.reservoirs.behind i = some j then 1 else 0 := by
    obtain ⟨-, φ, smooth, compact, near⟩ := apart.2 j j_mem
    refine ⟨φ, ⟨smooth, compact, fun k => if k = j then 1 else 0, fun i => ?_⟩, near⟩
    filter_upwards [near i] with x same
    rw [same]
    cases device.reservoirs.behind i <;> simp
  refine ⟨found.choose, found.choose_spec.choose, ?_, found.choose_spec.choose_spec⟩
  rw [plug, dite_eq_left found]

/-- No two reservoirs have the same mouth. -/
theorem _root_.MicroSimulator.Reservoirs.AreApart.injOn (apart : device.reservoirs.AreApart) :
    InjOn device.reservoirs.mouth device.reservoirs.held := by
  intro j j_mem k k_mem same
  obtain ⟨-, φ, -, -, near⟩ := apart.2 j j_mem
  obtain ⟨⟨i, behind, mem⟩, -⟩ := apart.2 j j_mem
  obtain ⟨⟨i', behind', mem'⟩, -⟩ := apart.2 k k_mem
  have one := (eventually_nhdsSet_iff_forall.mp (near i) _ mem).self_of_nhds
  have other := (eventually_nhdsSet_iff_forall.mp (near i') _ mem').self_of_nhds
  rw [behind, ite_eq_left rfl] at one
  rw [← same, one, behind'] at other
  by_contra ne
  rw [ite_eq_right fun eq => ne (Option.some.inj eq).symm] at other
  exact one_ne_zero other

/-- What a flow draws from a reservoir, for each unit of its volume. -/
noncomputable def drawnFrom (u : Lp ℝ³ 2 device.volume) (j : ℕ) : ℝ :=
  -((device.reservoirs.size j : ℝ)⁻¹ * ⟪(device.plug j).snd, u⟫)

/-- **What runs over from a reservoir** in a flow, for each unit of its volume. -/
noncomputable def overflowFrom (u : Lp ℝ³ 2 device.volume) (j : ℕ) : ℝ :=
  device.reservoirs.renewal j - drawnFrom u j

/-- It follows the flow. -/
theorem exists_overflowFrom_sub_le : ∃ K ≥ 0, ∀ u u' : Lp ℝ³ 2 device.volume,
    ∀ j ∈ device.reservoirs.held, |overflowFrom u j - overflowFrom u' j| ≤ K * ‖u - u'‖ := by
  let K (j : ℕ) : ℝ := (device.reservoirs.size j : ℝ)⁻¹ * ‖(device.plug j).snd‖
  have K_nonneg (j) : 0 ≤ K j := by positivity
  refine ⟨∑ j ∈ device.reservoirs.held, K j, Finset.sum_nonneg fun j _ => K_nonneg j,
    fun u u' j j_mem => ?_⟩
  have same : overflowFrom u j - overflowFrom u' j =
      (device.reservoirs.size j : ℝ)⁻¹ * ⟪(device.plug j).snd, u - u'⟫ := by
    rw [inner_sub_right, overflowFrom, overflowFrom, drawnFrom, drawnFrom]
    ring
  rw [same, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (device.reservoirs.size j : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => K_nonneg j) j_mem)
    (norm_nonneg _)

variable (device) in
/-- **Values at the mouths** of the reservoirs: at each the value `a j`, and elsewhere zero. -/
noncomputable def atMouths (a : ℕ → ℝ) (x : ℝ³) : ℝ :=
  ∑ j ∈ device.reservoirs.held,
    a j * ({device.reservoirs.mouth j} : Set ℝ³).indicator (fun _ => 1) x

/-- They are the values of a sum of spots. -/
theorem coeFn_sum_spot (a : ℕ → ℝ) :
    (∑ j ∈ device.reservoirs.held, a j • device.spot j : Lp ℝ 2 device.volume)
      =ᵐ[device.volume] device.atMouths a := by
  unfold atMouths
  induction device.reservoirs.held using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 device.volume
  | insert j F j_notMem known =>
    rw [Finset.sum_insert j_notMem]
    filter_upwards [Lp.coeFn_add (a j • device.spot j) _, known,
      Lp.coeFn_smul (a j) (device.spot j), device.coeFn_spot j]
      with x sum rest scaled spot
    rw [sum, Pi.add_apply, rest, scaled, Pi.smul_apply, spot, Finset.sum_insert j_notMem,
      smul_eq_mul]

/-- They are zero in the fluid. -/
theorem atMouths_of_mem (a : ℕ → ℝ) {x : ℝ³} (x_mem : x ∈ device.Ω) : device.atMouths a x = 0 :=
  Finset.sum_eq_zero fun j j_mem => by
    obtain ⟨i, mem⟩ := device.reservoirs.mouth_mem j j_mem
    have ne : x ≠ device.reservoirs.mouth j :=
      (disjoint_interior_frontier (s := device.Ω)).ne_of_mem
        (device.open_Ω.interior_eq.symm ▸ x_mem) (device.port_subset i mem)
    rw [indicator_of_notMem (mem_singleton_iff.not.mpr ne), mul_zero]

/-- At the mouth of a reservoir they are its value. -/
theorem atMouths_mouth (apart : device.reservoirs.AreApart) (a : ℕ → ℝ) {j : ℕ}
    (j_mem : j ∈ device.reservoirs.held) : device.atMouths a (device.reservoirs.mouth j) = a j := by
  refine (Finset.sum_eq_single_of_mem j j_mem fun k k_mem ne => ?_).trans ?_
  · rw [indicator_of_notMem (mem_singleton_iff.not.mpr fun eq =>
      ne (apart.injOn k_mem j_mem eq.symm)), mul_zero]
  · rw [indicator_of_mem (mem_singleton _), mul_one]

/-- **They integrate to a sum over the reservoirs**, each with its volume. -/
theorem integral_atMouths_mul (apart : device.reservoirs.AreApart) (a : ℕ → ℝ) (f : ℝ³ → ℝ) :
    ∫ x, device.atMouths a x * f x ∂device.volume = ∑ j ∈ device.reservoirs.held,
      device.reservoirs.size j * (a j * f (device.reservoirs.mouth j)) := by
  have fluid : ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, device.atMouths a x * f x = 0 := by
    refine (ae_restrict_iff' device.open_Ω.measurableSet).mpr (.of_forall fun x x_mem => ?_)
    rw [atMouths_of_mem a x_mem, zero_mul]
  rw [integral_add_measure ((integrable_zero _ _ _).congr (fluid.mono fun x zero => zero.symm))
      (device.reservoirs.integrable_measure _), integral_eq_zero_of_ae fluid, zero_add,
        Reservoirs.integral_measure]
  refine Finset.sum_congr rfl fun j j_mem => ?_
  rw [atMouths_mouth apart a j_mem]

/-- Such a field is bounded. -/
theorem memLp_sum_spot (a : ℕ → ℝ) :
    MemLp (∑ j ∈ device.reservoirs.held, a j • device.spot j : Lp ℝ 2 device.volume) ∞
      device.volume := by
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (∑ j ∈ device.reservoirs.held, |a j|) ?_
  filter_upwards [coeFn_sum_spot (device := device) a] with x same
  rw [same]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact (norm_indicator_le_norm_self _ _).trans_eq norm_one

/-- **What a flow draws** is the sum of what it draws from each reservoir. -/
theorem draw_eq (u : Lp ℝ³ 2 device.volume) :
    device.draw u = ∑ j ∈ device.reservoirs.held, drawnFrom u j • device.spot j := by
  simp [draw, drawnFrom, sum_apply]

/-- What runs over is the sum of what does so from each reservoir. -/
theorem overflow_eq (u : Lp ℝ³ 2 device.volume) :
    device.overflow u = ∑ j ∈ device.reservoirs.held, overflowFrom u j • device.spot j := by
  rw [overflow, renewal, draw_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm

/-- At the mouth of a reservoir what runs over is what does so from it. -/
theorem overflow_mouth (apart : device.reservoirs.AreApart) (u : Lp ℝ³ 2 device.volume) {j : ℕ}
    (j_mem : j ∈ device.reservoirs.held) :
    device.overflow u (device.reservoirs.mouth j) = overflowFrom u j := by
  have same := device.reservoirs.of_ae_measure (ae_mono (Measure.le_add_left le_rfl)
    (coeFn_sum_spot (device := device) (overflowFrom u))) j_mem
  rw [overflow_eq, same, atMouths_mouth apart _ j_mem]

/-- It is bounded. -/
theorem memLp_draw (u : Lp ℝ³ 2 device.volume) : MemLp (device.draw u) ∞ device.volume := by
  rw [draw_eq]
  exact memLp_sum_spot _

/-- So is what the reservoirs lose. -/
theorem memLp_fst_current (u : Lp ℝ³ 2 device.volume) :
    MemLp (device.current u).fst ∞ device.volume := by
  have fed : MemLp device.renewal ∞ device.volume := memLp_sum_spot _
  exact ((memLp_draw u).sub fed).ae_eq (Lp.coeFn_sub (device.draw u) device.renewal).symm

/-- **What a flow draws, tested with a field**, is what it draws from each reservoir times the field
at its mouth. -/
theorem integral_draw_mul (apart : device.reservoirs.AreApart) (u : Lp ℝ³ 2 device.volume)
    (f : ℝ³ → ℝ) : ∫ x, device.draw u x * f x ∂device.volume =
      -∑ j ∈ device.reservoirs.held, ⟪(device.plug j).snd, u⟫ * f (device.reservoirs.mouth j) := by
  have same : device.draw u =ᵐ[device.volume] device.atMouths (drawnFrom u) := by
    rw [draw_eq]
    exact coeFn_sum_spot _
  rw [integral_congr_ae (same.mono fun x eq => congrArg (· * f x) eq), integral_atMouths_mul apart,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j j_mem => ?_
  have size : (device.reservoirs.size j : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (device.reservoirs.size_pos j j_mem)).ne'
  rw [drawnFrom]
  field_simp

end MicroSimulator.Device
