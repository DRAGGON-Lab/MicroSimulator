module

public import MicroSimulator.Transport.Evolution.Clocked /- IsClocked, isClocked_limitLaw -/
public import MicroSimulator.Transport.Signals.Stepped /- exists_isCarried, IsStepped -/
public import Mathlib.Analysis.Normed.Order.Lattice /- positive parts -/

/-!
# What transport gives a colony

The argument that a colony of cells has one course uses few facts about the transport of a signal,
and none about the shape of the device or of the flow. There is a course from every start for every
rate at which the signal is made, two courses are no farther apart than their starts and rates
explain, and nothing becomes negative. This file states these facts for signals in a flow.

`Device.Carries` lists what is asked: the signal diffuses, the flow is bounded and can be measured,
and the levels of the ports move along lines but at finitely many times and are not negative. The
law of a signal is then a law of spreading in two ways, and it depends on the clock as `IsClocked`
asks. `Device.transport` is the law for square-integrable fields. The other
one, `Device.transportAmounts`, is for fields with a finite amount, which is how cells sense a
signal. It is the law of limits, and it has the constant one because transport brings no two amounts
farther apart.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ} {level : ℝ → σ → ℝ} {D v T T₀ : ℝ}
  {u : ℝ → device.Flow} {p : ℝ → device.SoluteField} {g : ℝ → Lp ℝ 2 device.volume}

/-- **A device that carries a signal** at all times. -/
structure Device.Carries (device : Device σ) (level : ℝ → σ → ℝ) (D : ℝ) (u : ℝ → device.Flow) :
    Prop where
  /-- the signal diffuses -/
  D_pos : 0 < D
  /-- the flow can be measured in time -/
  measurable : AEStronglyMeasurable u MeasureTheory.volume
  /-- the flow has a greatest speed -/
  bounded : ∃ U, ∀ t, ‖u t‖ ≤ U
  /-- from any time on, the levels of the ports change in steps -/
  stepped : ∀ a T, 0 ≤ T → device.IsStepped (fun t => level (a + t)) T
  /-- no level is negative -/
  level_nonneg : ∀ t i, 0 ≤ level t i

/-- What carries a signal does so from any time on. -/
theorem Device.Carries.later (carries : device.Carries level D u) (a : ℝ) :
    device.Carries (fun t => level (a + t)) D fun t => u (a + t) where
  D_pos := carries.D_pos
  measurable := carries.measurable.comp_measurePreserving (measurePreserving_add_left _ a)
  bounded := carries.bounded.imp fun _ le t => le _
  stepped b T T_nonneg := by
    simp only [← add_assoc]
    exact carries.stepped (a + b) T T_nonneg
  level_nonneg _ := carries.level_nonneg _

/-- **A loss is something made**, with the opposite sign. -/
theorem Device.IsCarried.shift [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T) (w : ℝ) :
    device.IsCarried level D (v + w) u T p fun t => w • (p t).fst + g t where
  continuousOn := signal.continuousOn
  square_integrable := signal.square_integrable
  mem := signal.mem
  weak φ test := by
    refine (signal.weak φ test).congr T_nonneg fun t _ => ?_
    have more : ∫ x in device.Ω, (w • (p t).fst + g t) x * φ x =
        w * (∫ x in device.Ω, (p t).fst x * φ x) + ∫ x in device.Ω, g t x * φ x := by
      rw [← integral_const_mul, ← integral_add ((test.integrable_mul _).const_mul w)
        (test.integrable_mul _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (w • (p t).fst) (g t), Lp.coeFn_smul w (p t).fst] with x h₁ h₂
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
      ring
    rw [more]
    ring

/-- **The law of transport** for square-integrable fields: `y` is a signal that is lost at the rate
`v` and made at the rate `g`. -/
def Device.transport (device : Device σ) (level : ℝ → σ → ℝ) (D v : ℝ) (u : ℝ → device.Flow) :
    SpreadingLaw (Lp ℝ 2 device.volume) := fun T g y =>
  MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) ∧
    ∃ p, device.IsCarried level D v u T p g ∧ ∀ t ∈ Icc 0 T, (p t).fst = y t

/-- **It is a law of spreading**, with one constant for all flows that are no faster than `U`. -/
theorem Device.exists_isSpreading (device : Device σ) (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (T₀ U : ℝ) : ∃ A, ∀ (level : ℝ → σ → ℝ) (u : ℝ → device.Flow), device.Carries level D u →
      (∀ t, ‖u t‖ ≤ U) → IsSpreading (device.transport level D v u) T₀ A := by
  obtain ⟨A, one_le, near⟩ := Device.exists_norm_sub_le (device := device) D_pos v_nonneg T₀ U
  refine ⟨A, fun level u carries u_le => ⟨one_le, ?_, fun law => law.1, ?_, ?_, ?_, ?_⟩⟩
  · rintro T g y ⟨-, p, signal, same⟩
    exact signal.continuousOn.congr fun t t_mem => (same t t_mem).symm
  · intro T g T_mem square x
    have stepped := carries.stepped 0 T T_mem.1
    simp only [zero_add] at stepped
    obtain ⟨p, signal, start⟩ := Device.exists_isCarried stepped D_pos v_nonneg carries.measurable
      u_le square x
    exact ⟨fun t => (p t).fst, ⟨square, p, signal, fun _ _ => rfl⟩, start⟩
  · rintro T g g' y y' T_mem ⟨square, p, signal, same⟩ ⟨square', p', signal', same'⟩ t t_mem
    have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_mem.1⟩
    rw [← same t t_mem, ← same' t t_mem, ← same 0 zero_mem, ← same' 0 zero_mem]
    exact near level u carries.measurable u_le T p p' g g' T_mem signal signal' square square' t
      t_mem
  · rintro T T' g y ⟨square, p, signal, same⟩ T'_mem
    have sub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right T'_mem.2
    exact ⟨square.mono_measure (Measure.restrict_mono sub le_rfl), p, signal.mono T'_mem,
      fun t t_mem => same t (sub t_mem)⟩
  · rintro T g g' y y' T_nonneg ⟨square, p, signal, same⟩ same_g same_y
    exact ⟨square.ae_eq ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall same_g)), p,
      signal.congr T_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl)
        (.of_forall fun _ _ => rfl) (.of_forall same_g),
      fun t t_mem => (same t t_mem).trans (same_y t t_mem)⟩

/-- It is one in the flow that carries the signal. -/
theorem Device.Carries.exists_isSpreading (carries : device.Carries level D u) (v_nonneg : 0 ≤ v)
    (T₀ : ℝ) : ∃ A, IsSpreading (device.transport level D v u) T₀ A := by
  obtain ⟨U, u_le⟩ := carries.bounded
  obtain ⟨A, spreading⟩ := device.exists_isSpreading carries.D_pos v_nonneg T₀ U
  exact ⟨A, spreading level u carries u_le⟩

/-- **The law of transport by the clock** depends on it as a law of spreading may. -/
theorem Device.Carries.exists_isClocked (carries : device.Carries level D u) (v_nonneg : 0 ≤ v)
    (T₀ : ℝ) : ∃ A, IsClocked (fun a => device.transport (fun t => level (a + t)) D v
      fun t => u (a + t)) T₀ A := by
  obtain ⟨U, u_le⟩ := carries.bounded
  obtain ⟨A, spreading⟩ := device.exists_isSpreading carries.D_pos v_nonneg T₀ U
  refine ⟨A, fun a => spreading _ _ (carries.later a) fun _ => u_le _, ?_, ?_⟩
  · rintro a T r g y ⟨square, p, signal, same⟩ r_mem
    refine ⟨memLp_later r_mem.1 (by rwa [add_sub_cancel]), fun t => p (t + r), ?_,
      fun t t_mem => same _ ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩⟩
    have moved (t : ℝ) : a + (t + r) = a + r + t := by ring
    have law := signal.later r_mem
    simp only [moved] at law
    exact law
  · intro b x ε ε_pos
    obtain ⟨η, η_pos, now, slope, allowed, allowed', line⟩ :=
      (carries.stepped (b - 1) 1 zero_le_one).exists_last one_pos
    obtain ⟨η', η'_pos, settled⟩ := Device.exists_settled carries.D_pos v_nonneg U allowed
      allowed' x ε_pos
    refine ⟨min η η', by positivity, ?_⟩
    rintro a a_mem y ⟨-, p, signal, same⟩ start t t_mem
    have r_nonneg : 0 ≤ b - a := sub_nonneg.mpr a_mem.2
    rw [← same t t_mem]
    refine settled (b - a) ⟨r_nonneg, by linarith [a_mem.1, min_le_right η η']⟩
      (fun t => u (a + t)) p (carries.later a).measurable (fun _ => u_le _)
      (signal.congr r_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl) ?_
        (.of_forall fun _ _ => rfl)) ((same 0 ⟨le_rfl, r_nonneg⟩).trans start) t t_mem
    have inner : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ b - a :=
      (Measure.ae_ne MeasureTheory.volume 0).and (Measure.ae_ne MeasureTheory.volume (b - a))
    filter_upwards [inner] with t t_ne t_mem
    have later := t_mem.1.lt_of_ne' t_ne.1
    have before := t_mem.2.lt_of_ne t_ne.2
    have at_time := line (a + t - (b - 1))
      ⟨by linarith [a_mem.1, min_le_left η η'], by linarith⟩
    rw [add_sub_cancel] at at_time
    rw [at_time]
    congr 2
    ring

variable [IsFiniteMeasure device.volume]

/-- **Transport brings no two amounts farther apart.** -/
theorem Device.Carries.isContraction (carries : device.Carries level D u) (v_nonneg : 0 ≤ v) :
    IsContraction (device.transport level D v u) (toAmount device.volume) T₀ := by
  obtain ⟨U, u_le⟩ := carries.bounded
  rintro T g g' y y' T_mem ⟨square, p, signal, same⟩ ⟨square', p', signal', same'⟩ t t_mem
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_mem.1⟩
  rw [← same t t_mem, ← same' t t_mem, ← same 0 zero_mem, ← same' 0 zero_mem]
  exact signal.norm_toAmount_sub_le signal' carries.D_pos v_nonneg carries.measurable.restrict u_le
    square square' t_mem

/-- **The law of transport for fields with a finite amount.** -/
abbrev Device.transportAmounts (device : Device σ) [IsFiniteMeasure device.volume]
    (level : ℝ → σ → ℝ) (D v : ℝ) (u : ℝ → device.Flow) :
    SpreadingLaw (AmountField device.volume) :=
  limitLaw (device.transport level D v u) (toAmount device.volume)

/-- **It is a law of spreading**, with the constant one. -/
theorem Device.Carries.isSpreading_amounts (carries : device.Carries level D u)
    (v_nonneg : 0 ≤ v) : IsSpreading (device.transportAmounts level D v u) T₀ 1 := by
  exact isSpreading_limitLaw (carries.exists_isSpreading v_nonneg T₀).choose_spec
    denseRange_toAmount (carries.isContraction v_nonneg)

/-- **By the clock** it depends on it as a law of spreading may. -/
theorem Device.Carries.isClocked_amounts (carries : device.Carries level D u) (v_nonneg : 0 ≤ v)
    (T₀_pos : 0 < T₀) : IsClocked (fun a => device.transportAmounts (fun t => level (a + t)) D v
      fun t => u (a + t)) T₀ 1 :=
  isClocked_limitLaw (carries.exists_isClocked v_nonneg T₀).choose_spec T₀_pos denseRange_toAmount
    fun a => (carries.later a).isContraction v_nonneg

/-- The amount by which a field is positive is the norm of its positive part. -/
theorem excess_eq (f : Lp ℝ 2 device.volume) : excess f = ‖(toAmount _ f)⁺‖ := by
  rw [norm_amountField]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sup (toAmount device.volume f) 0, coeFn_toAmount f,
    Lp.coeFn_zero ℝ 1 device.volume] with x part same zero
  rw [posPart_def, part, Pi.sup_apply, same, zero]
  exact (abs_of_nonneg (le_max_right _ _)).symm

/-- Positive parts are no farther apart than fields. -/
theorem norm_posPart_le_add {μ : Measure ℝ³} (x y : AmountField μ) : ‖x⁺‖ ≤ ‖y⁺‖ + ‖x - y‖ := by
  have near := lipschitzWith_posPart.norm_sub_le x y
  rw [NNReal.coe_one, one_mul] at near
  linarith [norm_sub_norm_le x⁺ y⁺]

/-- **No amount becomes negative** where nothing is taken. -/
theorem Device.Carries.nonneg (carries : device.Carries level D u) (v_nonneg : 0 ≤ v)
    (T_nonneg : 0 ≤ T) {g y : ℝ → AmountField device.volume}
    (law : device.transportAmounts level D v u T g y) (start : 0 ≤ y 0)
    (made : ∀ t ∈ Icc 0 T, 0 ≤ g t) : ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  obtain ⟨U, u_le⟩ := carries.bounded
  intro t t_mem
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  have none {x : AmountField device.volume} (x_nonneg : 0 ≤ x) : ‖(-x)⁺‖ = 0 := by
    rw [posPart_eq_zero.mpr (neg_nonpos.mpr x_nonneg), norm_zero]
  suffices zero : ‖(-y t)⁺‖ = 0 from
    neg_nonpos.mp (posPart_eq_zero.mp (norm_eq_zero.mp zero))
  refine le_antisymm (le_of_forall_pos_le_add fun ε ε_pos => ?_) (norm_nonneg _)
  obtain ⟨h, x, ⟨h_square, p, signal, same⟩, -, x_near, h_near⟩ := law.near (ε / 3) (by positivity)
  have less := signal.excess_neg_le carries.D_pos v_nonneg carries.measurable.restrict u_le
    carries.level_nonneg h_square t_mem
  rw [same t t_mem, same 0 zero_mem] at less
  have at_time (s : ℝ) (s_mem : s ∈ Icc 0 T) :
      ‖(-toAmount device.volume (x s)) - (-y s)‖ ≤ ε / 3 := by
    rw [neg_sub_neg, norm_sub_rev]
    exact x_near s s_mem
  have start_le : excess (-x 0) ≤ ε / 3 := by
    rw [excess_eq, map_neg]
    have := norm_posPart_le_add (-toAmount device.volume (x 0)) (-y 0)
    rw [none start] at this
    linarith [at_time 0 zero_mem]
  have taken : ∫ s in 0..t, excess (-h s) ≤ ε / 3 := by
    refine le_trans ?_ ((integral_norm_mono ((toAmount _).comp_memLp' h_square) law.square
      t_mem).trans h_near)
    have less : MeasureTheory.volume.restrict (Icc 0 t) ≤
        MeasureTheory.volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
    have square := (h_square.mono_measure less).neg
    refine intervalIntegral.integral_mono_on t_mem.1 ?_ (intervalIntegrable_norm_sub
      ((toAmount _).comp_memLp' h_square) law.square t_mem) fun s s_mem => ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1]
      refine (((toAmount device.volume).comp_memLp' square).integrable one_le_two).norm.mono'
        (continuous_excess.comp_aestronglyMeasurable square.aestronglyMeasurable)
        (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (excess_nonneg _)]
      exact excess_le_norm (-h s)
    · rw [excess_eq, map_neg]
      have := norm_posPart_le_add (-toAmount device.volume (h s)) (-g s)
      rw [none (made s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩), zero_add, neg_sub_neg,
        norm_sub_rev] at this
      exact this
  have last := norm_posPart_le_add (-y t) (-toAmount device.volume (x t))
  rw [norm_sub_rev] at last
  have := at_time t t_mem
  rw [excess_eq, map_neg] at less
  linarith

end MicroSimulator
