module

public import MicroSimulator.Transport.Evolution.Clocked /- IsClocked, isClocked_limitLaw -/
public import MicroSimulator.Transport.Signals.Settled /- exists_settled, exists_isCarried -/
public import MicroSimulator.Transport.Signals.Slowed /- Admits -/
public import Mathlib.Analysis.Normed.Order.Lattice /- positive parts -/

/-!
# What transport gives a colony

The argument that a colony of cells has one course uses few facts about the transport of a signal,
and none about the shape of the device or of the flow. There is a course from every start for every
rate at which the signal is made, two courses are no farther apart than their starts and rates
explain, and nothing becomes negative. This file states these facts for signals in a flow.

`Device.Carries` lists what is asked: the device is bounded, the signal diffuses everywhere, at a
rate that may vary in space and time between two positive numbers, the flow can be measured, has a
greatest energy, and leaves no reservoir to run dry, and the levels of the ports change gradually
but at finitely many times, and are bounded and not negative. A signal is bounded, so
`Device.signals` is a law for bounded fields only. What spreads by the rules of `IsSpreading` are
its limits. They are taken in two spaces: `Device.transport` is the law for square-integrable
fields, and `Device.transportAmounts` the one for fields with a finite amount, which is how cells
sense a signal. The second has the constant one, because transport brings no two amounts farther
apart. The constant of the first knows the least diffusivity and the time, and nothing of the flow.
Both laws depend on the clock as `IsClocked` asks.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ} {level : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {v T T₀ α β : ℝ} {u : ℝ → device.Flow} {p : ℝ → device.SoluteField}
  {g : ℝ → Lp ℝ 2 device.volume}

/-- **A device that carries a signal** at all times. -/
structure Device.Carries (device : Device σ) (level : ℝ → σ → ℝ)
    (D : ℝ → Lp ℝ ⊤ device.volume) (α β : ℝ) (u : ℝ → device.Flow) : Prop where
  /-- the device is bounded -/
  inside : Bornology.IsBounded device.Ω
  /-- the signal diffuses everywhere at all times -/
  diffuses : device.Diffuses univ D α β
  /-- the flow can be measured in time -/
  measurable : AEStronglyMeasurable u MeasureTheory.volume
  /-- the flow has a greatest energy -/
  bounded : ∃ U, ∀ t, ‖u t‖ ≤ U
  /-- no reservoir runs dry -/
  supplies : ∀ t, device.Supplies (u t).1
  /-- from any time on, the levels of the ports change in steps -/
  stepped : ∀ a T, 0 ≤ T → device.IsStepped {fun t => level (a + t)} T
  /-- no level is negative -/
  level_nonneg : ∀ t i, 0 ≤ level t i
  /-- there is a greatest level -/
  level_bounded : ∃ N, ∀ t i, level t i ≤ N

/-- What carries a signal does so from any time on. -/
theorem Device.Carries.later (carries : device.Carries level D α β u) (a : ℝ) :
    device.Carries (fun t => level (a + t)) (fun t => D (a + t)) α β fun t => u (a + t) where
  inside := carries.inside
  diffuses := carries.diffuses.later a
  measurable := carries.measurable.comp_measurePreserving (measurePreserving_add_left _ a)
  bounded := carries.bounded.imp fun _ le t => le _
  supplies _ := carries.supplies _
  stepped b T T_nonneg := by
    simp only [← add_assoc]
    exact carries.stepped (a + b) T T_nonneg
  level_nonneg _ := carries.level_nonneg _
  level_bounded := carries.level_bounded.imp fun _ le t => le _

/-- What carries a signal in one flow does so in every flow of limited energy that leaves no
reservoir to run dry. -/
theorem Device.Carries.in_flow (carries : device.Carries level D α β u) {u' : ℝ → device.Flow}
    (measurable : AEStronglyMeasurable u' MeasureTheory.volume) (bounded : ∃ U, ∀ t, ‖u' t‖ ≤ U)
    (supplies : ∀ t, device.Supplies (u' t).1) :
    device.Carries level D α β u' :=
  { carries with
    measurable := measurable
    bounded := bounded
    supplies := supplies }

/-- The signal diffuses over every stretch of time. -/
theorem Device.Carries.diffusing (carries : device.Carries level D α β u) (T : ℝ) :
    device.Diffuses (Icc 0 T) D α β :=
  carries.diffuses.mono (subset_univ _)

/-- It admits the signal in every flow. -/
theorem Device.Carries.admits (carries : device.Carries level D α β u) : device.Admits level where
  inside := carries.inside
  stepped T T_nonneg := by simpa only [zero_add] using carries.stepped 0 T T_nonneg
  level_bounded := carries.level_bounded.imp fun _ le t i =>
    (abs_of_nonneg (carries.level_nonneg t i)).trans_le (le t i)

/-- The flow is square-integrable in time. -/
theorem Device.Carries.memLp (carries : device.Carries level D α β u) (T : ℝ) :
    MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)) := by
  obtain ⟨U, u_le⟩ := carries.bounded
  exact .of_bound carries.measurable.restrict U (.of_forall u_le)

/-- **A loss is something made**, with the opposite sign. -/
theorem Device.IsCarried.shift [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T) (w : ℝ) :
    device.IsCarried level D (v + w) u T p fun t => w • (p t).fst + g t where
  continuousOn := signal.continuousOn
  bounded := signal.bounded
  square_integrable := signal.square_integrable
  mem := signal.mem
  supplies := signal.supplies
  weak φ test := by
    refine (signal.weak φ test).congr T_nonneg fun t _ => ?_
    have more : ∫ x, (w • (p t).fst + g t) x * φ x ∂device.volume =
        w * (∫ x, (p t).fst x * φ x ∂device.volume) + ∫ x, g t x * φ x ∂device.volume := by
      rw [← integral_const_mul, ← integral_add ((test.integrable_mul _).const_mul w)
        (test.integrable_mul _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (w • (p t).fst) (g t), Lp.coeFn_smul w (p t).fst] with x h₁ h₂
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
      ring
    rw [more]
    ring

/-! ### The laws of transport -/

/-- **The law of signals**: `y` is a signal that is lost at the rate `v` and made at the rate
`g`. -/
def Device.signals (device : Device σ) (level : ℝ → σ → ℝ)
    (D : ℝ → Lp ℝ ⊤ device.volume) (v : ℝ) (u : ℝ → device.Flow) :
    SpreadingLaw (Lp ℝ 2 device.volume) :=
  fun T g y => MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) ∧
    ∃ p, device.IsCarried level D v u T p g ∧ ∀ t ∈ Icc 0 T, (p t).fst = y t

variable [IsFiniteMeasure device.volume]

section Limits

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : Lp ℝ 2 device.volume →L[ℝ] F}
  {A : ℝ}

/-- **What is asked of a space in which signals are to spread**: they come near all of it, and near
starts and near rates give near signals, whatever diffusivity of at least `α` they have. -/
structure Device.IsMeasuredBy (device : Device σ) (α v : ℝ) (j : Lp ℝ 2 device.volume →L[ℝ] F)
    (T₀ A : ℝ) : Prop where
  /-- square-integrable fields come near all of it -/
  dense : DenseRange j
  /-- the constant is at least one -/
  one_le : 1 ≤ A
  /-- near starts and near rates give near signals -/
  near : ∀ {level : ℝ → σ → ℝ} {D : ℝ → Lp ℝ ⊤ device.volume} {β : ℝ} {u : ℝ → device.Flow} {T : ℝ}
    {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}, T ∈ Icc 0 T₀ →
    device.Diffuses (Icc 0 T) D α β →
    MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)) → device.IsCarried level D v u T p g →
    device.IsCarried level D v u T p' g' → MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
    MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T)) → ∀ t ∈ Icc 0 T,
      ‖j (p t).fst - j (p' t).fst‖ ≤
        A * (‖j (p 0).fst - j (p' 0).fst‖ + ∫ s in 0..t, ‖j (g s) - j (g' s)‖)

/-- **The limits of signals spread.** -/
theorem Device.Carries.isNearlySpreading (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v)
    (measured : device.IsMeasuredBy α v j T₀ A) :
    IsNearlySpreading (device.signals level D v u) j T₀ A where
  one_le := measured.one_le
  continuousOn := by
    rintro T g y ⟨-, p, signal, same⟩
    exact signal.continuousOn.congr fun t t_mem => (same t t_mem).symm
  square law := law.1
  exists_near := by
    intro T g T_mem square x ε ε_pos
    have dense : DenseRange (j.comp (boundedFields device.volume).subtypeL) :=
      measured.dense.comp (denseRange_boundedFields _) j.continuous
    obtain ⟨start, start_near⟩ := dense.exists_dist_lt x ε_pos
    obtain ⟨M, start_le⟩ := start.2
    obtain ⟨h, h_near⟩ := exists_simpleFunc_near dense square
      (by positivity : 0 < ε / (√T + 1))
    obtain ⟨G, h_le⟩ := (h.map fun f => f.2.choose).exists_forall_norm_le
    obtain ⟨N, level_le⟩ := carries.level_bounded
    have h_square := ((h.map (boundedFields device.volume).subtypeL).memLp_of_isFiniteMeasure 2
      (MeasureTheory.volume.restrict (Icc 0 T)))
    have stepped := carries.stepped 0 T T_mem.1
    simp only [zero_add] at stepped
    obtain ⟨p, signal, p_start⟩ := Device.exists_isCarried (N := N) (G := G) stepped
      carries.inside (carries.diffusing T) v_nonneg (carries.memLp T)
      (fun t _ => carries.supplies t)
      h_square
      (fun t i => (abs_of_nonneg (carries.level_nonneg t i)).trans_le (level_le t i))
      (.of_forall fun t _ => (h t).2.choose_spec.mono fun _ le =>
        le.trans ((le_abs_self _).trans (h_le t))) start_le
    refine ⟨_, fun t => (p t).fst, ⟨h_square, p, signal, fun _ _ => rfl⟩, ?_, ?_⟩
    · simp only [p_start]
      rw [← dist_eq_norm, dist_comm]
      exact start_near.le
    · refine (integral_norm_le_of_eLpNorm_le T_mem.1 ((j.comp_memLp' h_square).sub
        square).aestronglyMeasurable (by positivity) h_near).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  near := by
    rintro T g g' y y' T_mem ⟨square, p, signal, same⟩ ⟨square', p', signal', same'⟩ t t_mem
    have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_mem.1⟩
    rw [← same t t_mem, ← same' t t_mem, ← same 0 zero_mem, ← same' 0 zero_mem]
    exact measured.near T_mem (carries.diffusing T) (carries.memLp T) signal signal'
      square square' t t_mem
  mono := by
    rintro T T' g y ⟨square, p, signal, same⟩ T'_mem
    have sub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right T'_mem.2
    exact ⟨square.mono_measure (Measure.restrict_mono sub le_rfl), p, signal.mono T'_mem,
      fun t t_mem => same t (sub t_mem)⟩

/-- **By the clock** they do so as laws of spreading may. -/
theorem Device.Carries.isNearlyClocked (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v)
    (measured : device.IsMeasuredBy α v j T₀ A) :
    IsNearlyClocked (fun a => device.signals (fun t => level (a + t)) (fun t => D (a + t)) v
      fun t => u (a + t)) j T₀ A := by
  refine ⟨fun a => (carries.later a).isNearlySpreading v_nonneg measured, ?_, ?_⟩
  · rintro a T r g y ⟨square, p, signal, same⟩ r_mem
    refine ⟨memLp_later r_mem.1 (by rwa [add_sub_cancel]), fun t => p (t + r), ?_,
      fun t t_mem => same _ ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩⟩
    have moved (t : ℝ) : a + (t + r) = a + r + t := by ring
    have law := signal.later r_mem
    simp only [moved] at law
    exact law
  · intro b x ε ε_pos
    obtain ⟨U, u_le⟩ := carries.bounded
    obtain ⟨N, level_le⟩ := carries.level_bounded
    obtain ⟨x', x'_near⟩ := measured.dense.exists_dist_lt x (half_pos ε_pos)
    obtain ⟨η, η_pos, now, held, rate, K, moving, last⟩ :=
      (carries.stepped (b - 1) 1 zero_le_one).exists_last one_pos
    obtain ⟨η', η'_pos, settled⟩ := Device.exists_settled
      (carries.supplies 0).apart carries.inside carries.diffuses.pos v_nonneg U N moving 1 x'
        (by positivity : 0 < ε / (2 * (‖j‖ + 1)))
    refine ⟨min η η', by positivity, fun a a_mem => ?_⟩
    have r_nonneg : 0 ≤ b - a := sub_nonneg.mpr a_mem.2
    have levels (t : ℝ) (t_mem : t ∈ Ioo 0 (b - a)) :
        now (1 - (b - a) + t) = level (a + t) := by
      have at_time := last (1 - (b - a) + t)
        ⟨by linarith [a_mem.1, min_le_left η η', t_mem.1], by linarith [t_mem.2]⟩
      rw [← at_time]
      congr 1
      ring
    obtain ⟨p, signal, still⟩ := settled (b - a)
      ⟨r_nonneg, by linarith [a_mem.1, min_le_right η η']⟩ (fun t => D (a + t))
      ((carries.later a).diffusing _) (fun t => u (a + t))
      (carries.later a).measurable.restrict (fun _ => u_le _)
      (fun _ _ => carries.supplies _) fun t t_mem i => by
        rw [levels t t_mem, abs_of_nonneg (carries.level_nonneg _ i)]
        exact level_le _ i
    refine ⟨fun t => (p t).fst, ⟨memLp_const 0, p, signal.congr r_nonneg (fun _ _ => rfl)
      (.of_forall fun _ _ => rfl) ?_ (.of_forall fun _ _ => rfl), fun _ _ => rfl⟩,
      fun t t_mem => ?_⟩
    · have inner : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ b - a :=
        (Measure.ae_ne MeasureTheory.volume 0).and (Measure.ae_ne MeasureTheory.volume (b - a))
      filter_upwards [inner] with t t_ne t_mem
      exact levels t ⟨t_mem.1.lt_of_ne' t_ne.1, t_mem.2.lt_of_ne t_ne.2⟩
    · have moved : ‖j (p t).fst - j x'‖ ≤ ε / 2 := by
        rw [← map_sub]
        refine (j.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (still t t_mem)
          (norm_nonneg j)).trans ?_)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      rw [dist_comm, dist_eq_norm] at x'_near
      have := norm_sub_le_norm_sub_add_norm_sub (j (p t).fst) (j x') x
      linarith

end Limits

/-- **The law of transport** for square-integrable fields. -/
abbrev Device.transport (device : Device σ) (level : ℝ → σ → ℝ)
    (D : ℝ → Lp ℝ ⊤ device.volume) (v : ℝ) (u : ℝ → device.Flow) :
    SpreadingLaw (Lp ℝ 2 device.volume) :=
  limitLaw (device.signals level D v u) (.id ℝ _)

/-- **The law of transport for fields with a finite amount.** -/
abbrev Device.transportAmounts (device : Device σ) [IsFiniteMeasure device.volume]
    (level : ℝ → σ → ℝ) (D : ℝ → Lp ℝ ⊤ device.volume) (v : ℝ) (u : ℝ → device.Flow) :
    SpreadingLaw (AmountField device.volume) :=
  limitLaw (device.signals level D v u) (toAmount device.volume)

/-- **The constant** by which signals get farther apart in the square mean, in a time of at most
`T₀`. -/
noncomputable def growthConstant (α T₀ : ℝ) : ℝ := 2 * Real.exp (2 * α * |T₀|)

/-- Signals spread in the square mean. -/
theorem Device.isMeasuredBy_square (device : Device σ)
    (α_pos : 0 < α) (v_nonneg : 0 ≤ v) (T₀ : ℝ) :
    device.IsMeasuredBy α v (.id ℝ _) T₀ (growthConstant α T₀) where
  dense := denseRange_id
  one_le := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * α * |T₀|)
    unfold growthConstant
    linarith
  near T_mem diffuses u_square signal signal' g_square g'_square t t_mem := by
    refine (signal.norm_sub_le signal' diffuses v_nonneg u_square g_square g'_square t_mem).trans
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg t_mem.1 fun _ _ => norm_nonneg _)))
    unfold growthConstant
    gcongr
    exact T_mem.2.trans (le_abs_self _)

/-- **Transport brings no two amounts farther apart.** -/
theorem Device.isMeasuredBy_amount (device : Device σ) [IsFiniteMeasure device.volume]
    (v_nonneg : 0 ≤ v) (T₀ : ℝ) :
    device.IsMeasuredBy α v (toAmount device.volume) T₀ 1 where
  dense := denseRange_toAmount
  one_le := le_rfl
  near _ diffuses u_square signal signal' g_square g'_square _ t_mem := by
    rw [one_mul]
    exact signal.norm_toAmount_sub_le signal' diffuses v_nonneg u_square g_square g'_square t_mem

namespace Device.Carries

/-- **Square-integrable fields spread**, with a constant that knows nothing of the flow. -/
theorem isSpreading (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v) (T₀ : ℝ) :
    IsSpreading (device.transport level D v u) T₀ (growthConstant α T₀) :=
  isSpreading_limitLaw (carries.isNearlySpreading v_nonneg
    (device.isMeasuredBy_square carries.diffuses.pos v_nonneg T₀))

/-- **By the clock** they do so as laws of spreading may. -/
theorem isClocked (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v) (T₀_pos : 0 < T₀) :
    IsClocked (fun a => device.transport (fun t => level (a + t)) (fun t => D (a + t)) v
      fun t => u (a + t)) T₀
      (growthConstant α T₀) :=
  isClocked_limitLaw (carries.isNearlyClocked v_nonneg
    (device.isMeasuredBy_square carries.diffuses.pos v_nonneg T₀)) T₀_pos

/-- **Fields with a finite amount spread**, with the constant one. -/
theorem isSpreading_amounts (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v) :
    IsSpreading (device.transportAmounts level D v u) T₀ 1 :=
  isSpreading_limitLaw (carries.isNearlySpreading v_nonneg
    (device.isMeasuredBy_amount v_nonneg T₀))

/-- **By the clock** they do so as laws of spreading may. -/
theorem isClocked_amounts (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v)
    (T₀_pos : 0 < T₀) : IsClocked (fun a => device.transportAmounts (fun t => level (a + t))
      (fun t => D (a + t)) v fun t => u (a + t)) T₀ 1 :=
  isClocked_limitLaw (carries.isNearlyClocked v_nonneg
    (device.isMeasuredBy_amount v_nonneg T₀)) T₀_pos

/-- **A signal obeys the law of transport**, for the rate at which it is made. -/
theorem law_signal (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v)
    (signal : device.IsCarried level D v u T p g)
    (square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    device.transport level D v u T g fun t => (p t).fst :=
  limitLaw_of_law (carries.isNearlySpreading v_nonneg
    (device.isMeasuredBy_square carries.diffuses.pos v_nonneg T))
      ⟨square, p, signal, fun _ _ => rfl⟩

/-- **Its amount** does so too. -/
theorem law_amount (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v)
    (signal : device.IsCarried level D v u T p g)
    (square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    device.transportAmounts level D v u T (fun t => toAmount _ (g t))
      fun t => toAmount _ (p t).fst :=
  limitLaw_of_law (carries.isNearlySpreading v_nonneg
    (device.isMeasuredBy_amount v_nonneg T))
      ⟨square, p, signal, fun _ _ => rfl⟩

end Device.Carries

/-! ### Signals are not negative -/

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
theorem Device.Carries.nonneg (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v)
    (T_nonneg : 0 ≤ T) {g y : ℝ → AmountField device.volume}
    (law : device.transportAmounts level D v u T g y) (start : 0 ≤ y 0)
    (made : ∀ t ∈ Icc 0 T, 0 ≤ g t) : ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  intro t t_mem
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  have none {x : AmountField device.volume} (x_nonneg : 0 ≤ x) : ‖(-x)⁺‖ = 0 := by
    rw [posPart_eq_zero.mpr (neg_nonpos.mpr x_nonneg), norm_zero]
  suffices zero : ‖(-y t)⁺‖ = 0 from
    neg_nonpos.mp (posPart_eq_zero.mp (norm_eq_zero.mp zero))
  refine le_antisymm (le_of_forall_pos_le_add fun ε ε_pos => ?_) (norm_nonneg _)
  obtain ⟨h, x, ⟨h_square, p, signal, same⟩, -, x_near, h_near⟩ := law.near (ε / 3) (by positivity)
  have less := signal.excess_neg_le (carries.diffusing T) v_nonneg (carries.memLp T)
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
