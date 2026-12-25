module

public import MicroSimulator.Device.Channel /- exists_cutoff -/
public import MicroSimulator.Transport.Signals.Compared /- excess_le_of_isWeakLaw -/

/-!
# Signals stay within bounds

Diffusion evens a signal out and a flow moves it, so it does not rise above what it was at the
start, what stands in the ports, and what is made of it. `le_of_isWeakLaw` says this with a bound
`m(t)` that may grow in time: if the start and the ports are below it, and it grows at least as fast
as anything is made at any place, then the signal is below it at almost every place.

The proof takes the uniform concentration `m(t)` from the signal and shows that no excess is left.
It needs the device to be bounded, so that a uniform concentration has a finite amount, and it needs
the flow to make nothing of a uniform concentration. What is fed to a reservoir only thins one.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {level : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {v T α β : ℝ} {u : ℝ → device.Flow} {p : ℝ → device.SoluteField}
  {g : ℝ → Lp ℝ 2 device.volume} {F : ℝ → device.SoluteField}

variable [IsFiniteMeasure device.volume]

/-! ### Uniform concentrations -/

variable (device) in
/-- **A uniform concentration**, with its gradient, which is zero. -/
def standing : ℝ →L[ℝ] device.SoluteField :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ((memLp_const (1 : ℝ)).toLp, 0))

/-- It stands at one level everywhere. -/
theorem coeFn_standing (M : ℝ) : (device.standing M).fst =ᵐ[device.volume] fun _ => M := by
  filter_upwards [Lp.coeFn_smul M ((memLp_const (1 : ℝ)).toLp : Lp ℝ 2 device.volume),
    (memLp_const (1 : ℝ)).coeFn_toLp (p := 2) (μ := device.volume)] with x scaled one
  refine scaled.trans ?_
  rw [Pi.smul_apply, one, smul_eq_mul, mul_one]

/-- It has no gradient. -/
theorem snd_standing (M : ℝ) : (device.standing M).snd = 0 :=
  smul_zero M

/-- It stands at that level in every port of a bounded device. -/
theorem standing_mem (bounded : Bornology.IsBounded device.Ω) (M : ℝ) :
    device.standing M ∈ device.solutes fun _ => M := by
  obtain ⟨χ, smooth, compact, one⟩ := exists_cutoff bounded.closure
  have near (x : ℝ³) (x_mem : x ∈ closure device.Ω) : (fun y => M * χ y) =ᶠ[𝓝 x] fun _ => M := by
    filter_upwards [one x x_mem] with y one
    rw [one, mul_one]
  refine subset_closure ⟨fun x => M * χ x, .of_const (contDiff_const.mul smooth) compact.mul_left
    fun i => eventually_nhdsSet_iff_forall.mpr fun x x_mem =>
      near x (frontier_subset_closure (device.port_subset i x_mem)), ?_, ?_⟩
  · filter_upwards [coeFn_standing (device := device) M, device.ae_closure] with x value x_mem
    exact value.trans (near x x_mem).self_of_nhds.symm
  · rw [snd_standing]
    filter_upwards [Lp.coeFn_zero ℝ³ 2 device.volume, device.ae_closure] with x zero x_mem
    refine zero.trans ?_
    rw [(near x x_mem).gradient_eq]
    exact (gradient_const x M).symm

/-- A field below a uniform concentration exceeds it nowhere. -/
theorem excess_eq_zero {f : Lp ℝ 2 device.volume} :
    excess f = 0 ↔ ∀ᵐ x ∂device.volume, f x ≤ 0 := by
  refine (integral_eq_zero_iff_of_nonneg (f := fun x => max (f x) 0) (fun _ => le_max_right _ _)
    (integrable_field f).pos_part).trans (eventually_congr (.of_forall fun x => ?_))
  exact max_eq_right_iff

/-- Limits of fields that stay within a bound stay within it. -/
theorem isClosed_abs_le (M : ℝ) :
    IsClosed {f : Lp ℝ 2 device.volume | ∀ᵐ x ∂device.volume, |f x| ≤ M} := by
  have same : {f : Lp ℝ 2 device.volume | ∀ᵐ x ∂device.volume, |f x| ≤ M} =
      {f | |f| ≤ (device.standing M).fst} := by
    ext f
    refine Iff.trans ?_ (Lp.coeFn_le _ _)
    change (∀ᵐ x ∂device.volume, |f x| ≤ M) ↔
      ∀ᵐ x ∂device.volume, |f| x ≤ (device.standing M).fst x
    refine eventually_congr ?_
    filter_upwards [Lp.coeFn_abs f, coeFn_standing (device := device) M] with x size stands
    rw [size, stands]
  rw [same]
  exact isClosed_le (continuous_id.sup continuous_neg) continuous_const

/-! ### The bound -/

/-- **What a flow does to a uniform concentration.** -/
theorem isMoved_standing (M : ℝ) (u : device.Flow) :
    IsMoved (device.standing M).fst u (M • device.current u.1) where
  fst := by
    filter_upwards [Lp.coeFn_smul M (device.current u.1).fst,
      coeFn_standing (device := device) M] with x scaled stands
    rw [stands]
    exact scaled
  snd := by
    filter_upwards [Lp.coeFn_smul M u.1, coeFn_standing (device := device) M] with x scaled stands
    rw [stands]
    refine Eq.trans ?_ scaled
    change (M • (device.current u.1).snd) x = _
    rw [snd_current]

/-- **A signal less a uniform concentration** `m(t)` that changes at the rate `G` obeys the weak
law of a signal, of which less is made. -/
theorem isWeakLaw_sub_standing (T_nonneg : 0 ≤ T) (apart : device.reservoirs.AreApart)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    {m G : ℝ → ℝ} (m_law : Integrates T m G)
    (G_square : MemLp G 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    IsWeakLaw device.value T (fun t => (p t - device.standing (m t)).fst)
      (device.rate D v (fun t => p t - device.standing (m t))
        (fun t => g t - ((device.standing (G t + v * m t)).fst + m t • device.renewal))
          fun t => F t - m t • device.current (u t).1) := by
  let one : Lp ℝ 2 device.volume := (device.standing 1).fst
  have standing_eq (M : ℝ) : (device.standing M).fst = M • one := by
    have := congrArg WithLp.fst (device.standing.map_smul M 1)
    rwa [smul_eq_mul, mul_one] at this
  let made : ℝ →L[ℝ] device.differences →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (device.gift one)
  have uniform : IsWeakLaw device.value T (fun t => (device.standing (m t)).fst)
      fun t => made (G t) := by
    refine ⟨?_, made.comp_memLp' G_square, fun φ => ?_⟩
    · exact (WithLp.continuous_fst 2 _ _).comp_continuousOn
        (device.standing.continuous.comp_continuousOn (m_law.continuousOn T_nonneg))
    · refine (m_law.map ((ContinuousLinearMap.id ℝ ℝ).smulRight ⟪one, φ.1.fst⟫)).congr_ae T_nonneg
        (fun t _ => ?_) (.of_forall fun _ _ => rfl)
      rw [standing_eq, real_inner_smul_left]
      rfl
  have both := law.sub uniform
  have same : (fun t => device.rate D v p g F t - made (G t)) =
      device.rate D v (fun t => p t - device.standing (m t))
        (fun t => g t - ((device.standing (G t + v * m t)).fst + m t • device.renewal))
          fun t => F t - m t • device.current (u t).1 := by
    funext t
    refine ContinuousLinearMap.ext fun φ => ?_
    have fed := Flow.inner_current apart (u t) φ
    have flat : (p t - device.standing (m t)).snd = (p t).snd := by
      change (p t).snd - (device.standing (m t)).snd = _
      rw [snd_standing, sub_zero]
    have less : (p t - device.standing (m t)).fst = (p t).fst - m t • one := by
      rw [← standing_eq]
      rfl
    change ⟪g t, φ.1.fst⟫ - (⟪device.dim (D t) (p t).snd, φ.1.snd⟫ + v * ⟪(p t).fst, φ.1.fst⟫) +
        ⟪F t, φ.1⟫ - G t * ⟪one, φ.1.fst⟫ =
      ⟪g t - ((device.standing (G t + v * m t)).fst + m t • device.renewal), φ.1.fst⟫ -
        (⟪device.dim (D t) (p t - device.standing (m t)).snd, φ.1.snd⟫ +
          v * ⟪(p t - device.standing (m t)).fst, φ.1.fst⟫) +
        ⟪F t - m t • device.current (u t).1, φ.1⟫
    rw [flat, less, standing_eq, inner_sub_left, inner_sub_left, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, fed]
    ring
  rw [same] at both
  exact both

/-- **A signal stays below** a bound `m(t)` that its start and its levels are below, and that grows
at the rate `G`, where no more is made of the signal at any place. -/
theorem le_of_isWeakLaw (bounded : Bornology.IsBounded device.Ω)
    (diffuses : device.Diffuses (Icc 0 T) D α β) (v_nonneg : 0 ≤ v)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    (flux : IsFlux T u p F) (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u t).1)
    (square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t)) {m G : ℝ → ℝ}
    (m_law : Integrates T m G)
    (G_square : MemLp G 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (m_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ m t) (level_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ i, level t i ≤ m t)
    (start_le : ∀ᵐ x ∂device.volume, (p 0).fst x ≤ m 0)
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ x ∂device.volume, g t x ≤ G t) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ∀ᵐ x ∂device.volume, (p t).fst x ≤ m t := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have m_continuous := m_law.continuousOn T_nonneg
  obtain ⟨B, m_le⟩ := isCompact_Icc.exists_bound_of_continuousOn m_continuous
  have m_measurable : AEStronglyMeasurable m (MeasureTheory.volume.restrict (Icc 0 T)) :=
    m_continuous.aestronglyMeasurable measurableSet_Icc
  have m_square : MemLp m 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    .of_bound m_measurable B ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall m_le))
  -- the uniform concentration as a signal, and its flux
  have carried : IsFlux T u (fun t => device.standing (m t))
      fun t => m t • device.current (u t).1 := by
    have current_square := memLp_current (device := device) u_square
    refine ⟨(current_square.norm.const_mul B).of_le_mul (c := 1)
      (m_measurable.smul current_square.aestronglyMeasurable) ?_,
        .of_forall fun t _ => isMoved_standing (m t) (u t)⟩
    refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem => ?_)
    rw [one_mul, norm_smul]
    exact (mul_le_mul_of_nonneg_right (m_le t t_mem) (norm_nonneg _)).trans (le_abs_self _)
  have less_square : MemLp (fun t => g t - ((device.standing (G t + v * m t)).fst +
      m t • device.renewal)) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    g_square.sub (((device.fieldValue.comp device.standing).comp_memLp'
      (G_square.add (m_square.const_mul v))).add
        (((ContinuousLinearMap.id ℝ ℝ).smulRight device.renewal).comp_memLp' m_square))
  have most := excess_le_of_isWeakLaw diffuses v_nonneg
    (isWeakLaw_sub_standing (u := u) T_nonneg (supplies t t_mem).apart law m_law G_square)
    (flux.sub carried) supplies (square.sub (device.standing.comp_memLp' m_square)) (by
      filter_upwards [mem, level_le] with s s_mem s_le s_in
      exact ⟨_, Device.sub_mem (s_mem s_in) (standing_mem bounded (m s)),
        fun i => sub_nonpos.mpr (s_le s_in i)⟩) less_square t_mem
  have start_zero : excess (p 0 - device.standing (m 0)).fst = 0 := by
    refine excess_eq_zero.mpr ?_
    filter_upwards [start_le, coeFn_standing (device := device) (m 0),
      Lp.coeFn_sub (p 0).fst (device.standing (m 0)).fst] with x le stands difference
    refine difference.trans_le ?_
    rw [Pi.sub_apply, stands]
    exact sub_nonpos.mpr le
  have made_zero : ∫ s in 0..t, excess (g s -
      ((device.standing (G s + v * m s)).fst + m s • device.renewal)) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [g_le] with s s_le s_mem
    rw [uIoc_of_le t_mem.1] at s_mem
    have s_in : s ∈ Icc 0 T := ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩
    refine excess_eq_zero.mpr ?_
    filter_upwards [s_le s_in, coeFn_standing (device := device) (G s + v * m s),
      Lp.coeFn_sub (g s) ((device.standing (G s + v * m s)).fst + m s • device.renewal),
      Lp.coeFn_add (device.standing (G s + v * m s)).fst (m s • device.renewal),
      Lp.coeFn_smul (m s) device.renewal,
      (Lp.coeFn_nonneg _).mpr (renewal_nonneg (device := device))]
      with x le stands difference sum scaled fed
    rw [difference, Pi.sub_apply, sum, Pi.add_apply, stands, scaled]
    have : 0 ≤ (m s • ⇑device.renewal) x := mul_nonneg (m_nonneg s s_in) fed
    linarith [mul_nonneg v_nonneg (m_nonneg s s_in)]
  rw [start_zero, made_zero, add_zero] at most
  filter_upwards [excess_eq_zero.mp (le_antisymm most (excess_nonneg _)),
    coeFn_standing (device := device) (m t), Lp.coeFn_sub (p t).fst (device.standing (m t)).fst]
    with x le stands difference
  have := difference.symm.trans_le le
  rw [Pi.sub_apply, stands] at this
  exact sub_nonpos.mp this

/-- **A signal stays within** a bound `m(t)` that its start and its levels are within, and that
grows at the rate `G`, where no more is made or taken of the signal at any place. -/
theorem abs_le_of_isWeakLaw (bounded : Bornology.IsBounded device.Ω)
    (diffuses : device.Diffuses (Icc 0 T) D α β) (v_nonneg : 0 ≤ v)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    (flux : IsFlux T u p F) (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u t).1)
    (square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t)) {m G : ℝ → ℝ}
    (m_law : Integrates T m G)
    (G_square : MemLp G 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (m_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (level_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ i, |level t i| ≤ m t)
    (start_le : ∀ᵐ x ∂device.volume, |(p 0).fst x| ≤ m 0)
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ x ∂device.volume, |g t x| ≤ G t) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) : ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ m t := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have none := isCarried_none (device := device) (D := D) (v := v) (u := u) supplies
  have nothing : IsFlux T u (fun _ => (0 : device.SoluteField)) fun _ => 0 := by
    refine ⟨MemLp.zero', .of_forall fun t _ => ⟨?_, ?_⟩⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x value
      have value : (0 : device.SoluteField).fst x = 0 := value
      rw [value, zero_smul]
    · filter_upwards [Lp.coeFn_zero ℝ³ 2 device.volume, Lp.coeFn_zero ℝ 2 device.volume]
        with x zero value
      have value : (0 : device.SoluteField).fst x = 0 := value
      rw [value, zero_smul]
      exact zero
  have above := le_of_isWeakLaw bounded diffuses v_nonneg law flux supplies square u_square
    g_square mem m_law G_square m_nonneg (by
      filter_upwards [level_le] with s le s_mem i
      exact (le_abs_self _).trans (le s_mem i)) (start_le.mono fun _ => (le_abs_self _).trans) (by
      filter_upwards [g_le] with s le s_mem
      exact (le s_mem).mono fun _ => (le_abs_self _).trans) t_mem
  have below := le_of_isWeakLaw (level := fun t => 0 - level t) bounded diffuses v_nonneg
    (isWeakLaw_sub (none.isWeakLaw T_nonneg diffuses nothing MemLp.zero') law) (nothing.sub flux)
    supplies (MemLp.zero'.sub square) u_square (MemLp.zero'.sub g_square) (by
      filter_upwards [mem] with s s_mem s_in
      exact Device.sub_mem device.differences.zero_mem (s_mem s_in)) m_law G_square m_nonneg (by
      filter_upwards [level_le] with s le s_mem i
      rw [Pi.sub_apply, Pi.zero_apply, zero_sub]
      exact (neg_le_abs _).trans (le s_mem i)) (by
      filter_upwards [start_le, Lp.coeFn_neg (p 0).fst] with x le negative
      have same : (0 - p 0).fst = -(p 0).fst := congrArg WithLp.fst (zero_sub (p 0))
      rw [same, negative]
      exact (neg_le_abs _).trans le) (by
      filter_upwards [g_le] with s le s_mem
      filter_upwards [le s_mem, Lp.coeFn_neg (g s)] with x le negative
      rw [zero_sub, negative]
      exact (neg_le_abs _).trans le) t_mem
  filter_upwards [above, below, Lp.coeFn_neg (p t).fst] with x first second negative
  have same : (0 - p t).fst = -(p t).fst := congrArg WithLp.fst (zero_sub (p t))
  rw [same, negative, Pi.neg_apply] at second
  exact abs_le.mpr ⟨by linarith, first⟩

/-- **A signal stays within** a bound that its start and its levels are within, but for what is
made of it. -/
theorem IsCarried.abs_le (signal : device.IsCarried level D v u T p g)
    (bounded : Bornology.IsBounded device.Ω) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {m G : ℝ → ℝ}
    (m_law : Integrates T m G)
    (G_square : MemLp G 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (m_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (level_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ i, |level t i| ≤ m t)
    (start_le : ∀ᵐ x ∂device.volume, |(p 0).fst x| ≤ m 0)
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ x ∂device.volume, |g t x| ≤ G t) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) : ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ m t := by
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  exact abs_le_of_isWeakLaw bounded diffuses v_nonneg
    (signal.isWeakLaw (t_mem.1.trans t_mem.2) diffuses flux g_square) flux signal.supplies
    signal.square_integrable u_square g_square signal.mem m_law G_square m_nonneg level_le
    start_le g_le t_mem

/-- **Signals in one flow whose levels differ by at most `m`** differ by no more themselves, at any
place, if they start alike and as much is made of both. -/
theorem IsCarried.abs_sub_le {level' : ℝ → σ → ℝ} {p' : ℝ → device.SoluteField}
    (signal : device.IsCarried level D v u T p g) (signal' : device.IsCarried level' D v u T p' g)
    (bounded : Bornology.IsBounded device.Ω) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {m : ℝ} (m_nonneg : 0 ≤ m)
    (level_near : ∀ t ∈ Icc 0 T, ∀ i, |level t i - level' t i| ≤ m)
    (start : (p 0).fst = (p' 0).fst) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ∀ᵐ x ∂device.volume, |((p t).fst - (p' t).fst) x| ≤ m := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨F', flux'⟩ := signal'.exists_isFlux u_square
  have none : ∀ᵐ x ∂device.volume, |(0 : Lp ℝ 2 device.volume) x| ≤ 0 :=
    (Lp.coeFn_zero ℝ 2 device.volume).mono fun x zero => by rw [zero, Pi.zero_apply, abs_zero]
  refine abs_le_of_isWeakLaw bounded diffuses v_nonneg (isWeakLaw_sub
    (signal.isWeakLaw T_nonneg diffuses flux g_square)
    (signal'.isWeakLaw T_nonneg diffuses flux' g_square))
    (flux.sub flux') signal.supplies (signal.square_integrable.sub signal'.square_integrable)
    u_square (g_square.sub g_square) (level := fun t => level t - level' t) ?_
    (integrates_const T m) (memLp_const 0) (fun _ _ => m_nonneg) (.of_forall level_near) ?_
    (.of_forall fun t _ => ?_) t_mem
  · filter_upwards [signal.mem, signal'.mem] with t first second t_mem
    exact Device.sub_mem (first t_mem) (second t_mem)
  · change ∀ᵐ x ∂device.volume, |((p 0).fst - (p' 0).fst) x| ≤ m
    rw [start, sub_self]
    exact none.mono fun _ le => le.trans m_nonneg
  · rw [sub_self]
    exact none

/-- **A signal stays below** a bound that its start and its levels are below, but for what is made
of it. -/
theorem IsCarried.le (signal : device.IsCarried level D v u T p g)
    (bounded : Bornology.IsBounded device.Ω) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {m G : ℝ → ℝ}
    (m_law : Integrates T m G)
    (G_square : MemLp G 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (m_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (level_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ i, level t i ≤ m t)
    (start_le : ∀ᵐ x ∂device.volume, (p 0).fst x ≤ m 0)
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ x ∂device.volume, g t x ≤ G t) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) : ∀ᵐ x ∂device.volume, (p t).fst x ≤ m t := by
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  exact le_of_isWeakLaw bounded diffuses v_nonneg
    (signal.isWeakLaw (t_mem.1.trans t_mem.2) diffuses flux g_square) flux signal.supplies
    signal.square_integrable u_square g_square signal.mem m_law G_square m_nonneg level_le
    start_le g_le t_mem

end MicroSimulator.Device
