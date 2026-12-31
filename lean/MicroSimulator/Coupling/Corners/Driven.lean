module

public import MicroSimulator.Coupling.Corners.SignalError /- IsDrivenSignal -/
public import MicroSimulator.Flow.Steady.InFluid /- inFluid -/
public import MicroSimulator.Transport.Signals.Carried /- IsCarried -/

/-!
# A signal that a flow carries is driven

The weak equation of a signal, `Device.IsCarried`, states apart what diffusion does, what the flow
does, and what is made. The scheme is compared with one field that does all of it,
`Device.IsDrivenSignal`: its value is what is made, less what runs over with the reservoirs, and in
place of a gradient it has the flux. Where the levels change at a bounded rate, a signal that is
carried is driven by such a field, `Device.IsCarried.exists_isDrivenSignal`. Only the flow within
the fluid matters to it, `Device.IsDrivenSignal.inFluid`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {T α β : ℝ} {u : ℝ → device.Flow} {p : ℝ → device.SoluteField}
  {g : ℝ → Lp ℝ 2 device.volume}

/-- **A signal that is carried is driven**, by a field whose value is what is made of it, less what
runs over. -/
theorem IsCarried.exists_isDrivenSignal (signal : device.IsCarried level D 0 u T p g)
    (apart : device.reservoirs.AreApart) (T_nonneg : 0 ≤ T)
    (diffuses : device.Diffuses (Icc 0 T) D α β)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    {v : ℝ → device.VelocityField} (v_continuous : ContinuousOn v (Icc 0 T))
    (v_eq : ∀ t ∈ Icc 0 T, (v t).fst = (u t).1) {𝒟 : ℝ → ℝ³ → ℝ}
    (𝒟_continuous : ContinuousOn (fun z : ℝ × ℝ³ => 𝒟 z.1 z.2) (Icc 0 T ×ˢ closure device.Ω))
    (𝒟_eq : ∀ t ∈ Icc 0 T, D t =ᵐ[MeasureTheory.volume.restrict device.Ω] 𝒟 t)
    (level_eq : ∀ t ∈ Icc 0 T, level' t = level t)
    (lipschitz : ∃ C : ℝ≥0, ∀ i, LipschitzWith C fun t => level' t i)
    (unused : ∃ numbers : Finset σ, ∀ i ∉ numbers, ∀ t, level' t i = 0) {M : ℝ}
    (le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M) :
    ∃ E : ℝ → device.SoluteField, (∀ t ∈ Icc 0 T, (E t).fst =ᵐ[device.volume] fun x =>
      g t x - device.overflow (u t).1 x * (p t).fst x) ∧
        device.IsDrivenSignal T M level' v 𝒟 p E := by
  classical
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  -- what runs over, at every time
  let lost (t : ℝ) (x : ℝ³) : ℝ := (p t).fst x * (device.current (u t).1).fst x
  have lost_mem (t) (t_mem : t ∈ Icc 0 T) : MemLp (lost t) 2 device.volume := by
    refine MemLp.of_le_mul (c := M) (Lp.memLp (device.current (u t).1).fst)
      ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [le t t_mem] with x small
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right small (norm_nonneg _)
  let K (t : ℝ) : Lp ℝ 2 device.volume :=
    if mem : MemLp (lost t) 2 device.volume then mem.toLp else 0
  have K_eq (t) (t_mem : t ∈ Icc 0 T) : K t =ᵐ[device.volume] lost t := by
    simp only [K, dite_eq_left (lost_mem t t_mem)]
    exact (lost_mem t t_mem).coeFn_toLp
  have K_same : ∀ᵐ t, t ∈ Icc 0 T → (F t).fst = K t := by
    filter_upwards [flux.eq] with t moved t_mem
    exact Lp.ext ((moved t_mem).fst.trans (K_eq t t_mem).symm)
  let q (t : ℝ) : Lp ℝ³ 2 device.volume :=
    device.inFluid ((F t).snd - device.dim (D t) (p t).snd)
  have q_square : MemLp q 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    device.inFluid.comp_memLp' ((device.fieldSlope.comp_memLp' flux.square).sub
      (diffuses.memLp_dim (device.fieldSlope.comp_memLp' signal.square_integrable)))
  have made_square : MemLp (fun t => g t + K t) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    g_square.add ((device.fieldValue.comp_memLp' flux.square).ae_eq
      ((ae_restrict_iff' measurableSet_Icc).mpr K_same))
  let pair := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 device.volume)
    (Lp ℝ³ 2 device.volume)).symm.toContinuousLinearMap
  have square : MemLp (fun t => (WithLp.toLp 2 (g t + K t, q t) : device.SoluteField)) 2
      (MeasureTheory.volume.restrict (Icc 0 T)) := by
    refine (((pair.comp (.inl ℝ _ _)).comp_memLp' made_square).add
      ((pair.comp (.inr ℝ _ _)).comp_memLp' q_square)).ae_eq (.of_forall fun t => ?_)
    change pair (g t + K t, 0) + pair (0, q t) = pair (g t + K t, q t)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨fun t => WithLp.toLp 2 (g t + K t, q t), fun t t_mem => ?_, {
    lipschitz := lipschitz
    unused := unused
    square := signal.square_integrable
    drive_square := square
    mem := ?_
    le := le
    law := ?_
    carries := ?_
    levels := .of_forall fun t _ => ?_
    continuous_u := v_continuous
    continuous_𝒟 := 𝒟_continuous }⟩
  · filter_upwards [Lp.coeFn_add (g t) (K t), K_eq t t_mem,
      Lp.coeFn_neg (device.overflow (u t).1)] with x sum same negative
    change (g t + K t : Lp ℝ 2 device.volume) x = _
    rw [sum, Pi.add_apply, same]
    simp only [lost]
    rw [fst_current, negative, Pi.neg_apply]
    ring
  · filter_upwards [signal.mem] with t stands t_mem
    rw [level_eq t t_mem]
    exact stands t_mem
  · refine (signal.isWeakLaw T_nonneg diffuses flux g_square).congr_rate T_nonneg ?_
    filter_upwards [K_same] with t same t_mem
    ext φ
    have level : device.inFluid φ.1.snd = φ.1.snd := by
      refine inFluid_eq_self (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
      · filter_upwards [ae_restrict_mem device.open_Ω.measurableSet] with x x_mem outside
        exact absurd x_mem outside
      · filter_upwards [mem_levelFields.mp (solutes_subset_levelFields apart 0 φ.2)] with x flat _
        exact flat
    change ⟪g t, φ.1.fst⟫ - (⟪device.dim (D t) (p t).snd, φ.1.snd⟫ + 0 * ⟪(p t).fst, φ.1.fst⟫) +
      (⟪(F t).fst, φ.1.fst⟫ + ⟪(F t).snd, φ.1.snd⟫) = ⟪g t + K t, φ.1.fst⟫ + ⟪q t, φ.1.snd⟫
    simp only [q]
    rw [← same t_mem, inner_add_left, inner_inFluid, level, inner_sub_left]
    ring
  · filter_upwards [flux.eq] with t moved t_mem
    filter_upwards [inFluid_ae_eq ((F t).snd - device.dim (D t) (p t).snd),
      ae_mono device.restrict_le_volume (moved t_mem).snd,
      ae_mono device.restrict_le_volume (Lp.coeFn_sub (F t).snd (device.dim (D t) (p t).snd)),
      ae_mono device.restrict_le_volume (coeFn_dim (D t) (p t).snd),
      𝒟_eq t t_mem] with
        x inside carried difference slowed same
    change q t x = _
    rw [inside, difference, Pi.sub_apply, carried, slowed, same, v_eq t t_mem]
  · refine mem_levelFields.mpr ?_
    filter_upwards [ae_mono (Measure.le_add_left le_rfl) (coeFn_inFluid
      ((F t).snd - device.dim (D t) (p t).snd)), device.ae_reservoirs_notMem] with x cut outside
    exact cut.trans (indicator_of_notMem outside _)

/-- **A signal is driven by the flow within the fluid.** -/
theorem IsDrivenSignal.inFluid {M : ℝ} {v : ℝ → device.VelocityField} {𝒟 : ℝ → ℝ³ → ℝ}
    {E : ℝ → device.SoluteField} (signal : device.IsDrivenSignal T M level v 𝒟 p E) :
    device.IsDrivenSignal T M level
      (fun t => WithLp.toLp 2 (device.inFluid (v t).fst, (v t).snd)) 𝒟 p E :=
  { signal with
    carries := by
      filter_upwards [signal.carries] with t carries t_mem
      filter_upwards [carries t_mem, inFluid_ae_eq (v t).fst] with x carried same
      rw [carried]
      exact congrArg (fun y => (p t).fst x • y - 𝒟 t x • (p t).snd x) same.symm
    continuous_u := (WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
      ((device.inFluid.continuous.comp_continuousOn
        ((WithLp.continuous_fst 2 _ _).comp_continuousOn signal.continuous_u)).prodMk
          ((WithLp.continuous_snd 2 _ _).comp_continuousOn signal.continuous_u)) }

end MicroSimulator.Device
