module

public import MicroSimulator.Coupling.Corners.SignalError /- IsDrivenSignal -/
public import MicroSimulator.Transport.Signals.Carried /- IsCarried -/

/-!
# A signal that a flow carries is driven

The weak equation of a signal, `Device.IsCarried`, states apart what diffusion does, what the flow
does, and what is made. The scheme is compared with one field that does all of it,
`Device.IsDrivenSignal`: its value is what is made, and in place of a gradient it has the flux.
Where no port opens onto a reservoir and the levels change at a bounded rate, a signal that is
carried is driven by such a field, `Device.IsCarried.exists_isDrivenSignal`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {T α β : ℝ} {u : ℝ → device.Flow} {p : ℝ → device.SoluteField}
  {g : ℝ → Lp ℝ 2 device.volume}

/-- Without reservoirs nothing runs over. -/
theorem current_fst_of_alone (alone : device.reservoirs = .none device.port)
    (u : Lp ℝ³ 2 device.volume) : (device.current u).fst = 0 := by
  have none : device.reservoirs.held = ∅ := by rw [alone]; rfl
  have draws : device.draw u = 0 := by simp [draw, none]
  have fed : device.renewal = 0 := by simp [renewal, none]
  change device.draw u - device.renewal = 0
  rw [draws, fed, sub_zero]

/-- **A signal that is carried is driven**, by a field whose value is what is made of it. -/
theorem IsCarried.exists_isDrivenSignal (signal : device.IsCarried level D 0 u T p g)
    (alone : device.reservoirs = .none device.port) (T_nonneg : 0 ≤ T)
    (diffuses : device.Diffuses (Icc 0 T) D α β)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    {v : ℝ → device.VelocityField} (v_continuous : ContinuousOn v (Icc 0 T))
    (v_eq : ∀ t ∈ Icc 0 T, (v t).fst = (u t).1) {𝒟 : ℝ → ℝ³ → ℝ}
    (𝒟_continuous : ContinuousOn (fun z : ℝ × ℝ³ => 𝒟 z.1 z.2) (Icc 0 T ×ˢ closure device.Ω))
    (𝒟_eq : ∀ t ∈ Icc 0 T, D t =ᵐ[device.volume] 𝒟 t)
    (level_eq : ∀ t ∈ Icc 0 T, level' t = level t)
    (lipschitz : ∃ C : ℝ≥0, ∀ i, LipschitzWith C fun t => level' t i)
    (unused : ∃ numbers : Finset σ, ∀ i ∉ numbers, ∀ t, level' t i = 0) {M : ℝ}
    (le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M) :
    ∃ E : ℝ → device.SoluteField, (∀ t, (E t).fst = g t) ∧
      device.IsDrivenSignal T M level' v 𝒟 p E := by
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  let q (t : ℝ) : Lp ℝ³ 2 device.volume := (F t).snd - device.dim (D t) (p t).snd
  have q_square : MemLp q 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    (device.fieldSlope.comp_memLp' flux.square).sub
      (diffuses.memLp_dim (device.fieldSlope.comp_memLp' signal.square_integrable))
  let pair := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 device.volume)
    (Lp ℝ³ 2 device.volume)).symm.toContinuousLinearMap
  have square : MemLp (fun t => (WithLp.toLp 2 (g t, q t) : device.SoluteField)) 2
      (MeasureTheory.volume.restrict (Icc 0 T)) := by
    refine (((pair.comp (.inl ℝ _ _)).comp_memLp' g_square).add
      ((pair.comp (.inr ℝ _ _)).comp_memLp' q_square)).ae_eq (.of_forall fun t => ?_)
    change pair (g t, 0) + pair (0, q t) = pair (g t, q t)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨fun t => WithLp.toLp 2 (g t, q t), fun t => rfl, {
    lipschitz := lipschitz
    unused := unused
    square := signal.square_integrable
    drive_square := square
    mem := ?_
    le := le
    law := ?_
    carries := ?_
    continuous_u := v_continuous
    continuous_𝒟 := 𝒟_continuous }⟩
  · filter_upwards [signal.mem] with t stands t_mem
    rw [level_eq t t_mem]
    exact stands t_mem
  · refine (signal.isWeakLaw T_nonneg diffuses flux g_square).congr_rate T_nonneg ?_
    filter_upwards [flux.eq] with t moved t_mem
    have none : (F t).fst = 0 := by
      refine Lp.ext ?_
      filter_upwards [(moved t_mem).fst, Lp.coeFn_zero ℝ 2 device.volume] with x same zero
      rw [same, current_fst_of_alone alone, zero, Pi.zero_apply, smul_zero]
    ext φ
    change ⟪g t, φ.1.fst⟫ - (⟪device.dim (D t) (p t).snd, φ.1.snd⟫ + 0 * ⟪(p t).fst, φ.1.fst⟫) +
      (⟪(F t).fst, φ.1.fst⟫ + ⟪(F t).snd, φ.1.snd⟫) = ⟪g t, φ.1.fst⟫ + ⟪q t, φ.1.snd⟫
    rw [none, inner_zero_left, inner_sub_left]
    ring
  · filter_upwards [flux.eq] with t moved t_mem
    filter_upwards [(moved t_mem).snd, Lp.coeFn_sub (F t).snd (device.dim (D t) (p t).snd),
      coeFn_dim (D t) (p t).snd, 𝒟_eq t t_mem] with x carried difference slowed same
    change q t x = _
    rw [difference, Pi.sub_apply, carried, slowed, same, v_eq t t_mem]

end MicroSimulator.Device
