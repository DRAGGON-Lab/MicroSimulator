module

public import MicroSimulator.Transport.Signals.Diverted /- norm_toAmount_sub_le_of_flows -/
public import MicroSimulator.Transport.Signals.Bounded /- abs_sub_le -/
public import MicroSimulator.Transport.Signals.Stepped /- IsStepped, exists_isCarried -/

/-!
# Signals that cells slow differently

Two colonies whose cells stand differently slow the diffusion of a signal differently, so to compare
them is to compare signals with two diffusivities `D` and `D'`. Cells feel amounts, and in amount
there is no such comparison in one step: what `D` moves of a signal and `D'` does not is a flux
`(D - D') ∇c`, and a cut of the signal may be as steep as one likes. In the square mean there is
one, `IsCarried.sq_norm_sub_le`, because diffusion takes that flux up.

So the comparison goes through a third signal, which has the diffusivity of one of the two and all
else of the other. It differs from the other in the diffusivity alone, so it is near in the square
mean, and in a device of finite volume then in amount as well. From the one it differs in all but
the diffusivity, and those are compared in amount, `IsCarried.norm_toAmount_sub_le_of_flows`.

`Device.Admits` says what makes sure that there is such a third signal. Of the two signals only one
has to be admitted, and only its gradient has to be known. `IsCarried.exists_with_media` finds a
signal in this way that has the flow and the source of a given one, but other ports and another
diffusivity, and says how far the two are apart.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ}
  {D D' : ℝ → Lp ℝ ⊤ device.volume} {v T α β : ℝ} {u u' : ℝ → device.Flow}
  {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}

/-- **A device that admits a signal** whatever its diffusivity, its start, and the flow. -/
structure Admits (device : Device σ) (level : ℝ → σ → ℝ) : Prop where
  /-- the device is bounded -/
  inside : Bornology.IsBounded device.Ω
  /-- the levels of the ports change in steps -/
  stepped : ∀ T, 0 ≤ T → device.IsStepped {level} T
  /-- there is a greatest level -/
  level_bounded : ∃ N, ∀ t i, |level t i| ≤ N

variable [IsFiniteMeasure device.volume]

variable (device) in
/-- **By how much amounts may change** in the time `T` for each unit by which the levels of the
ports and the diffusivity of a signal change. The square of its gradient is at most `G` over the
time, and that of the difference of the flows at most `W ^ 2`. -/
def leverage (α T W G : ℝ) : ℝ :=
  2 * device.volume.real univ +
    (‖toAmount device.volume‖ + 2 * (W / √α)) * √(G / α * Real.exp (2 * α * T))

/-- It is not negative. -/
theorem leverage_nonneg {W : ℝ} (W_nonneg : 0 ≤ W) (α T G : ℝ) :
    0 ≤ device.leverage α T W G := by
  unfold leverage
  positivity

/-- It grows with the time. -/
theorem leverage_mono {W G T' : ℝ} (W_nonneg : 0 ≤ W) (G_nonneg : 0 ≤ G) (le : T ≤ T') :
    device.leverage α T W G ≤ device.leverage α T' W G := by
  unfold leverage
  rcases le_total α 0 with negative | α_nonneg
  · have none (T : ℝ) : √(G / α * Real.exp (2 * α * T)) = 0 := Real.sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos G_nonneg negative)
        (Real.exp_pos _).le)
    rw [none, none]
  · gcongr

omit [IsFiniteMeasure device.volume] in
/-- **Two signals with different diffusivities** and all else alike are near in the square mean,
with their gradients. -/
theorem IsCarried.sq_norm_sub_le_of_media
    (signal : device.IsCarried level D v u T p g) (signal' : device.IsCarried level D' v u T p' g)
    (diffuses : device.Diffuses (Icc 0 T) D α β) (diffuses' : device.Diffuses (Icc 0 T) D' α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {m G : ℝ}
    (near : ∀ t ∈ Icc 0 T, ‖D' t - D t‖ ≤ m) (steep : ∫ s in 0..T, ‖(p s).snd‖ ^ 2 ≤ G)
    (start : (p' 0).fst = (p 0).fst) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ‖(p' t).fst - (p t).fst‖ ^ 2 + α * ∫ s in 0..t, ‖p' s - p s‖ ^ 2 ≤
      m ^ 2 * (G / α * Real.exp (2 * α * T)) := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have α_pos := diffuses.pos
  obtain ⟨M, p_le⟩ := signal.bounded
  have energy := signal'.sq_norm_sub_le signal diffuses' diffuses v_nonneg u_square u_square
    g_square g_square (abs_nonneg M)
    (fun s s_mem => (p_le s s_mem).mono fun _ le => le.trans (le_abs_self M)) t t_mem
  simp only [start, sub_self, norm_zero, mul_zero, zero_add] at energy
  rw [zero_pow two_ne_zero, zero_add] at energy
  have slopes := (device.fieldSlope.comp_memLp' signal.square_integrable).integrable_norm_pow
    two_ne_zero
  have uneven : ∫ s in Icc 0 T, (‖D' s - D s‖ * ‖(p s).snd‖) ^ 2 ≤ m ^ 2 * G := by
    refine (setIntegral_mono_on (diffuses'.memLp_uneven diffuses
      signal.square_integrable).integrable_sq (slopes.const_mul (m ^ 2)) measurableSet_Icc
        fun s s_mem => ?_).trans ?_
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (near s s_mem) 2)
        (sq_nonneg _)
    · rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le T_nonneg]
      exact mul_le_mul_of_nonneg_left steep (sq_nonneg m)
  refine energy.trans ?_
  have total : 0 ≤ ∫ s in Icc 0 T, (‖D' s - D s‖ * ‖(p s).snd‖) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  calc _ ≤ m ^ 2 * G / α * Real.exp (2 * α * T) := by
        refine mul_le_mul (div_le_div_of_nonneg_right uneven α_pos.le) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left t_mem.2 (by positivity))) (Real.exp_pos _).le
          (div_nonneg (total.trans uneven) α_pos.le)
    _ = _ := by ring

/-- **Two signals with different diffusivities, flows and levels are no farther apart in amount**
than they were at the start, what was made of them differently since, twice what the flows differ
by, times the gradient of one of them, and a multiple of the most by which the levels and the
diffusivities differ. The multiple knows how steep that signal is over the time. -/
theorem IsCarried.norm_toAmount_sub_le_of_media (admits : device.Admits level)
    (signal' : device.IsCarried level' D' v u' T p' g')
    (signal : device.IsCarried level D v u T p g)
    (diffuses' : device.Diffuses (Icc 0 T) D' α β) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (u'_square : MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {C m W G : ℝ}
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ x ∂device.volume, |g t x| ≤ C) (m_nonneg : 0 ≤ m)
    (level_near : ∀ t ∈ Icc 0 T, ∀ i, |level' t i - level t i| ≤ m)
    (near : ∀ t ∈ Icc 0 T, ‖D' t - D t‖ ≤ m) (W_nonneg : 0 ≤ W)
    (apart : ∫ s in 0..T, ‖u' s - u s‖ ^ 2 ≤ W ^ 2)
    (steep : ∫ s in 0..T, ‖(p s).snd‖ ^ 2 ≤ G) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ‖toAmount _ (p' t).fst - toAmount _ (p t).fst‖ ≤
      ‖toAmount _ (p' 0).fst - toAmount _ (p 0).fst‖ +
        (∫ s in 0..t, (‖toAmount _ (g' s) - toAmount _ (g s)‖ +
          2 * (‖u' s - u s‖ * ‖(p s).snd‖))) + m * device.leverage α T W G := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have α_pos := diffuses.pos
  obtain ⟨N, level_le⟩ := admits.level_bounded
  obtain ⟨M, p_le⟩ := signal.bounded
  let Λ : ℝ := √(G / α * Real.exp (2 * α * T))
  have G_nonneg : 0 ≤ G :=
    (intervalIntegral.integral_nonneg T_nonneg fun _ _ => sq_nonneg _).trans steep
  have Λ_sq : Λ ^ 2 = G / α * Real.exp (2 * α * T) := Real.sq_sqrt (by positivity)
  have Λ_nonneg : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the third signal
  obtain ⟨q, between, start⟩ := exists_isCarried (admits.stepped T T_nonneg) admits.inside
    diffuses' v_nonneg u_square signal.supplies g_square level_le g_le (p_le 0 ⟨le_rfl, T_nonneg⟩)
  have energy := signal.sq_norm_sub_le_of_media between diffuses diffuses' v_nonneg u_square
    g_square near steep start t_mem
  rw [← Λ_sq, ← mul_pow] at energy
  have rest_nonneg : 0 ≤ ∫ s in 0..t, ‖q s - p s‖ ^ 2 :=
    intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _
  have small : ‖(q t).fst - (p t).fst‖ ≤ m * Λ := abs_le_of_sq_le_sq
    ((le_add_of_nonneg_right (mul_nonneg α_pos.le rest_nonneg)).trans energy) (by positivity)
      |> (le_abs_self _).trans
  have first : ‖toAmount device.volume (q t).fst - toAmount device.volume (p t).fst‖ ≤
      ‖toAmount device.volume‖ * (m * Λ) := by
    rw [← map_sub]
    exact ((toAmount device.volume).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left small (norm_nonneg _))
  -- the flows carry what the third signal is steeper
  have less : MeasureTheory.volume.restrict (Icc 0 t) ≤ MeasureTheory.volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
  have part : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  have flows := (u'_square.sub u_square).norm
  have gap := between.square_integrable.sub signal.square_integrable
  have moved : ∫ s in 0..t, ‖u' s - u s‖ * ‖q s - p s‖ ≤ W / √α * (m * Λ) := by
    refine abs_le_of_sq_le_sq ((sq_integral_mul_le t_mem.1 (flows.mono_measure less)
      (gap.norm.mono_measure less)).trans ?_) (by positivity) |> (le_abs_self _).trans
    have flows_le : ∫ s in 0..t, ‖u' s - u s‖ ^ 2 ≤ W ^ 2 :=
      (intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
        (.of_forall fun _ => sq_nonneg _) ((intervalIntegrable_iff_integrableOn_Icc_of_le
          T_nonneg).mpr flows.integrable_sq)).trans apart
    have gap_le : ∫ s in 0..t, ‖q s - p s‖ ^ 2 ≤ (m * Λ) ^ 2 / α :=
      (le_div_iff₀' α_pos).mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans energy)
    refine (mul_le_mul flows_le gap_le rest_nonneg (sq_nonneg W)).trans_eq ?_
    rw [mul_pow (W / √α), div_pow, Real.sq_sqrt α_pos.le]
    ring
  have steeper : ∫ s in 0..t, (‖toAmount device.volume (g' s) - toAmount device.volume (g s)‖ +
      2 * (‖u' s - u s‖ * ‖(q s).snd‖)) ≤
        (∫ s in 0..t, (‖toAmount device.volume (g' s) - toAmount device.volume (g s)‖ +
          2 * (‖u' s - u s‖ * ‖(p s).snd‖))) + 2 * (W / √α * (m * Λ)) := by
    have made := intervalIntegrable_norm_sub ((toAmount device.volume).comp_memLp' g'_square)
      ((toAmount device.volume).comp_memLp' g_square) t_mem
    have along {r : ℝ → device.SoluteField}
        (r_square : MemLp r 2 (MeasureTheory.volume.restrict (Icc 0 T))) :=
      (made.add (((intervalIntegrable_diverted T_nonneg u'_square u_square r_square).mono_set
        part).const_mul 2))
    have extra : IntervalIntegrable (fun s => ‖u' s - u s‖ * ‖q s - p s‖)
        MeasureTheory.volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
        (flows.integrable_mul gap.norm)).mono_set part
    refine (intervalIntegral.integral_mono_on t_mem.1 (along between.square_integrable)
      ((along signal.square_integrable).add (extra.const_mul 2)) fun s _ => ?_).trans ?_
    · have slope : ‖(q s).snd‖ ≤ ‖(p s).snd‖ + ‖q s - p s‖ :=
        (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right
          (WithLp.norm_snd_le _ (q s - p s)) _)
      have := mul_le_mul_of_nonneg_left slope (norm_nonneg (u' s - u s))
      linarith
    · rw [intervalIntegral.integral_add (along signal.square_integrable) (extra.const_mul 2),
        intervalIntegral.integral_const_mul 2 fun s => ‖u' s - u s‖ * ‖q s - p s‖]
      exact add_le_add_right (mul_le_mul_of_nonneg_left moved zero_le_two) _
  have second := signal'.norm_toAmount_sub_le_of_flows admits.inside between diffuses' v_nonneg
    u'_square u_square g'_square g_square m_nonneg level_near t_mem
  rw [start] at second
  have split : m * device.leverage α T W G = 2 * (m * device.volume.real univ) +
      ‖toAmount device.volume‖ * (m * Λ) + 2 * (W / √α * (m * Λ)) := by
    rw [leverage]
    ring
  rw [split]
  linarith [norm_sub_le_norm_sub_add_norm_sub (toAmount device.volume (p' t).fst)
    (toAmount device.volume (q t).fst) (toAmount device.volume (p t).fst)]

/-- **Between other ports and with another diffusivity** a signal is near the given one that starts
from the same field in the same flow and has as much made of it. Its concentration has a bound that
does not depend on these, if the levels are at most `H`, the start at most `N`, and what is made at
most `C`. -/
theorem IsCarried.exists_with_media (signal : device.IsCarried level D v u T p g)
    (admits : device.Admits level) (admits' : device.Admits level')
    (diffuses : device.Diffuses (Icc 0 T) D α β) (diffuses' : device.Diffuses (Icc 0 T) D' α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {T₀ m G H N C : ℝ}
    (T_mem : T ∈ Icc 0 T₀) (H_nonneg : 0 ≤ H) (N_nonneg : 0 ≤ N) (C_nonneg : 0 ≤ C)
    (level_le : ∀ t i, |level t i| ≤ H) (start_le : ∀ᵐ x ∂device.volume, |(p 0).fst x| ≤ N)
    (g_le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |g t x| ≤ C) (m_nonneg : 0 ≤ m)
    (level_near : ∀ t ∈ Icc 0 T, ∀ i, |level' t i - level t i| ≤ m)
    (near : ∀ t ∈ Icc 0 T, ‖D' t - D t‖ ≤ m) (steep : ∫ s in 0..T, ‖(p s).snd‖ ^ 2 ≤ G) :
    ∃ r, device.IsCarried level' D' v u T r g ∧ (r 0).fst = (p 0).fst ∧ ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂device.volume, |(r t).fst x| ≤ H + N + C * T₀ + m) ∧
        ‖(r t).fst - (p t).fst‖ ≤ (device.volume.real univ ^ (2 : ENNReal).toReal⁻¹ +
          √(G / α * Real.exp (2 * α * T₀))) * m := by
  have α_pos := diffuses.pos
  have g_le' := Filter.Eventually.of_forall (f := ae MeasureTheory.volume) g_le
  obtain ⟨H', level'_le⟩ := admits'.level_bounded
  -- first the diffusivity changes, then the levels
  obtain ⟨q, between, q_start⟩ := exists_isCarried (admits.stepped T T_mem.1) admits.inside
    diffuses' v_nonneg u_square signal.supplies g_square level_le g_le' start_le
  obtain ⟨r, last, r_start⟩ := exists_isCarried (admits'.stepped T T_mem.1) admits.inside
    diffuses' v_nonneg u_square signal.supplies g_square level'_le g_le' start_le
  refine ⟨r, last, r_start, fun t t_mem => ?_⟩
  have ports := last.abs_sub_le between admits.inside diffuses' v_nonneg u_square g_square m_nonneg
    level_near (r_start.trans q_start.symm) t_mem
  have grows : Integrates T (fun t => H + N + C * t) fun _ => C :=
    ⟨intervalIntegrable_const, fun t _ => by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring⟩
  have above (t : ℝ) (t_nonneg : 0 ≤ t) : 0 ≤ C * t := mul_nonneg C_nonneg t_nonneg
  have high := between.abs_le admits.inside diffuses' v_nonneg u_square g_square grows
    (memLp_const C) (fun t t_mem => by linarith [above t t_mem.1])
    (.of_forall fun t t_mem i => (level_le t i).trans (by linarith [above t t_mem.1])) (by
      rw [q_start]
      exact start_le.mono fun _ le => le.trans (by linarith [above 0 le_rfl])) g_le' t_mem
  refine ⟨?_, ?_⟩
  · filter_upwards [ports, high, Lp.coeFn_sub (r t).fst (q t).fst] with x near high same
    rw [same, Pi.sub_apply] at near
    linarith [abs_sub_abs_le_abs_sub ((r t).fst x) ((q t).fst x),
      mul_le_mul_of_nonneg_left (t_mem.2.trans T_mem.2) C_nonneg]
  · have G_nonneg : 0 ≤ G :=
      (intervalIntegral.integral_nonneg T_mem.1 fun _ _ => sq_nonneg _).trans steep
    have energy := signal.sq_norm_sub_le_of_media between diffuses diffuses' v_nonneg u_square
      g_square near steep q_start t_mem
    have rest_nonneg : 0 ≤ α * ∫ s in 0..t, ‖q s - p s‖ ^ 2 :=
      mul_nonneg α_pos.le (intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _)
    have slowed : ‖(q t).fst - (p t).fst‖ ≤ m * √(G / α * Real.exp (2 * α * T₀)) := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq
        (((le_add_of_nonneg_right rest_nonneg).trans energy).trans ?_) (by positivity))
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      gcongr
      exact T_mem.2
    have moved : ‖(r t).fst - (q t).fst‖ ≤
        device.volume.real univ ^ (2 : ENNReal).toReal⁻¹ * m :=
      Lp.norm_le_of_ae_bound m_nonneg ports
    rw [add_mul, mul_comm (√_)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q t).fst _).trans (add_le_add moved slowed)

end MicroSimulator.Device
