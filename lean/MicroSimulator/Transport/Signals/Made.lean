module

public import MicroSimulator.Transport.Signals.Transported /- Device.Carries -/

/-!
# Signals that react

What cells make of a signal depends on the signal, since they take up and break down what is there.
Such a signal is a solution of its transport with a reaction, and `exists_isMild` finds one among
the square-integrable fields. For it to be a signal in the sense of `Device.IsCarried` it has to be
bounded and to have a gradient.

`Device.Carries.exists_reacting` shows both, for a reaction that is bounded at each place by what
stands there. The reaction is cut off first, where the concentration leaves a bound `m(t)`. With
that, at most `G + L m(t)` is made at any place, and `m` grows as fast. So the solution never
reaches the bound, the cut does nothing, and the solution is one without it.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} [IsFiniteMeasure device.volume] {level : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {v T α β : ℝ} {u : ℝ → device.Flow}

variable (device) in
/-- **A field cut off** at the concentrations `M` and `-M`. -/
def clip (M : ℝ) (f : Lp ℝ 2 device.volume) : Lp ℝ 2 device.volume :=
  (f ⊓ (device.standing M).fst) ⊔ (device.standing (-M)).fst

/-- What it is at a point. -/
theorem coeFn_clip (M : ℝ) (f : Lp ℝ 2 device.volume) :
    device.clip M f =ᵐ[device.volume] fun x => max (min (f x) M) (-M) := by
  filter_upwards [Lp.coeFn_sup (f ⊓ (device.standing M).fst) (device.standing (-M)).fst,
    Lp.coeFn_inf f (device.standing M).fst, coeFn_standing (device := device) M,
    coeFn_standing (device := device) (-M)] with x upper lower top bottom
  rw [clip, upper, Pi.sup_apply, lower, Pi.inf_apply, top, bottom]

/-- It stays within them. -/
theorem abs_clip_le {M : ℝ} (M_nonneg : 0 ≤ M) (f : Lp ℝ 2 device.volume) :
    ∀ᵐ x ∂device.volume, |device.clip M f x| ≤ M := by
  filter_upwards [coeFn_clip M f] with x same
  rw [same]
  exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

/-- A field that does so is not changed. -/
theorem clip_eq {M : ℝ} {f : Lp ℝ 2 device.volume} (within : ∀ᵐ x ∂device.volume, |f x| ≤ M) :
    device.clip M f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_clip M f, within] with x same le
  rw [same, min_eq_left (abs_le.mp le).2, max_eq_left (abs_le.mp le).1]

/-- Cutting off brings no fields farther apart. -/
theorem norm_clip_sub_le (M : ℝ) (f g : Lp ℝ 2 device.volume) :
    ‖device.clip M f - device.clip M g‖ ≤ ‖f - g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (device.clip M f) (device.clip M g), Lp.coeFn_sub f g,
    coeFn_clip M f, coeFn_clip M g] with x cut whole first second
  rw [cut, whole, Pi.sub_apply, Pi.sub_apply, first, second]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

/-- What is cut off varies continuously with the field and the bound. -/
theorem continuous_clip {m : ℝ → ℝ} {y : ℝ → Lp ℝ 2 device.volume} (m_continuous : Continuous m)
    (y_continuous : Continuous y) : Continuous fun t => device.clip (m t) (y t) :=
  (y_continuous.inf (device.fieldValue.continuous.comp
    (device.standing.continuous.comp m_continuous))).sup (device.fieldValue.continuous.comp
      (device.standing.continuous.comp m_continuous.neg))

/-- **There is a signal that reacts**, from every bounded start, if at each place no more is made of
it than `G` and `L` times the bound that it is within. -/
theorem Carries.exists_reacting (carries : device.Carries level D α β u) (v_nonneg : 0 ≤ v)
    (T_nonneg : 0 ≤ T) {F : ℝ → Lp ℝ 2 device.volume → Lp ℝ 2 device.volume} {K C G L : ℝ}
    (reaction : IsReaction F K C) (K_nonneg : 0 ≤ K) (G_nonneg : 0 ≤ G) (L_nonneg : 0 ≤ L)
    (made_le : ∀ t f m, 0 ≤ m → (∀ᵐ x ∂device.volume, |f x| ≤ m) →
      ∀ᵐ x ∂device.volume, |F t f x| ≤ G + L * m)
    {x₀ : Lp ℝ 2 device.volume} {M : ℝ} (start_le : ∀ᵐ x ∂device.volume, |x₀ x| ≤ M) :
    ∃ p, device.IsCarried level D v u T p (fun t => F t (p t).fst) ∧ (p 0).fst = x₀ := by
  obtain ⟨N, level_le⟩ := carries.level_bounded
  -- the bound
  let B : ℝ := max |N| |M| + G
  have B_nonneg : 0 ≤ B := add_nonneg ((abs_nonneg N).trans (le_max_left _ _)) G_nonneg
  let m (t : ℝ) : ℝ := B * Real.exp ((L + 1) * t)
  have m_nonneg (t : ℝ) : 0 ≤ m t := by positivity
  have m_zero : m 0 = B := by simp [m]
  have m_continuous : Continuous m := by fun_prop
  have m_mono {s t : ℝ} (le : s ≤ t) : m s ≤ m t := by
    simp only [m]
    gcongr
  have m_law : Integrates T m fun t => (L + 1) * m t :=
    ((integrates_exp T (L + 1)).map (B • .id ℝ ℝ)).congr T_nonneg fun _ _ => mul_left_comm _ _ _
  have m_start {t : ℝ} (t_nonneg : 0 ≤ t) : B ≤ m t := m_zero.ge.trans (m_mono t_nonneg)
  have most {t : ℝ} (t_nonneg : 0 ≤ t) : max |N| |M| ≤ m t :=
    (le_add_of_nonneg_right G_nonneg).trans (m_start t_nonneg)
  have gain {t : ℝ} (t_nonneg : 0 ≤ t) : G + L * m t ≤ (L + 1) * m t := by
    have : G ≤ m t :=
      (le_add_of_nonneg_left ((abs_nonneg N).trans (le_max_left _ _))).trans (m_start t_nonneg)
    linarith
  -- the solution with the reaction cut off
  have cut : IsReaction (fun t f => F t (device.clip (m t) f)) K C := by
    refine ⟨fun t f g => (reaction.lipschitz t _ _).trans
      (mul_le_mul_of_nonneg_left (norm_clip_sub_le _ f g) K_nonneg),
      fun y y_continuous => reaction.measurable _ (continuous_clip m_continuous y_continuous),
      fun t => ?_⟩
    have zero : device.clip (m t) 0 = 0 := by
      refine clip_eq ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
      rw [zero, Pi.zero_apply, abs_zero]
      exact m_nonneg t
    rw [zero]
    exact reaction.bounded t
  have spreading := carries.isSpreading v_nonneg T
  have T_mem : T ∈ Icc 0 T := ⟨T_nonneg, le_rfl⟩
  obtain ⟨c, mild⟩ := exists_isMild spreading T_mem cut x₀
  let g (t : ℝ) : Lp ℝ 2 device.volume := F t (device.clip (m t) (c t))
  have g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) := spreading.square mild.law
  have g_le (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      ∀ᵐ x ∂device.volume, |g t x| ≤ (L + 1) * m t :=
    (made_le t _ _ (m_nonneg t) (abs_clip_le (m_nonneg t) _)).mono fun _ le =>
      le.trans (gain t_mem.1)
  -- a signal of which as much is made
  have stepped := carries.stepped 0 T T_nonneg
  simp only [zero_add] at stepped
  have level_within (t : ℝ) (i : σ) : |level t i| ≤ N :=
    (abs_of_nonneg (carries.level_nonneg t i)).trans_le (level_le t i)
  obtain ⟨p, signal, start⟩ := exists_isCarried (G := (L + 1) * m T) stepped carries.inside
    (carries.diffusing T) v_nonneg (carries.memLp T)
    (fun t _ => carries.supplies t) g_square level_within (.of_forall fun t t_mem =>
      (g_le t t_mem).mono fun _ le => le.trans
        (mul_le_mul_of_nonneg_left (m_mono t_mem.2) (by positivity))) start_le
  have same (t : ℝ) (t_mem : t ∈ Icc 0 T) : (p t).fst = c t := by
    have near := spreading.near T_mem (carries.law_signal v_nonneg signal g_square) mild.law t t_mem
    simp only [start, mild.start, g, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
      mul_zero] at near
    exact sub_eq_zero.mp (norm_le_zero_iff.mp near)
  have within (t : ℝ) (t_mem : t ∈ Icc 0 T) : ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ m t := by
    refine signal.abs_le carries.inside (carries.diffusing T) v_nonneg (carries.memLp T) g_square
      m_law (memLp_course_of_continuous (by fun_prop) T) (fun s _ => m_nonneg s)
      (.of_forall fun s s_mem i => (level_within s i).trans ((le_abs_self N).trans
        ((le_max_left _ _).trans (most s_mem.1)))) ?_ (.of_forall g_le) t_mem
    rw [start]
    exact start_le.mono fun _ le => le.trans ((le_abs_self M).trans
      ((le_max_right _ _).trans (most le_rfl)))
  refine ⟨p, signal.congr T_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl)
    (.of_forall fun _ _ => rfl) (.of_forall fun t t_mem => ?_), start⟩
  change F t (device.clip (m t) (c t)) = _
  rw [← same t t_mem, clip_eq (within t t_mem)]

end MicroSimulator.Device
