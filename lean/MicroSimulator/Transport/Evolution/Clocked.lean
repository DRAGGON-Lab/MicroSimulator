module

public import MicroSimulator.Transport.Evolution.Limits /- limitLaw -/
public import MicroSimulator.Transport.Evolution.Stretches /- memLp_append, memLp_later -/

/-!
# Laws that depend on the clock

The flow through a device follows a schedule, and so do the concentrations in its ports. What a
state does then depends on the time at which it starts. This matters where a cell divides at a
random time: two histories whose events are a moment apart go on from near states at near times, and
they have to stay near.

`IsClocked` is about one law `S a` for each time `a` of the start. Besides being laws of spreading,
with one constant for all, two things are asked of them. What starts at `a` and has gone on for a
while obeys the law of the later time. And before any time there is a moment in which what starts
moves as little as is asked, if nothing is added to it. This holds even where the schedule jumps at
that time.

`IsClocked.exists_near` compares a course that starts at `a` with one that starts at `b`, a moment
earlier or later, at the same time of the clock. They are near if their starts are and if nearly
the same is added to them. The one that starts first is alone for a moment, and in it any bounded
rate may be added.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E]

/-- **The time since `b`** for what started at `a` and has gone on for the time `t`, zero for a time
before `b`. -/
noncomputable def since (b a t : ℝ) : ℝ := max 0 (t + (a - b))

/-- It is a time of a course that lasts as long. -/
theorem since_mem {b a t T T' : ℝ} (T_nonneg : 0 ≤ T) (ends : a + T' ≤ b + T)
    (t_mem : t ∈ Icc 0 T') : since b a t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le T_nonneg (by linarith [t_mem.2])⟩

/-- It is the time that has gone on, but for the moment between the starts. -/
theorem abs_since_sub_le {b a t : ℝ} (t_nonneg : 0 ≤ t) : |since b a t - t| ≤ |a - b| := by
  unfold since
  rcases le_total 0 (t + (a - b)) with after | before
  · rw [max_eq_right after, add_sub_cancel_left]
  · rw [max_eq_left before, zero_sub, abs_neg, abs_of_nonneg t_nonneg]
    exact (by linarith : t ≤ -(a - b)).trans (neg_le_abs _)

/-- It passes continuously. -/
theorem continuous_since (b a : ℝ) : Continuous (since b a) := by
  unfold since
  fun_prop

/-- **Two courses with rates that differ by `β` more than their distance explains** are no farther
apart than Grönwall's inequality says. -/
theorem IsSpreading.norm_sub_le_of_rate {S : SpreadingLaw E} {T₀ A : ℝ}
    (spreading : IsSpreading S T₀ A) {g g' y y' : ℝ → E} {β : ℝ → ℝ} {K T : ℝ}
    (T_mem : T ∈ Icc 0 T₀) (law : S T g y) (law' : S T g' y') (K_nonneg : 0 ≤ K)
    (β_nonneg : ∀ t, 0 ≤ β t) (β_integrable : IntervalIntegrable β volume 0 T)
    (near : ∀ t ∈ Icc 0 T, ‖g' t - g t‖ ≤ β t + K * ‖y' t - y t‖) :
    ∀ t ∈ Icc 0 T, ‖y' t - y t‖ ≤
      A * (‖y' 0 - y 0‖ + ∫ s in 0..T, β s) * Real.exp (A * K * t) := by
  have A_nonneg : 0 ≤ A := zero_le_one.trans spreading.one_le
  have distance := ((spreading.continuousOn law').sub (spreading.continuousOn law)).norm
  refine le_mul_exp_of_le_integral (mul_nonneg A_nonneg K_nonneg)
    (distance.intervalIntegrable_of_Icc T_mem.1) fun t t_mem => ?_
  have apart := spreading.near T_mem law' law t t_mem
  have distance_integrable : IntervalIntegrable (fun s => ‖y' s - y s‖) volume 0 t :=
    (distance.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  have β_part : IntervalIntegrable β volume 0 t :=
    β_integrable.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_mem.1]))
  have made : ∫ s in 0..t, ‖g' s - g s‖ ≤ ∫ s in 0..t, (β s + K * ‖y' s - y s‖) :=
    intervalIntegral.integral_mono_on t_mem.1
      (intervalIntegrable_norm_sub (spreading.square law') (spreading.square law) t_mem)
      (β_part.add (distance_integrable.const_mul K))
      fun s s_mem => near s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
  rw [intervalIntegral.integral_add β_part (distance_integrable.const_mul K),
    intervalIntegral.integral_const_mul] at made
  have part : ∫ s in 0..t, β s ≤ ∫ s in 0..T, β s :=
    intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2 (.of_forall β_nonneg)
      β_integrable
  have := mul_le_mul_of_nonneg_left (made.trans (add_le_add_left part _)) A_nonneg
  refine apart.trans ?_
  linarith

/-- **Laws of spreading by the clock**: `S a` is the law of what starts at the time `a`. -/
structure IsClocked (S : ℝ → SpreadingLaw E) (T₀ A : ℝ) : Prop where
  /-- each is a law of spreading -/
  spreading : ∀ a, IsSpreading (S a) T₀ A
  /-- what has gone on for a while obeys the law of the later time -/
  later : ∀ {a T r : ℝ} {g y : ℝ → E}, S a T g y → r ∈ Icc 0 T →
    S (a + r) (T - r) (fun t => g (t + r)) fun t => y (t + r)
  /-- in a short enough moment before any time a state moves as little as is asked -/
  settles : ∀ b x, ∀ ε > 0, ∃ η > 0, ∀ a ∈ Icc (b - η) b, ∀ y, S a (b - a) (fun _ => 0) y →
    y 0 = x → ∀ t ∈ Icc 0 (b - a), ‖y t - x‖ ≤ ε

namespace IsClocked

variable {S : ℝ → SpreadingLaw E} {T₀ A : ℝ}

/-- **A course seen from a near start**: there is a course that starts at `a`, to which the same is
added as to one from `b` at the same time of the clock, and which is near it. -/
theorem exists_reference (clocked : IsClocked S T₀ A) {b T : ℝ} {g y : ℝ → E} (T_nonneg : 0 ≤ T)
    (T_le : T + 1 ≤ T₀) (law : S b T g y) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ η > 0, ∀ a T', |a - b| ≤ η → 0 ≤ T' → a + T' ≤ b + T →
      ∃ w, S a T' (fun t => g (since b a t)) w ∧ ∀ t ∈ Icc 0 T', ‖w t - y (since b a t)‖ ≤ ε := by
  have one_le := (clocked.spreading b).one_le
  have A_pos : 0 < A := zero_lt_one.trans_le one_le
  obtain ⟨η, η_pos, settles⟩ := clocked.settles b (y 0) (ε / (4 * A)) (by positivity)
  refine ⟨min (min η 1) (ε / (4 * A * A * (‖g 0‖ + 1))), by positivity, ?_⟩
  intro a T' near T'_nonneg ends
  have near₁ := near.trans ((min_le_left _ _).trans (min_le_left _ _))
  have near₂ := near.trans ((min_le_left _ _).trans (min_le_right _ _))
  have near₃ := near.trans (min_le_right _ _)
  rcases le_total b a with after | before
  · -- the course itself, seen from later
    have r_mem : a - b ∈ Icc 0 T := ⟨sub_nonneg.mpr after, by linarith⟩
    have seen := (clocked.spreading _).mono (clocked.later law r_mem) (T' := T')
      ⟨T'_nonneg, by linarith⟩
    rw [add_sub_cancel] at seen
    have same (t : ℝ) (t_mem : t ∈ Icc 0 T') : t + (a - b) = since b a t :=
      (max_eq_right (add_nonneg t_mem.1 r_mem.1)).symm
    refine ⟨fun t => y (t + (a - b)), (clocked.spreading a).congr T'_nonneg seen
      (fun t t_mem => by rw [same t t_mem]) fun _ _ => rfl, fun t t_mem => ?_⟩
    simp only
    rw [same t t_mem, sub_self, norm_zero]
    exact ε_pos.le
  · -- a moment alone, and then the same law
    set r := b - a with r_eq
    have r_nonneg : 0 ≤ r := sub_nonneg.mpr before
    have r_abs : |a - b| = r := by rw [abs_sub_comm, abs_of_nonneg r_nonneg]
    rw [r_abs] at near₁ near₂ near₃
    have since_eq (t : ℝ) : since b a t = max 0 (t - r) := by
      unfold since
      rw [show t + (a - b) = t - r by simp only [r_eq]; ring]
    let L := max T' r
    have L_mem : L ∈ Icc 0 T₀ :=
      ⟨T'_nonneg.trans (le_max_left _ _), max_le (by linarith) (by linarith)⟩
    have r_mem : r ∈ Icc 0 L := ⟨r_nonneg, le_max_right _ _⟩
    have rest_mem : L - r ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr r_mem.2, by
        rw [sub_le_iff_le_add]
        exact max_le (by linarith) (by linarith)⟩
    have square : MemLp (fun t => g (since b a t)) 2 (volume.restrict (Icc 0 L)) := by
      rw [← add_sub_cancel r L]
      refine memLp_append ((memLp_const (g 0)).ae_eq ?_) (((clocked.spreading b).square
        ((clocked.spreading b).mono law rest_mem)).ae_eq ?_)
      · refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem => ?_)
        simp only
        rw [since_eq, max_eq_left (by linarith [t_mem.2])]
      · refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem => ?_)
        simp only
        rw [since_eq, add_sub_cancel_right, max_eq_right t_mem.1]
    obtain ⟨w, w_law, w_start⟩ := (clocked.spreading a).exists_of L_mem square (y 0)
    -- the moment alone
    obtain ⟨z, z_law, z_start⟩ := (clocked.spreading a).exists_of
      (⟨r_nonneg, by linarith⟩ : r ∈ Icc 0 T₀) (g := fun _ => 0) (memLp_const 0) (y 0)
    have alone (t : ℝ) (t_mem : t ∈ Icc 0 r) : ‖w t - y 0‖ ≤ ε / (2 * A) := by
      have still := settles a ⟨by linarith, before⟩ z z_law z_start t t_mem
      have moved := (clocked.spreading a).near (⟨r_nonneg, by linarith⟩ : r ∈ Icc 0 T₀)
        ((clocked.spreading a).mono w_law r_mem) z_law t t_mem
      have added : ∫ s in 0..t, ‖g (since b a s) - 0‖ ≤ r * ‖g 0‖ := by
        have same : ∫ s in 0..t, ‖g (since b a s) - 0‖ = ∫ _ in 0..t, ‖g 0‖ := by
          refine intervalIntegral.integral_congr fun s s_mem => ?_
          rw [uIcc_of_le t_mem.1] at s_mem
          simp only [sub_zero]
          rw [since_eq, max_eq_left (by linarith [s_mem.2, t_mem.2])]
        rw [same, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right t_mem.2 (norm_nonneg _)
      rw [w_start, z_start, sub_self, norm_zero, zero_add] at moved
      have small : A * (r * ‖g 0‖) ≤ ε / (4 * A) := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * A * A * (‖g 0‖ + 1))).mp near₃
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg r_nonneg (mul_pos A_pos A_pos).le]
      have split := norm_sub_le_norm_sub_add_norm_sub (w t) (z t) (y 0)
      have half : ε / (4 * A) + ε / (4 * A) = ε / (2 * A) := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left added A_pos.le]
    have half_le : ε / (2 * A) ≤ ε / 2 :=
      div_le_div_of_nonneg_left ε_pos.le two_pos (by linarith)
    refine ⟨w, (clocked.spreading a).mono w_law ⟨T'_nonneg, le_max_left _ _⟩, fun t t_mem => ?_⟩
    rcases le_total t r with first | second
    · rw [since_eq, max_eq_left (by linarith)]
      linarith [alone t ⟨t_mem.1, first⟩]
    · -- from `b` on both obey one law
      have w_later := clocked.later w_law r_mem
      rw [show a + r = b by simp only [r_eq]; ring] at w_later
      have s_mem : t - r ∈ Icc 0 (L - r) :=
        ⟨sub_nonneg.mpr second, sub_le_sub_right (t_mem.2.trans (le_max_left _ _)) _⟩
      have apart := (clocked.spreading b).near (⟨rest_mem.1, by linarith [rest_mem.2]⟩ :
        L - r ∈ Icc 0 T₀) w_later ((clocked.spreading b).mono law rest_mem) (t - r) s_mem
      have none : ∫ s in 0..(t - r), ‖g (since b a (s + r)) - g s‖ = 0 := by
        have same : ∫ s in 0..(t - r), ‖g (since b a (s + r)) - g s‖ =
            ∫ _ in 0..(t - r), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s s_mem' => ?_
          rw [uIcc_of_le s_mem.1] at s_mem'
          rw [since_eq, add_sub_cancel_right, max_eq_right s_mem'.1, sub_self, norm_zero]
        rw [same, intervalIntegral.integral_zero]
      simp only [sub_add_cancel, zero_add] at apart
      rw [none, add_zero] at apart
      rw [since_eq, max_eq_right s_mem.1]
      refine apart.trans ((mul_le_mul_of_nonneg_left (alone r ⟨r_nonneg, le_rfl⟩)
        A_pos.le).trans ?_)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

omit [NormedAddCommGroup E] in
/-- What is added in a moment can be integrated. -/
theorem intervalIntegrable_moment (M r t : ℝ) :
    IntervalIntegrable ((Iio r).indicator fun _ => M) volume 0 t := by
  have all : IntervalIntegrable (fun _ : ℝ => M) volume 0 t := intervalIntegrable_const
  rw [intervalIntegrable_iff] at all ⊢
  exact Integrable.indicator all measurableSet_Iio

/-- What is added in a moment is as small as the moment. -/
theorem integral_moment_le {M r t : ℝ} (M_nonneg : 0 ≤ M) (r_nonneg : 0 ≤ r) (t_nonneg : 0 ≤ t) :
    ∫ s in 0..t, (Iio r).indicator (fun _ => M) s ≤ r * M := by
  rw [intervalIntegral.integral_of_le t_nonneg, setIntegral_indicator measurableSet_Iio,
    setIntegral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ M_nonneg
  have less : volume.real (Ioc 0 t ∩ Iio r) ≤ volume.real (Icc 0 r) :=
    measureReal_mono (fun s s_mem => ⟨s_mem.1.1.le, s_mem.2.le⟩) (by simp)
  simpa [r_nonneg] using less

/-- **Courses from near starts at near times are near**, at the same time of the clock, if nearly
the same is added to them, but for the moment between the starts, in which it may be anything that
is at most `M`. -/
theorem exists_near (clocked : IsClocked S T₀ A) {b T : ℝ} {g y : ℝ → E} (T_nonneg : 0 ≤ T)
    (T_le : T + 1 ≤ T₀) (law : S b T g y) {K M ε : ℝ} (K_nonneg : 0 ≤ K) (M_nonneg : 0 ≤ M)
    (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ a T' g' y', |a - b| ≤ δ → 0 ≤ T' → a + T' ≤ b + T → S a T' g' y' →
      ‖y' 0 - y 0‖ ≤ δ → (∀ t ∈ Icc 0 T', ‖g' t - g (since b a t)‖ ≤
        δ + K * ‖y' t - y (since b a t)‖ + (Iio (b - a)).indicator (fun _ => M) t) →
        ∀ t ∈ Icc 0 T', ‖y' t - y (since b a t)‖ < ε := by
  have one_le := (clocked.spreading b).one_le
  have A_pos : 0 < A := zero_lt_one.trans_le one_le
  have T₀_pos : 0 < T₀ := by linarith
  let growth := A * Real.exp (A * K * T₀) * (3 + (1 + K) * T₀ + M) + 1
  have growth_pos : 0 < growth := by positivity
  let η := ε / (2 * growth)
  have η_pos : 0 < η := by positivity
  have η_growth : growth * η = ε / 2 := by
    simp only [η]
    field_simp
  obtain ⟨δ₁, δ₁_pos, reference⟩ := clocked.exists_reference T_nonneg T_le law η_pos
  -- the first course is near its start for a moment
  obtain ⟨δ₂, δ₂_pos, moment⟩ : ∃ δ > 0, ∀ t ∈ Icc 0 T, t ≤ δ → ‖y t - y 0‖ ≤ η := by
    have continuous := (clocked.spreading b).continuousOn law 0 ⟨le_rfl, T_nonneg⟩
    obtain ⟨δ, δ_pos, near⟩ := Metric.continuousWithinAt_iff.mp continuous η η_pos
    refine ⟨δ / 2, by positivity, fun t t_mem t_le => ?_⟩
    rw [← dist_eq_norm]
    refine (near t_mem ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t_mem.1]
    linarith
  refine ⟨min (min η 1) (min δ₁ δ₂), by positivity, ?_⟩
  intro a T' g' y' near T'_nonneg ends law' start rates t t_mem
  set δ := min (min η 1) (min δ₁ δ₂)
  have δ_η : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have δ_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have δ_pos : 0 < δ := by positivity
  obtain ⟨w, w_law, w_near⟩ := reference a T' (near.trans ((min_le_right _ _).trans
    (min_le_left _ _))) T'_nonneg ends
  have T'_mem : T' ∈ Icc 0 T₀ := ⟨T'_nonneg, by linarith [neg_abs_le (a - b)]⟩
  have zero_mem : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, T'_nonneg⟩
  have start_near : ‖y' 0 - w 0‖ ≤ 3 * η := by
    have at_start : ‖y (since b a 0) - y 0‖ ≤ η := by
      refine moment _ (since_mem T_nonneg ends zero_mem) ?_
      have := abs_since_sub_le (b := b) (a := a) le_rfl
      rw [sub_zero] at this
      exact (le_abs_self _).trans (this.trans (near.trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    have first := norm_sub_le_norm_sub_add_norm_sub (y' 0) (y 0) (w 0)
    have second := norm_sub_le_norm_sub_add_norm_sub (y 0) (y (since b a 0)) (w 0)
    rw [norm_sub_rev] at at_start
    have third := w_near 0 zero_mem
    rw [norm_sub_rev] at third
    linarith
  let extra (s : ℝ) : ℝ := (1 + K) * η + (Iio (b - a)).indicator (fun _ => M) s
  have indicator_integrable := intervalIntegrable_moment M (b - a) T'
  have extra_nonneg (s : ℝ) : 0 ≤ extra s :=
    add_nonneg (by positivity) (indicator_nonneg (fun _ _ => M_nonneg) _)
  have apart := (clocked.spreading a).norm_sub_le_of_rate T'_mem w_law law' K_nonneg extra_nonneg
    (intervalIntegrable_const.add indicator_integrable) (fun s s_mem => by
      have now := rates s s_mem
      have split := norm_sub_le_norm_sub_add_norm_sub (y' s) (w s) (y (since b a s))
      have := mul_le_mul_of_nonneg_left (split.trans (add_le_add_right (w_near s s_mem) _)) K_nonneg
      simp only [extra]
      linarith) t t_mem
  have added : ∫ s in 0..T', extra s ≤ ((1 + K) * T₀ + M) * η := by
    simp only [extra]
    rw [intervalIntegral.integral_add intervalIntegrable_const indicator_integrable,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have short : ∫ s in 0..T', (Iio (b - a)).indicator (fun _ => M) s ≤ η * M := by
      have more : (Iio (b - a)).indicator (fun _ => M) ≤ (Iio δ).indicator fun _ => M := by
        refine indicator_le_indicator_of_subset (fun s s_mem => ?_) (fun _ => M_nonneg)
        exact lt_of_lt_of_le s_mem ((neg_sub a b ▸ neg_le_abs (a - b)).trans near)
      refine (intervalIntegral.integral_mono_on T'_nonneg indicator_integrable
        (intervalIntegrable_moment M δ T') fun s _ => more s).trans
        ((integral_moment_le M_nonneg δ_pos.le T'_nonneg).trans
          (mul_le_mul_of_nonneg_right δ_η M_nonneg))
    have long := mul_le_mul_of_nonneg_right T'_mem.2 (by positivity : 0 ≤ (1 + K) * η)
    linarith
  have exp_le : Real.exp (A * K * t) ≤ Real.exp (A * K * T₀) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (t_mem.2.trans T'_mem.2) (by positivity))
  have sum_le : ‖y' 0 - w 0‖ + ∫ s in 0..T', extra s ≤ (3 + (1 + K) * T₀ + M) * η := by linarith
  have bound := mul_le_mul (mul_le_mul_of_nonneg_left sum_le A_pos.le) exp_le (Real.exp_pos _).le
    (by positivity)
  have split := norm_sub_le_norm_sub_add_norm_sub (y' t) (w t) (y (since b a t))
  have last := w_near t t_mem
  have whole : A * ((3 + (1 + K) * T₀ + M) * η) * Real.exp (A * K * T₀) + η = ε / 2 := by
    rw [← η_growth]
    simp only [growth]
    ring
  linarith

end IsClocked

/-- **What is asked of laws by the clock whose limits are to spread**, as `j` maps their courses. -/
structure IsNearlyClocked {F : Type*} [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : ℝ → SpreadingLaw E) (j : E →L[ℝ] F) (T₀ A : ℝ) : Prop where
  /-- the limits of each are to spread -/
  spreading : ∀ a, IsNearlySpreading (S a) j T₀ A
  /-- what has gone on for a while obeys the law of the later time -/
  later : ∀ {a T r : ℝ} {g y : ℝ → E}, S a T g y → r ∈ Icc 0 T →
    S (a + r) (T - r) (fun t => g (t + r)) fun t => y (t + r)
  /-- near each state there is one that hardly moves in a short enough moment before any time -/
  settles : ∀ b x, ∀ ε > 0, ∃ η > 0, ∀ a ∈ Icc (b - η) b, ∃ y, S a (b - a) (fun _ => 0) y ∧
    ∀ t ∈ Icc 0 (b - a), ‖j (y t) - x‖ ≤ ε

/-- **Limits depend on the clock** as laws of spreading may, if the laws that they are limits of
do. -/
theorem isClocked_limitLaw {F : Type*} [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {S : ℝ → SpreadingLaw E} {T₀ A : ℝ} {j : E →L[ℝ] F}
    (clocked : IsNearlyClocked S j T₀ A) (T₀_pos : 0 < T₀) :
    IsClocked (fun a => limitLaw (S a) j) T₀ A where
  spreading a := isSpreading_limitLaw (clocked.spreading a)
  later := by
    intro a T r g y law r_mem
    have T_eq : T = r + (T - r) := by ring
    have T_nonneg := r_mem.1.trans r_mem.2
    refine ⟨law.continuousOn.comp (by fun_prop) fun t t_mem => ⟨by linarith [t_mem.1, r_mem.1],
      by linarith [t_mem.2]⟩, memLp_later r_mem.1 (T_eq ▸ law.square), fun ε ε_pos => ?_⟩
    obtain ⟨h, x, x_law, h_square, x_near, h_near⟩ := law.near ε ε_pos
    refine ⟨fun t => h (t + r), fun t => x (t + r), clocked.later x_law r_mem,
      memLp_later r_mem.1 (T_eq ▸ h_square), fun t t_mem =>
        x_near _ ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩, ?_⟩
    have integrable := intervalIntegrable_norm_sub (j.comp_memLp' h_square) law.square
      ⟨T_nonneg, le_rfl⟩
    refine le_trans ?_ h_near
    rw [intervalIntegral.integral_comp_add_right (fun s => ‖j (h s) - g s‖), zero_add,
      sub_add_cancel]
    exact intervalIntegral.integral_mono_interval r_mem.1 r_mem.2 le_rfl
      (.of_forall fun _ => norm_nonneg _) integrable
  settles b x ε ε_pos := by
    have one_le := (clocked.spreading b).one_le
    obtain ⟨η, η_pos, settles⟩ := clocked.settles b x (ε / (2 * A)) (by positivity)
    refine ⟨min η T₀, by positivity, fun a a_mem y law start t t_mem => ?_⟩
    have a_near : b - a ∈ Icc 0 T₀ :=
      ⟨sub_nonneg.mpr a_mem.2, by linarith [a_mem.1, min_le_right η T₀]⟩
    obtain ⟨z, z_law, still⟩ := settles a ⟨by linarith [a_mem.1, min_le_left η T₀], a_mem.2⟩
    have z_limit := limitLaw_of_law (clocked.spreading a) z_law
    have apart := law.norm_sub_le (clocked.spreading a) a_near z_limit t t_mem
    simp only [map_zero, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero] at apart
    rw [start, norm_sub_rev x] at apart
    have started := mul_le_mul_of_nonneg_left (still 0 ⟨le_rfl, a_near.1⟩)
      (zero_le_one.trans one_le)
    have half : A * (ε / (2 * A)) = ε / 2 := by field_simp
    have less : ε / (2 * A) ≤ ε / 2 := div_le_div_of_nonneg_left ε_pos.le two_pos (by linarith)
    have := norm_sub_le_norm_sub_add_norm_sub (y t) (j (z t)) x
    linarith [still t t_mem]

end MicroSimulator
