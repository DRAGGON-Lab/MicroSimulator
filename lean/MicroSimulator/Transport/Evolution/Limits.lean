module

public import MicroSimulator.Transport.Evolution.Reacting /- SpreadingLaw, IsSpreading -/

/-!
# Laws of spreading for limits

Cells read amounts, so the state of a colony is measured by amounts: two signals are near if the
integral of their distance is small. The law of a signal is one of square-integrable fields, and not
every field with a finite amount is one. Each is a limit of such fields, though, and a law that
brings no two amounts farther apart extends to limits.

`limitLaw` is that extension, for any law on a space `E` that is mapped into another one, `F`. A
course in `F` obeys it if there is, for each `ε`, a course in `E` that is nearer than `ε` at every
time, and to which nearly the same was added. If two courses in `E` are no farther apart in `F` than
they were at the start and what was added differently since, then the same holds for limits, and
there is a course in `F` from every start, `isSpreading_limitLaw`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MicroSimulator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {S : SpreadingLaw E} {j : E →L[ℝ] F} {T T₀ A : ℝ}

/-- **The law for limits** of courses that obey the law `S`, as `j` maps them. -/
structure limitLaw (S : SpreadingLaw E) (j : E →L[ℝ] F) (T : ℝ) (g y : ℝ → F) : Prop where
  /-- the course is continuous -/
  continuousOn : ContinuousOn y (Icc 0 T)
  /-- what is added is square-integrable in time -/
  square : MemLp g 2 (volume.restrict (Icc 0 T))
  /-- there are courses that obey the law, as near as is asked -/
  near : ∀ ε > 0, ∃ h x, S T h x ∧ MemLp h 2 (volume.restrict (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, ‖j (x t) - y t‖ ≤ ε) ∧ ∫ s in 0..T, ‖j (h s) - g s‖ ≤ ε

/-- **A law that brings no two courses farther apart**, as `j` maps them, than they were at the
start and what was added differently since. -/
def IsContraction (S : SpreadingLaw E) (j : E →L[ℝ] F) (T₀ : ℝ) : Prop :=
  ∀ {T g g' y y'}, T ∈ Icc 0 T₀ → S T g y → S T g' y' → ∀ t ∈ Icc 0 T,
    ‖j (y t) - j (y' t)‖ ≤ ‖j (y 0) - j (y' 0)‖ + ∫ s in 0..t, ‖j (g s) - j (g' s)‖

/-- What obeys the law obeys the law for limits. -/
theorem limitLaw_of_law (spreading : IsSpreading S T₀ A) {g y : ℝ → E} (law : S T g y) :
    limitLaw S j T (fun t => j (g t)) fun t => j (y t) where
  continuousOn := j.continuous.comp_continuousOn (spreading.continuousOn law)
  square := j.comp_memLp' (spreading.square law)
  near ε ε_pos := ⟨g, y, law, spreading.square law, fun t _ => by simpa using ε_pos.le,
    by simpa using ε_pos.le⟩

omit [NormedSpace ℝ F] in
/-- Over a part of the time no more is added than over all of it. -/
theorem integral_norm_mono {h h' : ℝ → F} (square : MemLp h 2 (volume.restrict (Icc 0 T)))
    (square' : MemLp h' 2 (volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ∫ s in 0..t, ‖h s - h' s‖ ≤ ∫ s in 0..T, ‖h s - h' s‖ :=
  intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
    (.of_forall fun _ => norm_nonneg _)
    (intervalIntegrable_norm_sub square square' ⟨t_mem.1.trans t_mem.2, le_rfl⟩)

omit [NormedSpace ℝ F] in
/-- What is added differently, by way of two others. -/
theorem integral_norm_sub_le {a b c d : ℝ → F} {t : ℝ} (t_mem : t ∈ Icc 0 T)
    (a_square : MemLp a 2 (volume.restrict (Icc 0 T)))
    (b_square : MemLp b 2 (volume.restrict (Icc 0 T)))
    (c_square : MemLp c 2 (volume.restrict (Icc 0 T)))
    (d_square : MemLp d 2 (volume.restrict (Icc 0 T))) :
    ∫ s in 0..t, ‖a s - b s‖ ≤
      (∫ s in 0..T, ‖a s - c s‖) + (∫ s in 0..t, ‖c s - d s‖) + ∫ s in 0..T, ‖b s - d s‖ := by
  have first := intervalIntegrable_norm_sub a_square c_square t_mem
  have second := intervalIntegrable_norm_sub c_square d_square t_mem
  have third := intervalIntegrable_norm_sub b_square d_square t_mem
  have all : ∫ s in 0..t, ‖a s - b s‖ ≤
      ∫ s in 0..t, (‖a s - c s‖ + ‖c s - d s‖ + ‖b s - d s‖) := by
    refine intervalIntegral.integral_mono_on t_mem.1
      (intervalIntegrable_norm_sub a_square b_square t_mem) ((first.add second).add third)
      fun s _ => ?_
    have split : a s - b s = (a s - c s) + (c s - d s) - (b s - d s) := by abel
    rw [split]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [intervalIntegral.integral_add (first.add second) third,
    intervalIntegral.integral_add first second] at all
  linarith [integral_norm_mono a_square c_square t_mem, integral_norm_mono b_square d_square t_mem]

/-- **What is added can be taken from a dense part** of a space, but for as little as is asked. -/
theorem exists_memLp_near (dense : DenseRange j) {g : ℝ → F} (T_nonneg : 0 ≤ T)
    (square : MemLp g 2 (volume.restrict (Icc 0 T))) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ h : ℝ → E, MemLp h 2 (volume.restrict (Icc 0 T)) ∧ ∫ s in 0..T, ‖j (h s) - g s‖ ≤ ε := by
  have one : MemLp g 1 (volume.restrict (Icc 0 T)) := square.mono_exponent one_le_two
  let δ : ℝ := ε / (2 * (T + 1))
  have δ_pos : 0 < δ := by positivity
  obtain ⟨simple, near, simple_memLp⟩ := one.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
    (ε := .ofReal (ε / 2)) (by simpa using ε_pos)
  choose pick pick_near using fun x : F => dense.exists_dist_lt x δ_pos
  let h := simple.map pick
  have h_square : MemLp h 2 (volume.restrict (Icc 0 T)) := h.memLp_of_isFiniteMeasure 2 _
  refine ⟨h, h_square, ?_⟩
  have first : IntegrableOn (fun s => ‖g s - simple s‖) (Icc 0 T) :=
    (memLp_one_iff_integrable.mp (one.sub simple_memLp)).norm
  have first_le : ∫ s in 0..T, ‖g s - simple s‖ ≤ ε / 2 := by
    rw [intervalIntegral.integral_of_le T_nonneg, ← integral_Icc_eq_integral_Ioc]
    have measurable := one.aestronglyMeasurable.sub simple_memLp.aestronglyMeasurable
    refine (integral_norm_eq_lintegral_enorm (f := fun s => g s - simple s) measurable).trans_le ?_
    rw [eLpNorm_one_eq_lintegral_enorm measurable] at near
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top near.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have second (s : ℝ) : ‖j (h s) - simple s‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact (pick_near (simple s)).le
  have all : ∫ s in 0..T, ‖j (h s) - g s‖ ≤ ∫ s in 0..T, (δ + ‖g s - simple s‖) := by
    refine intervalIntegral.integral_mono_on T_nonneg (intervalIntegrable_norm_sub
      (j.comp_memLp' h_square) square ⟨T_nonneg, le_rfl⟩) (intervalIntegrable_const.add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr first)) fun s _ => ?_
    have split : j (h s) - g s = (j (h s) - simple s) - (g s - simple s) := by abel
    rw [split]
    exact (norm_sub_le _ _).trans (add_le_add_left (second s) _)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr first),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at all
  have small : T * δ ≤ ε / 2 := by
    have : (T + 1) * δ = ε / 2 := by
      simp only [δ]
      field_simp
    linarith
  linarith

/-- **Two limits are no farther apart** than two courses that obey the law. -/
theorem limitLaw.norm_sub_le (contraction : IsContraction S j T₀) (T_mem : T ∈ Icc 0 T₀)
    {g g' y y' : ℝ → F} (law : limitLaw S j T g y) (law' : limitLaw S j T g' y') :
    ∀ t ∈ Icc 0 T, ‖y t - y' t‖ ≤ ‖y 0 - y' 0‖ + ∫ s in 0..t, ‖g s - g' s‖ := by
  intro t t_mem
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_mem.1⟩
  refine le_of_forall_pos_le_add fun ε ε_pos => ?_
  obtain ⟨h, x, x_law, h_square, x_near, h_near⟩ := law.near (ε / 6) (by positivity)
  obtain ⟨h', x', x'_law, h'_square, x'_near, h'_near⟩ := law'.near (ε / 6) (by positivity)
  have apart := contraction T_mem x_law x'_law t t_mem
  have added := integral_norm_sub_le t_mem (j.comp_memLp' h_square) (j.comp_memLp' h'_square)
    law.square law'.square
  have split (s : ℝ) (s_mem : s ∈ Icc 0 T) :
      ‖y s - y' s‖ ≤ ‖j (x s) - j (x' s)‖ + ε / 6 + ε / 6 := by
    have : y s - y' s = (j (x s) - j (x' s)) - (j (x s) - y s) + (j (x' s) - y' s) := by abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ((_root_.norm_sub_le _ _).trans ?_)
      (x'_near s s_mem))
    exact add_le_add_right (x_near s s_mem) _
  have start : ‖j (x 0) - j (x' 0)‖ ≤ ‖y 0 - y' 0‖ + ε / 6 + ε / 6 := by
    have : j (x 0) - j (x' 0) = (y 0 - y' 0) + (j (x 0) - y 0) - (j (x' 0) - y' 0) := by abel
    rw [this]
    refine (_root_.norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
      (x'_near 0 zero_mem))
    exact add_le_add_right (x_near 0 zero_mem) _
  have := split t t_mem
  simp only [Function.comp_apply] at added
  linarith

/-- **The law for limits is a law of spreading**, with the constant one. -/
theorem isSpreading_limitLaw [CompleteSpace F] (spreading : IsSpreading S T₀ A)
    (dense : DenseRange j) (contraction : IsContraction S j T₀) :
    IsSpreading (limitLaw S j) T₀ 1 where
  one_le := le_rfl
  continuousOn law := law.continuousOn
  square law := law.square
  near T_mem law law' t t_mem := by
    rw [one_mul]
    exact law.norm_sub_le contraction T_mem law' t t_mem
  mono := by
    intro T T' g y law T'_mem
    have sub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right T'_mem.2
    have less : volume.restrict (Icc 0 T') ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono sub le_rfl
    refine ⟨law.continuousOn.mono sub, law.square.mono_measure less, fun ε ε_pos => ?_⟩
    obtain ⟨h, x, x_law, h_square, x_near, h_near⟩ := law.near ε ε_pos
    exact ⟨h, x, spreading.mono x_law T'_mem, h_square.mono_measure less,
      fun t t_mem => x_near t (sub t_mem),
      (integral_norm_mono (j.comp_memLp' h_square) law.square T'_mem).trans h_near⟩
  congr := by
    intro T g g' y y' T_nonneg law same_g same_y
    refine ⟨law.continuousOn.congr fun t t_mem => (same_y t t_mem).symm, law.square.ae_eq
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall same_g)), fun ε ε_pos => ?_⟩
    obtain ⟨h, x, x_law, h_square, x_near, h_near⟩ := law.near ε ε_pos
    refine ⟨h, x, x_law, h_square, fun t t_mem => by rw [← same_y t t_mem]; exact x_near t t_mem,
      ?_⟩
    refine (intervalIntegral.integral_congr fun s s_mem => ?_).trans_le h_near
    rw [uIcc_of_le T_nonneg] at s_mem
    simp only [same_g s s_mem]
  exists_of := by
    intro T g T_mem square x
    have T_nonneg := T_mem.1
    let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have ε_pos (n : ℕ) : 0 < ε n := by positivity
    have ε_tendsto : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose start start_near using fun n => dense.exists_dist_lt x (ε_pos n)
    choose h h_square h_near using fun n => exists_memLp_near dense T_nonneg square (ε_pos n)
    choose w w_law w_start using fun n => spreading.exists_of T_mem (h_square n) (start n)
    have start_le (n : ℕ) : ‖j (w n 0) - x‖ ≤ ε n := by
      rw [w_start, ← dist_eq_norm, dist_comm]
      exact (start_near n).le
    -- two of the courses are near
    have apart (n m : ℕ) (t : ℝ) (t_mem : t ∈ Icc 0 T) :
        ‖j (w n t) - j (w m t)‖ ≤ 2 * ε n + 2 * ε m := by
      have near := contraction T_mem (w_law n) (w_law m) t t_mem
      have added := integral_norm_sub_le t_mem (j.comp_memLp' (h_square n))
        (j.comp_memLp' (h_square m)) square square
      simp only [sub_self, norm_zero, intervalIntegral.integral_zero, Function.comp_apply] at added
      have : j (w n 0) - j (w m 0) = (j (w n 0) - x) - (j (w m 0) - x) := by abel
      rw [this] at near
      linarith [_root_.norm_sub_le (j (w n 0) - x) (j (w m 0) - x), start_le n, start_le m,
        h_near n, h_near m]
    have limit (t : ℝ) (t_mem : t ∈ Icc 0 T) :
        ∃ y, Tendsto (fun n => j (w n t)) atTop (𝓝 y) := by
      refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun n => 4 * ε n)
        (fun n m N n_le m_le => ?_) (by simpa using ε_tendsto.const_mul 4))
      have less {k : ℕ} (le : N ≤ k) : ε k ≤ ε N :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right le 1)
      rw [dist_eq_norm]
      linarith [apart n m t t_mem, less n_le, less m_le]
    choose! y y_limit using limit
    have near (n : ℕ) (t : ℝ) (t_mem : t ∈ Icc 0 T) : ‖j (w n t) - y t‖ ≤ 2 * ε n := by
      have distance := (tendsto_const_nhds (x := j (w n t))).sub (y_limit t t_mem) |>.norm
      have bound : Tendsto (fun m => 2 * ε n + 2 * ε m) atTop (𝓝 (2 * ε n)) := by
        simpa using (ε_tendsto.const_mul 2).const_add (2 * ε n)
      exact le_of_tendsto_of_tendsto' distance bound fun m => apart n m t t_mem
    have uniform : TendstoUniformlyOn (fun n t => j (w n t)) y atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ δ_pos
      have small : ∀ᶠ n in atTop, 2 * ε n < δ := by
        have := ε_tendsto.const_mul 2
        rw [mul_zero] at this
        exact this.eventually_lt_const δ_pos
      filter_upwards [small] with n n_small t t_mem
      rw [dist_comm, dist_eq_norm]
      exact (near n t t_mem).trans_lt n_small
    refine ⟨y, ⟨uniform.continuousOn (.of_forall fun n => j.continuous.comp_continuousOn
      (spreading.continuousOn (w_law n))), square, fun δ δ_pos => ?_⟩, ?_⟩
    · have small : ∀ᶠ n in atTop, 2 * ε n < δ := by
        have := ε_tendsto.const_mul 2
        rw [mul_zero] at this
        exact this.eventually_lt_const δ_pos
      obtain ⟨n, n_small⟩ := small.exists
      exact ⟨h n, w n, w_law n, h_square n, fun t t_mem => (near n t t_mem).trans n_small.le,
        (h_near n).trans (by linarith [ε_pos n])⟩
    · have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
      refine tendsto_nhds_unique (y_limit 0 zero_mem) (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
      exact squeeze_zero (fun _ => norm_nonneg _) start_le ε_tendsto

end MicroSimulator
