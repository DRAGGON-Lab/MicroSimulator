module

public import MicroSimulator.Coupling.Colony.AnsweringFlow /- sq_norm_contents_sub_le -/
public import MicroSimulator.Coupling.Colony.NearCourse /- exists_near_since -/

/-!
# Near colonies in flows that answer them

`MovingColony.IsCourse.exists_near` is the continuous dependence of a course on everything that
decides it, where the flow answers what the cells sense: on the start, on the colony, and on how
the flow answers. The start may come a moment earlier or later as well.

The flow that the first course makes is, once made, a flow like any other. So the proof lets the
first colony start again in that flow, from the same state, at the time at which the second colony
starts. This *restarted* course is near the first one by `IsCourse.exists_near_since`. It goes by
the same clock as the second course, so the two are compared by what their colonies and their flows
do differently. For that the restarted course must not be too steep, and its signals must not be too
high, whenever it starts. `exists_steepness_le` says the first, and `exists_signal_le` the second.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.MovingColony

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume] {colony : MovingColony device.volume κ ι J}
  {level : κ → ℝ → σ → ℝ} {ports : κ → ℝ → (J → ℝ) → σ → ℝ}
  {D : κ → ℝ → Lp ℝ ⊤ device.volume} {slowed : κ → (J → ℝ) → Lp ℝ ⊤ device.volume}
  {u : ℝ → device.Flow} {T α β : ℝ}
  {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ} {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}
  {flow : ℝ → Senses κ ι J → device.Flow}

variable (colony ports slowed flow) in
/-- **Courses that start at the time `a`** in a flow that answers what the cells sense, by a
clock that the flow, the ports, and the rates of the colony follow. The ports and the diffusivities
answer the numbers of the cells. -/
abbrev IsAnsweredFrom (a T : ℝ) (c₀ : κ → Lp ℝ 2 device.volume) (z₀ : J → ℝ)
    (p : ℝ → κ → device.SoluteField) (z : ℝ → J → ℝ) : Prop :=
  (colony.later a).IsCourse (fun k t => ports k (a + t) (z t)) (fun k t => slowed k (z t))
    (fun t => flow (a + t) (colony.sensed p z t)) T c₀ z₀ p z

/-- **From each start at each time there is one such course.** -/
theorem IsCourse.unique_answered {a : ℝ} (course :
    colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p z)
    {p' : ℝ → κ → device.SoluteField} {z' : ℝ → J → ℝ}
    (course' : colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p' z')
    (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β) (answers : IsTimedRate flow)
    (T_nonneg : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, (∀ k, (p t k).fst = (p' t k).fst) ∧ z t = z' t :=
  IsCourse.unique_of_answer (flow := fun t => flow (a + t)) (ports := fun k t => ports k (a + t))
    course course' (fun k => (carries k).later a) (answers.later a) T_nonneg

/-- And there is one for as long as its contents stay bounded. -/
theorem exists_isAnsweredFrom (a : ℝ)
    (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β) (T_nonneg : 0 ≤ T)
    (answers : IsTimedRate flow) (supplies : ∀ t s, device.Supplies (flow t s).1)
    (c₀_nonneg : ∀ k, 0 ≤ c₀ k)
    (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M)
    (z₀_nonneg : ∀ j, ¬colony.signed j → 0 ≤ z₀ j)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) {B : ℝ}
    (bound : ∀ t ∈ Icc 0 T, ∀ p z, colony.IsAnsweredFrom ports slowed flow a t c₀ z₀ p z →
      ‖contents (fun k => (p t k).fst) (z t)‖ ≤ B) :
    ∃ p z, colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p z :=
  exists_isCourse_of_answer (colony := colony.later a) (flow := fun t => flow (a + t))
    (ports := fun k t => ports k (a + t))
    (fun k => (carries k).later a) T_nonneg (answers.later a)
      (fun t => supplies (a + t)) c₀_nonneg c₀_bounded z₀_nonneg whole bound

/-! ### How high the signals get -/

/-- **How high the signals of a colony get** has one bound, whatever flow of limited energy carries
them and whenever they start, as long as the contents are at most `R`. -/
theorem exists_signal_le (carries : ∀ k, device.Carries (level k) (D k) α β u) (T : ℝ)
    (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M) (R : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {u : ℝ → device.Flow} {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}
      {a T' : ℝ}, T' ∈ Icc 0 T → MemLp u 2 (volume.restrict (Icc 0 T')) →
      (colony.later a).IsCourse (fun k t => level k (a + t)) (fun k t => D k (a + t)) u T'
        c₀ z₀ p z →
      (∀ t ∈ Icc 0 T', ‖contents (fun k => (p t k).fst) (z t)‖ ≤ R) →
        ∀ k, ∀ t ∈ Icc 0 T', ∀ᵐ x ∂device.volume, |(p t k).fst x| ≤ N := by
  obtain ⟨G, _, _, G_nonneg, _, _, rates_le⟩ := colony.exists_rates_le R
  choose W W_nonneg near_le using fun i => (colony.near_varies i).most_le R
  choose M start_le using c₀_bounded
  choose H level_le using fun k => (carries k).level_bounded
  let g : ℝ := ∑ i, G * W i + ∑ k, (colony.feed k).most
  have g_nonneg : 0 ≤ g := add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg G_nonneg (W_nonneg i))
    (Finset.sum_nonneg fun k _ => (colony.feed k).most_nonneg)
  let B (k : κ) : ℝ := |H k| + |M k|
  have B_nonneg (k : κ) : 0 ≤ B k := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ k, B k + g * |T|, add_nonneg (Finset.sum_nonneg fun k _ => B_nonneg k)
    (mul_nonneg g_nonneg (abs_nonneg T)), ?_⟩
  intro u p z a T' T'_mem u_square course within k t t_mem
  have grows : Integrates T' (fun t => B k + g * t) fun _ => g :=
    ⟨intervalIntegrable_const, fun t _ => by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring⟩
  have above (t : ℝ) (t_nonneg : 0 ≤ t) : B k ≤ B k + g * t :=
    le_add_of_nonneg_right (mul_nonneg g_nonneg t_nonneg)
  have made_le (t) (t_mem : t ∈ Icc 0 T') : ∀ᵐ x ∂device.volume, colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst x ≤ g := by
    set y := contents (fun k => (p t k).fst) (z t)
    have less := colony.signalRate_le (s := colony.senses y) k (fun i => norm_nonneg _)
      (course.c_nonneg t t_mem k)
    have each (i : ι) : (colony.releases (colony.senses y) i k •
        (colony.near (colony.senses y).2 i).field (μ := device.volume) 2 : Lp ℝ 2 device.volume)
          =ᵐ[device.volume] fun x =>
            colony.releases (colony.senses y) i k * (colony.near (colony.senses y).2 i).w x := by
      filter_upwards [Lp.coeFn_smul (colony.releases (colony.senses y) i k)
        ((colony.near (colony.senses y).2 i).field (μ := device.volume) 2),
        (colony.near (colony.senses y).2 i).coeFn_field (p := 2)] with x scaled same
      rw [scaled, Pi.smul_apply, same, smul_eq_mul]
    filter_upwards [(Lp.coeFn_le _ _).mpr less, ae_all_iff.mpr each,
      Lp.coeFn_finsetSum Finset.univ fun i => colony.releases (colony.senses y) i k •
        (colony.near (colony.senses y).2 i).field (μ := device.volume) 2,
      Lp.coeFn_add (∑ i, colony.releases (colony.senses y) i k •
        (colony.near (colony.senses y).2 i).field (μ := device.volume) 2)
          ((colony.feed k).field (μ := device.volume) 2),
      (colony.feed k).coeFn_field (p := 2)] with x le each sum both fed
    refine le.trans (both.trans_le ?_)
    rw [Pi.add_apply, sum, fed]
    refine add_le_add ?_ (((colony.feed k).le_most x).trans (Finset.single_le_sum
      (fun k _ => (colony.feed k).most_nonneg) (Finset.mem_univ k)))
    rw [Finset.sum_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [each i]
    exact mul_le_mul ((le_abs_self _).trans (rates_le y (within t t_mem) i k).1)
      (((colony.near (colony.senses y).2 i).le_most x).trans
        (near_le i _ ((norm_snd_le y).trans (within t t_mem))))
      ((colony.near _ i).nonneg x) G_nonneg
  have below := (course.signals k).le (carries k).inside
    (((carries k).later a).diffusing T') le_rfl u_square
    (course.memLp_signalRate T'_mem.1 k) grows (memLp_const g)
    (fun t t_mem => (B_nonneg k).trans (above t t_mem.1))
    (.of_forall fun t t_mem i => ((level_le k _ i).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _)))).trans (above t t_mem.1))
    (by
      rw [course.c_start]
      filter_upwards [start_le k] with x le
      exact (((le_abs_self _).trans le).trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (abs_nonneg _)))).trans (above 0 le_rfl))
    (.of_forall made_le) t_mem
  filter_upwards [below, (Lp.coeFn_nonneg _).mpr (course.c_nonneg t t_mem k)] with x le nonneg
  rw [abs_of_nonneg nonneg]
  exact le.trans (add_le_add (Finset.single_le_sum (fun k _ => B_nonneg k) (Finset.mem_univ k))
    (mul_le_mul_of_nonneg_left ((t_mem.2.trans T'_mem.2).trans (le_abs_self T)) g_nonneg))

/-! ### Two courses at the same time of the clock -/

/-- **There is a small start** that stays small when it grows by the factors `Λ` and `E`. -/
private theorem exists_start_le {ρ Λ E : ℝ} (ρ_pos : 0 < ρ) (Λ_ge : 1 ≤ Λ) (E_ge : 1 ≤ E) :
    ∃ θ > 0, θ ≤ ρ ∧ 2 * (θ * Λ) ^ 2 * E < ρ ^ 2 := by
  have Λ_pos : 0 < Λ := one_pos.trans_le Λ_ge
  have E_pos : 0 < E := one_pos.trans_le E_ge
  refine ⟨ρ / (2 * Λ * E), by positivity, div_le_self ρ_pos.le (by nlinarith), ?_⟩
  have same : 2 * (ρ / (2 * Λ * E) * Λ) ^ 2 * E = ρ ^ 2 / (2 * E) := by
    field_simp
  rw [same, div_lt_iff₀ (by positivity)]
  have : 0 < ρ ^ 2 := by positivity
  nlinarith

/-- **Courses that start near each other stay within `ρ`**, if their colonies, flows, levels, and
diffusivities follow each other for as long as they do so. The time is at most `T₀`, and the first
course is no steeper than `G`. -/
theorem IsCourse.norm_contents_sub_lt {colony' : MovingColony device.volume κ ι J}
    {level level' : κ → ℝ → σ → ℝ} {D D' : κ → ℝ → Lp ℝ ⊤ device.volume}
    {u u' : ℝ → device.Flow} {c₀' : κ → Lp ℝ 2 device.volume} {z₀' : J → ℝ}
    {p' : ℝ → κ → device.SoluteField} {z' : ℝ → J → ℝ}
    (course : colony.IsCourse level D u T c₀ z₀ p z)
    (course' : colony'.IsCourse level' D' u' T c₀' z₀' p' z')
    (admits : ∀ k, device.Admits (level k))
    (diffuses : ∀ k, device.Diffuses (Icc 0 T) (D k) α β)
    (diffuses' : ∀ k, device.Diffuses (Icc 0 T) (D' k) α β)
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (volume.restrict (Icc 0 T))) {T₀ K L N G ρ θ Λ : ℝ}
    (T_mem : T ∈ Icc 0 T₀) (L_nonneg : 0 ≤ L) (N_nonneg : 0 ≤ N) (G_nonneg : 0 ≤ G)
    (Λ_eq : Λ = device.leverage α T₀ ((1 + L) * (T₀ + 1)) G) (ρ_pos : 0 < ρ) (ρ_le : ρ ≤ 1)
    (θ_nonneg : 0 ≤ θ) (θ_le : θ ≤ ρ)
    (steep : ∫ s in 0..T, steepness p s ^ 2 ≤ G)
    (start : ‖contents (fun k => (p' 0 k).fst) (z' 0) -
      contents (fun k => (p 0 k).fst) (z 0)‖ ≤ θ)
    (react : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p' t k).fst) (z' t) -
      contents (fun k => (p t k).fst) (z t)‖ ≤ ρ →
        ‖colony'.reaction t (contents (fun k => (p' t k).fst) (z' t)) -
          colony.reaction t (contents (fun k => (p t k).fst) (z t))‖ ≤ θ +
            K * ‖contents (fun k => (p' t k).fst) (z' t) - contents (fun k => (p t k).fst) (z t)‖)
    (answer : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p' t k).fst) (z' t) -
      contents (fun k => (p t k).fst) (z t)‖ ≤ ρ → ‖u' t - u t‖ ≤ θ +
        L * ‖contents (fun k => (p' t k).fst) (z' t) - contents (fun k => (p t k).fst) (z t)‖)
    (level_near : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p' t k).fst) (z' t) -
      contents (fun k => (p t k).fst) (z t)‖ ≤ ρ → ∀ k i,
        |level' k t i - level k t i| ≤ θ + N * ‖z' t - z t‖)
    (slowed_near : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p' t k).fst) (z' t) -
      contents (fun k => (p t k).fst) (z t)‖ ≤ ρ → ∀ k,
        ‖D' k t - D k t‖ ≤ θ + N * ‖z' t - z t‖)
    (small : 2 * (θ * ((1 + N * Λ) * (1 + (T₀ + 2 * (T₀ + G) + Λ)))) ^ 2 *
      Real.exp (2 * ((1 + N * Λ) ^ 2 * (2 * K ^ 2 * T₀ + 8 * L ^ 2 * G)) * T₀) < ρ ^ 2) :
    ∀ t ∈ Icc 0 T, ‖contents (fun k => (p' t k).fst) (z' t) -
      contents (fun k => (p t k).fst) (z t)‖ < ρ := by
  have T₀_nonneg : 0 ≤ T₀ := T_mem.1.trans T_mem.2
  let W : ℝ := (1 + L) * (T₀ + 1)
  have W_nonneg : 0 ≤ W := by positivity
  have Λ_nonneg : 0 ≤ Λ := Λ_eq ▸ Device.leverage_nonneg W_nonneg _ _ _
  let P : ℝ := 1 + N * Λ
  have P_nonneg : 0 ≤ P := by positivity
  refine lt_of_continuousOn ((course'.continuousOn_contents T_mem.1).sub
    (course.continuousOn_contents T_mem.1)).norm (start.trans θ_le) fun t t_mem near => ?_
  have part_mem {s : ℝ} (s_mem : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
  have t_le : t ≤ T₀ := t_mem.2.trans T_mem.2
  have part := course.mono t_mem
  have less : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
  have steep : ∫ s in 0..t, steepness p s ^ 2 ≤ G :=
    (intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
      (.of_forall fun _ => sq_nonneg _) ((intervalIntegrable_iff_integrableOn_Icc_of_le T_mem.1).mpr
        course.memLp_steepness.integrable_sq)).trans steep
  have square : IntervalIntegrable (fun s => steepness p s ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1).mpr part.memLp_steepness.integrable_sq
  have line : IntervalIntegrable (steepness p) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1).mpr
      (part.memLp_steepness.integrable one_le_two)
  have S_le : ∫ s in 0..t, steepness p s ≤ T₀ + G := by
    have bound := intervalIntegral.integral_mono_on t_mem.1 line
      ((intervalIntegrable_const (c := (1 : ℝ))).add square) fun s _ => by
        nlinarith [sq_nonneg (steepness p s - 1), sq_nonneg (steepness p s)]
    rw [intervalIntegral.integral_add intervalIntegrable_const square,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at bound
    linarith
  have H_le : ∫ s in 0..t, (P * (K + 2 * L * steepness p s)) ^ 2 ≤
      P ^ 2 * (2 * K ^ 2 * T₀ + 8 * L ^ 2 * G) := by
    simp only [mul_pow P]
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg P)
    have bound := intervalIntegral.integral_mono_on t_mem.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1).mpr
        ((memLp_const K).add (part.memLp_steepness.const_mul (2 * L))).integrable_sq)
      ((intervalIntegrable_const (c := 2 * K ^ 2)).add (square.const_mul (8 * L ^ 2)))
      fun s _ => add_sq_le.trans_eq (by ring)
    rw [intervalIntegral.integral_add intervalIntegrable_const (square.const_mul _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at bound
    have first := mul_le_mul_of_nonneg_left steep (by positivity : 0 ≤ 8 * L ^ 2)
    have second := mul_le_mul_of_nonneg_right t_le (by positivity : 0 ≤ 2 * K ^ 2)
    exact bound.trans (by linarith)
  have apart : ∫ s in 0..t, ‖u' s - u s‖ ^ 2 ≤ W ^ 2 := by
    refine (intervalIntegral.integral_mono_on t_mem.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1).mpr
        ((u'_square.sub u_square).mono_measure less).norm.integrable_sq)
      (intervalIntegrable_const (c := (1 + L) ^ 2)) fun s s_mem => pow_le_pow_left₀ (norm_nonneg _)
        ((answer s (part_mem s_mem) (near s s_mem)).trans (by
          linarith [mul_le_mul_of_nonneg_left ((near s s_mem).trans ρ_le) L_nonneg])) 2).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right t_mem.2
  have compared := part.sq_norm_contents_sub_le (course'.mono t_mem) admits
    (fun k => (diffuses k).mono sub) (fun k => (diffuses' k).mono sub)
    (u_square.mono_measure less) (u'_square.mono_measure less) θ_nonneg N_nonneg
    (fun s s_mem => react s (part_mem s_mem) (near s s_mem))
    (fun s s_mem => answer s (part_mem s_mem) (near s s_mem))
    (fun s s_mem => level_near s (part_mem s_mem) (near s s_mem))
    (fun s s_mem => slowed_near s (part_mem s_mem) (near s s_mem)) W_nonneg apart steep
    (Λ_eq ▸ Device.leverage_mono W_nonneg G_nonneg t_le) H_le S_le t ⟨t_mem.1, le_rfl⟩
  refine (sq_lt_sq₀ (norm_nonneg _) ρ_pos.le).mp (compared.trans_lt (lt_of_le_of_lt ?_ small))
  have sum := add_le_add start (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left t_le (2 * (T₀ + G))) Λ) θ_nonneg)
  rw [show θ * ((1 + N * Λ) * (1 + (T₀ + 2 * (T₀ + G) + Λ))) =
    P * (θ + θ * (T₀ + 2 * (T₀ + G) + Λ)) by ring]
  have t_nonneg := t_mem.1
  gcongr

/-! ### The course that starts again -/

omit [IsFiniteMeasure device.volume] in
/-- A colony is near itself. -/
theorem isNear_self (colony : MovingColony device.volume κ ι J) (M : ℝ) {δ : ℝ} (δ_nonneg : 0 ≤ δ) :
    colony.IsNear colony M δ :=
  ⟨fun _ _ _ _ => by simpa, fun _ _ _ _ => by simpa, fun _ _ _ => by simpa, fun _ _ => by simpa,
    fun _ _ => by simpa, rfl⟩

/-- **A course may start again at a near time**, from the same state and in the same flow. The
course that does so is near the first one, at the same time of the clock. -/
theorem IsCourse.exists_restarted {b : ℝ} (course : colony.IsCourseFrom level D u b T c₀ z₀ p z)
    (carries : ∀ k, device.Carries (level k) (D k) α β u) (T_nonneg : 0 ≤ T) {ε : ℝ}
    (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ a T', |a - b| ≤ δ → 0 ≤ T' → a + T' ≤ b + T →
      ∃ q w, colony.IsCourseFrom level D u a T' c₀ z₀ q w ∧ ∀ t ∈ Icc 0 T',
        (∀ k, ‖(q t k).fst - (p (since b a t) k).fst‖ < ε) ∧ ‖w t - z (since b a t)‖ < ε ∧
          ‖contents (fun k => (q t k).fst) (w t) -
            contents (fun k => (p (since b a t) k).fst) (z (since b a t))‖ < ε := by
  obtain ⟨M, near⟩ := course.exists_near_since carries T_nonneg
  obtain ⟨L, -, takes_le⟩ := colony.exists_takes_le_read M
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  let A := ‖toAmount device.volume‖ + 1
  have A_pos : 0 < A := by positivity
  let ε' := min ε (ε / (2 * A))
  have ε'_pos : 0 < ε' := by positivity
  obtain ⟨δ, δ_pos, near⟩ := near L ε' ε'_pos
  have all {a T' : ℝ} (a_near : |a - b| ≤ δ) (T'_nonneg : 0 ≤ T') (ends : a + T' ≤ b + T)
      {q : ℝ → κ → device.SoluteField} {w : ℝ → J → ℝ}
      (again : colony.IsCourseFrom level D u a T' c₀ z₀ q w) (t) (t_mem : t ∈ Icc 0 T') :
      (∀ k, ‖(q t k).fst - (p (since b a t) k).fst‖ < ε) ∧ ‖w t - z (since b a t)‖ < ε ∧
        ‖contents (fun k => (q t k).fst) (w t) -
          contents (fun k => (p (since b a t) k).fst) (z (since b a t))‖ < ε := by
    obtain ⟨signals, numbers⟩ := near colony (colony.isNear_self M δ_pos.le) takes_le a c₀ z₀ q w T'
      a_near T'_nonneg ends
      (fun k => by simpa using δ_pos.le) (by simpa using δ_pos.le) again t t_mem
    have le : ε' ≤ ε := min_le_left _ _
    refine ⟨fun k => (signals k).trans_le le, numbers.trans_le le, ?_⟩
    refine max_lt ((pi_norm_lt_iff ε_pos).mpr fun k => ?_) (numbers.trans_le le)
    change ‖toAmount _ (q t k).fst - toAmount _ (p (since b a t) k).fst‖ < ε
    rw [← map_sub]
    refine (((toAmount device.volume).le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right
      zero_le_one) ((signals k).le.trans (min_le_right _ _)) (norm_nonneg _)
        A_pos.le)).trans_lt ?_
    rw [show A * (ε / (2 * A)) = ε / 2 by field_simp]
    exact half_lt_self ε_pos
  refine ⟨δ, δ_pos, fun a T' a_near T'_nonneg ends => ?_⟩
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  obtain ⟨q, w, again⟩ := (colony.later a).exists_isCourse (level := fun k t => level k (a + t))
    (D := fun k t => D k (a + t)) (u := fun t => u (a + t)) (c₀ := c₀) (z₀ := z₀) (B := R + ε)
    (fun k => (carries k).later a) T'_nonneg
    (fun k => by
      rw [← course.c_start k]
      exact course.c_nonneg 0 zero_mem k)
    (fun k => by
      obtain ⟨M, le⟩ := (course.signals k).bounded
      rw [← course.c_start k]
      exact ⟨M, le 0 zero_mem⟩)
    (fun j unsigned => by
      rw [← course.z_start]
      exact course.z_nonneg 0 zero_mem j unsigned)
    fun t t_mem q w again => by
      have ends' : a + t ≤ b + T := by linarith [t_mem.2]
      have now : t ∈ Icc 0 t := ⟨t_mem.1, le_rfl⟩
      have close := (all a_near t_mem.1 ends' again t now).2.2
      have size := within _ (since_mem T_nonneg ends' now)
      linarith [norm_le_norm_add_norm_sub' (contents (fun k => (q t k).fst) (w t))
        (contents (fun k => (p (since b a t) k).fst) (z (since b a t)))]
  exact ⟨q, w, again, all a_near T'_nonneg ends again⟩

/-- **A near colony follows the first one that starts again with it.** There is one flow `v`, and
there are levels and diffusivities, which the first course makes, one height `N` that the signals of
the restarted course stay below, and one bound `G` on how steep they are. The contents of the second
colony are near those of the restarted course, its flow is near `v`, its ports stand near those
levels, and its signals diffuse nearly as fast. -/
theorem IsCourse.exists_followed {b : ℝ}
    (course : colony.IsAnsweredFrom ports slowed flow b T c₀ z₀ p z)
    (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β) (answers : IsTimedRate flow)
    (supplies : ∀ t s, device.Supplies (flow t s).1) (T_nonneg : 0 ≤ T) :
    ∃ (v : ℝ → device.Flow) (level : κ → ℝ → σ → ℝ) (D : κ → ℝ → Lp ℝ ⊤ device.volume)
      (N G M : ℝ), 0 ≤ N ∧ (∀ k, device.Carries (level k) (D k) α β v) ∧
      (∀ a T, MemLp (fun t => v (a + t)) 2 (volume.restrict (Icc 0 T))) ∧
      ∀ ρ > 0, ∃ δ > 0, ∀ (colony' : MovingColony device.volume κ ι J)
        (flow' : ℝ → Senses κ ι J → device.Flow) (ports' : κ → ℝ → (J → ℝ) → σ → ℝ)
        (slowed' : κ → (J → ℝ) → Lp ℝ ⊤ device.volume),
        colony.IsNear colony' M δ → IsTimedRate flow' →
        (∀ t s, ‖s‖ ≤ M → ‖flow' t s - flow t s‖ ≤ δ) →
        (∀ t z, ‖z‖ ≤ M → ∀ k i, |ports' k t z i - ports k t z i| ≤ δ) →
        (∀ k, device.DiffusesAmong (slowed' k) α β) →
        (∀ z, ‖z‖ ≤ M → ∀ k, ‖slowed' k z - slowed k z‖ ≤ δ) →
        ∀ a c₀' z₀' p' z' T', |a - b| ≤ δ → 0 ≤ T' →
          a + T' ≤ b + T → (∀ k, ‖c₀' k - c₀ k‖ ≤ δ) → ‖z₀' - z₀‖ ≤ δ →
            colony'.IsAnsweredFrom ports' slowed' flow' a T' c₀' z₀' p' z' →
              ∃ q w, colony.IsCourseFrom level D v a T' c₀ z₀ q w ∧
                ∫ s in 0..T', steepness q s ^ 2 ≤ G ∧ ∀ t ∈ Icc 0 T',
                (∀ k, ∀ᵐ x ∂device.volume, |(q t k).fst x| ≤ N) ∧
                (∀ k, ‖(q t k).fst - (p (since b a t) k).fst‖ < ρ) ∧
                ‖contents (fun k => (q t k).fst) (w t) -
                  contents (fun k => (p (since b a t) k).fst) (z (since b a t))‖ < ρ ∧
                ‖contents (fun k => (p' t k).fst) (z' t) -
                  contents (fun k => (q t k).fst) (w t)‖ < ρ ∧
                ‖flow' (a + t) (colony'.sensed p' z' t) - v (a + t)‖ ≤ ρ ∧
                (∀ k i, |ports' k (a + t) (z' t) i - level k (a + t) i| ≤ ρ) ∧
                ∀ k, ‖slowed' k (z' t) - D k (a + t)‖ ≤ ρ := by
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within 0 zero_mem)
  -- the flow that the first course makes, its levels, and its diffusivities
  obtain ⟨v, measurable, ⟨W, v_le⟩, v_eq⟩ :=
    answers.exists_along T_nonneg (course.continuousOn_sensed T_nonneg) b
  obtain ⟨S, z_gentle⟩ := course.exists_gentle T_nonneg
  let level (k : κ) (t : ℝ) : σ → ℝ := ports k t (z (projIcc 0 T T_nonneg (-b + t)))
  let D (k : κ) (t : ℝ) : Lp ℝ ⊤ device.volume :=
    slowed k (z (projIcc 0 T T_nonneg (-b + t)))
  have carries' (k : κ) : device.Carries (level k) (D k) α β v :=
    (carries k).carries (gentle_later z_gentle (-b)) measurable.aestronglyMeasurable ⟨W, v_le⟩
      fun t => by
      have now := v_eq (t - b)
      rw [add_sub_cancel] at now
      rw [now]
      exact supplies _ _
  have given : colony.IsCourseFrom level D v b T c₀ z₀ p z :=
    (course.congr_flow T_nonneg fun t t_mem => by
      rw [v_eq, projIcc_of_mem T_nonneg t_mem]
      rfl).congr_media T_nonneg (fun t t_mem k => by
        simp only [level, neg_add_cancel_left, projIcc_of_mem T_nonneg t_mem]) fun t t_mem k => by
        simp only [D, neg_add_cancel_left, projIcc_of_mem T_nonneg t_mem]
  have v_since {a T' t : ℝ} (ends : a + T' ≤ b + T) (t_mem : t ∈ Icc 0 T') :
      v (a + t) = flow (a + t) (colony.sensed p z (since b a t)) := by
    have now := v_eq (t + (a - b))
    rw [show b + (t + (a - b)) = a + t by ring, coe_projIcc,
      min_eq_right (by linarith [t_mem.2])] at now
    exact now
  have media_since {a T' t : ℝ} (ends : a + T' ≤ b + T) (t_mem : t ∈ Icc 0 T') (k : κ) :
      level k (a + t) = ports k (a + t) (z (since b a t)) ∧
        D k (a + t) = slowed k (z (since b a t)) := by
    simp only [level, D]
    rw [coe_projIcc, min_eq_right (by linarith [t_mem.2]), show -b + (a + t) = t + (a - b) by ring]
    exact ⟨rfl, rfl⟩
  -- how high and how steep the restarted courses are
  have c₀_bounded (k : κ) : ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M := by
    obtain ⟨M, le⟩ := (course.signals k).bounded
    rw [← course.c_start k]
    exact ⟨M, le 0 zero_mem⟩
  obtain ⟨N, N_nonneg, high_le⟩ := exists_signal_le (colony := colony) (z₀ := z₀) carries' (T + 1)
    c₀_bounded (R + 1)
  choose H level_le using fun k => (carries k).level_bounded
  obtain ⟨G, G_nonneg, steep_le⟩ := exists_steepness_le (colony := colony) (T := T + 1)
    (levels := fun k => {fun t => level k (b - 1 + t)}) (N := H)
    (D := fun k t => D k (b - 1 + t)) (fun k => (carries' k).stepped (b - 1) (T + 1) (by linarith))
    (by
      rintro k _ rfl
      exact (carries' k).later (b - 1)) (by
      rintro k _ rfl
      exact fun t => level_le k _ _) W ‖c₀‖ (R + 1)
  obtain ⟨K, K_nonneg, react⟩ := colony.exists_reaction_sub_le (R + 2)
  obtain ⟨m, m_nonneg, senses_le⟩ := (colony.isLipschitzWithin_senses (R + 2)).exists_le
  obtain ⟨Q, Q_nonneg, senses_near⟩ := colony.isLipschitzWithin_senses (R + 2)
  obtain ⟨L₀, L₀_nonneg, answer⟩ := answers.near (m + (R + 2))
  let L := L₀ * Q
  have L_nonneg : 0 ≤ L := by positivity
  obtain ⟨E, E_nonneg, media_near⟩ := Device.exists_media_sub_le carries (R + 2)
  let Λ : ℝ := device.leverage α (T + 1) ((1 + L) * (T + 1 + 1)) G
  have Λ_nonneg : 0 ≤ Λ := Device.leverage_nonneg (by positivity) _ _ _
  let P : ℝ := 1 + E * Λ
  have P_ge : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  obtain ⟨M, react_near⟩ := colony.exists_reaction_near (R + 2)
  have v_square (a T : ℝ) : MemLp (fun t => v (a + t)) 2 (volume.restrict (Icc 0 T)) :=
    .of_bound (measurable.comp_measurable (measurable_const_add a)).aestronglyMeasurable W
      (.of_forall fun _ => v_le _)
  refine ⟨v, level, D, N, G, max M (m + (R + 2)), N_nonneg, carries', v_square,
    fun ρ₀ ρ₀_pos => ?_⟩
  -- the distances, each small for the next
  let ρ := min 1 (ρ₀ / (L + E + 1))
  have ρ_pos : 0 < ρ := by positivity
  have ρ_le : ρ ≤ 1 := min_le_left _ _
  have ρ_flow : ρ * (L + E + 1) ≤ ρ₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ρ_le₀ : ρ ≤ ρ₀ :=
    (le_mul_of_one_le_right ρ_pos.le (le_add_of_nonneg_left (by positivity))).trans ρ_flow
  obtain ⟨θ, θ_pos, θ_le, θ_small⟩ := exists_start_le ρ_pos
    (one_le_mul_of_one_le_of_one_le P_ge (le_add_of_nonneg_right (by positivity)) :
      1 ≤ P * (1 + (T + 1 + 2 * (T + 1 + G) + Λ)))
    (Real.one_le_exp (by positivity) :
      1 ≤ Real.exp (2 * (P ^ 2 * (2 * K ^ 2 * (T + 1) + 8 * L ^ 2 * G)) * (T + 1)))
  let ρ₁ := min ρ (θ / (2 * (L + E + 1)))
  have ρ₁_pos : 0 < ρ₁ := by positivity
  have ρ₁_le : ρ₁ ≤ ρ := min_le_left _ _
  have ρ₁_flow : ρ₁ * (2 * (L + E + 1)) ≤ θ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨δ₁, δ₁_pos, restarted⟩ := given.exists_restarted carries' T_nonneg ρ₁_pos
  obtain ⟨δ₂, δ₂_pos, react_near⟩ := react_near θ θ_pos
  let A := ‖toAmount device.volume‖ + 1 + L₀ * (R + 2)
  have amount_le : ‖toAmount device.volume‖ ≤ A := by
    have : 0 ≤ L₀ * (R + 2) := by positivity
    linarith
  have sensed_le : 1 + L₀ * (R + 2) ≤ A := by
    linarith [norm_nonneg (toAmount device.volume)]
  have A_ge : 1 ≤ A := (le_add_of_nonneg_right (by positivity)).trans sensed_le
  let δ := min (min 1 δ₁) (min δ₂ (θ / (2 * A)))
  have δ_pos : 0 < δ := by positivity
  have δ_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have δ_restart : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have δ_react : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have δ_start : δ * (2 * A) ≤ θ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right (min 1 δ₁) _).trans (min_le_right _ _))
  have δ_flow : δ ≤ δ * A := le_mul_of_one_le_right δ_pos.le A_ge
  refine ⟨δ, δ_pos, ?_⟩
  intro colony' flow' ports' slowed' colony_near answers' flow_near ports_near diffuses'
    slowed_near a c₀' z₀' p' z' T' a_near T'_nonneg ends c₀_near z₀_near course'
  obtain ⟨q, w, again, close⟩ := restarted a T' (a_near.trans δ_restart) T'_nonneg ends
  have a_ge : b - 1 ≤ a := by linarith [neg_abs_le (a - b)]
  have T'_mem : T' ∈ Icc 0 (T + 1) := ⟨T'_nonneg, by linarith⟩
  let y (t : ℝ) := contents (device := device) (fun k => (p t k).fst) (z t)
  let ŷ (t : ℝ) := contents (device := device) (fun k => (q t k).fst) (w t)
  let y' (t : ℝ) := contents (device := device) (fun k => (p' t k).fst) (z' t)
  have ŷ_le (t) (t_mem : t ∈ Icc 0 T') : ‖ŷ t‖ ≤ R + 1 := by
    have size := within _ (since_mem T_nonneg ends t_mem)
    linarith [norm_le_norm_add_norm_sub' (ŷ t) (y (since b a t)), (close t t_mem).2.2]
  have y'_le (t) (t_mem : t ∈ Icc 0 T') (near : ‖y' t - ŷ t‖ ≤ ρ) : ‖y' t‖ ≤ R + 2 := by
    linarith [norm_le_norm_add_norm_sub' (y' t) (ŷ t), ŷ_le t t_mem]
  -- how far the flows are apart, once the contents are known to be near
  have flows (t) (t_mem : t ∈ Icc 0 T') (near : ‖y' t - ŷ t‖ ≤ ρ) :
      ‖flow' (a + t) (colony'.sensed p' z' t) - v (a + t)‖ ≤ θ + L * ‖y' t - ŷ t‖ := by
    have size' : ‖y' t‖ ≤ R + 2 := y'_le t t_mem near
    have size : ‖y (since b a t)‖ ≤ R + 2 :=
      (within _ (since_mem T_nonneg ends t_mem)).trans (by linarith)
    have apart : ‖y' t - y (since b a t)‖ ≤ ‖y' t - ŷ t‖ + ρ₁ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (y' t) (ŷ t) (y (since b a t)),
        (close t t_mem).2.2]
    have others : ‖colony'.senses (y' t) - colony.senses (y' t)‖ ≤ δ * (R + 2) :=
      (colony.norm_senses_sub_le colony_near δ_pos.le (size'.trans
        ((le_add_of_nonneg_left m_nonneg).trans (le_max_right _ _)))).trans
          (mul_le_mul_of_nonneg_left size' δ_pos.le)
    have sensed' : ‖colony'.senses (y' t)‖ ≤ m + (R + 2) := by
      have := mul_le_of_le_one_left (by linarith : 0 ≤ R + 2) δ_one
      linarith [norm_le_norm_add_norm_sub' (colony'.senses (y' t)) (colony.senses (y' t)),
        senses_le _ size']
    have sensed : ‖colony'.senses (y' t) - colony.senses (y (since b a t))‖ ≤
        δ * (R + 2) + Q * (‖y' t - ŷ t‖ + ρ₁) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (colony.senses (y' t)) _).trans (add_le_add others
        ((senses_near _ _ size' size).trans (mul_le_mul_of_nonneg_left apart Q_nonneg)))
    have answered := (answer (a + t) _ _ sensed' ((senses_le _ size).trans
      (le_add_of_nonneg_right (by linarith)))).trans (mul_le_mul_of_nonneg_left sensed L₀_nonneg)
    have split : L₀ * (δ * (R + 2) + Q * (‖y' t - ŷ t‖ + ρ₁)) =
        δ * (L₀ * (R + 2)) + L * ρ₁ + L * ‖y' t - ŷ t‖ := by
      simp only [L]
      ring
    have error := mul_le_mul_of_nonneg_left sensed_le δ_pos.le
    have slack : 0 ≤ E * ρ₁ := by positivity
    rw [v_since ends t_mem]
    linarith [norm_sub_le_norm_sub_add_norm_sub (flow' (a + t) (colony'.senses (y' t)))
      (flow (a + t) (colony'.senses (y' t))) (flow (a + t) (colony.senses (y (since b a t)))),
      flow_near (a + t) _ (sensed'.trans (le_max_right _ _))]
  have media (t) (t_mem : t ∈ Icc 0 T') (near : ‖y' t - ŷ t‖ ≤ ρ) :
      (∀ k i, |ports' k (a + t) (z' t) i - level k (a + t) i| ≤ θ + E * ‖z' t - w t‖) ∧
        ∀ k, ‖slowed' k (z' t) - D k (a + t)‖ ≤ θ + E * ‖z' t - w t‖ := by
    have size' : ‖z' t‖ ≤ R + 2 := (norm_snd_le (y' t)).trans (y'_le t t_mem near)
    have size : ‖z (since b a t)‖ ≤ R + 2 := (norm_snd_le (y (since b a t))).trans
      ((within _ (since_mem T_nonneg ends t_mem)).trans (by linarith))
    have apart : ‖z' t - z (since b a t)‖ ≤ ‖z' t - w t‖ + ρ₁ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (w t) _).trans
        (add_le_add_right (close t t_mem).2.1.le _)
    have within' := size'.trans ((le_add_of_nonneg_left m_nonneg).trans (le_max_right M _))
    have moved := mul_le_mul_of_nonneg_left apart E_nonneg
    obtain ⟨level_near, diffusivity_near⟩ := media_near _ _ size' size
    have less : 0 ≤ L * ρ₁ := by positivity
    refine ⟨fun k i => ?_, fun k => ?_⟩
    · rw [(media_since ends t_mem k).1]
      linarith [abs_sub_le (ports' k (a + t) (z' t) i) (ports k (a + t) (z' t) i)
        (ports k (a + t) (z (since b a t)) i), ports_near (a + t) (z' t) within' k i,
        level_near (a + t) k i]
    · rw [(media_since ends t_mem k).2]
      linarith [norm_sub_le_norm_sub_add_norm_sub (slowed' k (z' t)) (slowed k (z' t))
        (slowed k (z (since b a t))), slowed_near (z' t) within' k, diffusivity_near k]
  have start : ‖y' 0 - ŷ 0‖ ≤ δ * A := by
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_) ?_
    · change ‖toAmount _ (p' 0 k).fst - toAmount _ (q 0 k).fst‖ ≤ _
      rw [course'.c_start, again.c_start, ← map_sub, mul_comm]
      exact ((toAmount device.volume).le_opNorm _).trans (mul_le_mul
        amount_le (c₀_near k) (norm_nonneg _) (by positivity))
    · change ‖z' 0 - w 0‖ ≤ _
      rw [course'.z_start, again.z_start]
      exact z₀_near.trans δ_flow
  have steep : ∫ s in 0..T', steepness q s ^ 2 ≤ G := by
    refine steep_le (level := fun k t => level k (b - 1 + t)) (r := a - (b - 1)) (a := a)
      (z₀ := z₀) (D := fun k t => D k (a + t)) (fun _ => rfl) (sub_nonneg.mpr a_ge) T'_nonneg
      (by linarith) (fun k => ((carries' k).later a).diffusing T') (v_square a T')
      (fun _ _ => v_le _) (norm_le_pi_norm c₀) ?_ ŷ_le
    have same (s : ℝ) : b - 1 + (a - (b - 1) + s) = a + s := by ring
    simp only [same]
    exact again
  have followed := again.norm_contents_sub_lt course' (fun k => ((carries' k).later a).admits)
    (fun k => ((carries' k).later a).diffusing T')
    (fun k => (diffuses' k).along measurableSet_Icc (course'.continuousOn_numbers T'_nonneg))
    (v_square a T') (course'.memLp_answer (answers'.later a) T'_nonneg) T'_mem L_nonneg E_nonneg
    G_nonneg rfl ρ_pos ρ_le θ_pos.le θ_le steep (start.trans (by linarith)) (fun t t_mem small => by
      have first := react_near colony' (colony_near.mono (le_max_left _ _) δ_react) (a + t) (y' t)
        (y'_le t t_mem small)
      have second := react (a + t) (y' t) (ŷ t) (y'_le t t_mem small)
        ((ŷ_le t t_mem).trans (by linarith))
      exact (norm_sub_le_norm_sub_add_norm_sub _ (colony.reaction (a + t) (y' t)) _).trans
        (add_le_add first second)) flows (fun t t_mem near => (media t t_mem near).1)
    (fun t t_mem near => (media t t_mem near).2) θ_small
  refine ⟨q, w, again, steep, fun t t_mem => ⟨fun k =>
    high_le T'_mem (v_square a T') again ŷ_le k t t_mem,
    fun k => ((close t t_mem).1 k).trans_le (ρ₁_le.trans ρ_le₀),
    (close t t_mem).2.2.trans_le (ρ₁_le.trans ρ_le₀), (followed t t_mem).trans_le ρ_le₀, ?_, ?_⟩⟩
  · have less := mul_le_mul_of_nonneg_left (followed t t_mem).le L_nonneg
    have : 0 ≤ ρ * E := by positivity
    exact (flows t t_mem (followed t t_mem).le).trans (by linarith)
  · have less := mul_le_mul_of_nonneg_left
      ((norm_snd_le (y' t - ŷ t)).trans (followed t t_mem).le) E_nonneg
    have : 0 ≤ ρ * L := by positivity
    change E * ‖z' t - w t‖ ≤ _ at less
    obtain ⟨levels, diffusivities⟩ := media t t_mem (followed t t_mem).le
    exact ⟨fun k i => (levels k i).trans (by linarith),
      fun k => (diffusivities k).trans (by linarith)⟩

/-! ### Near colonies have near courses -/

/-- **Near colonies with near starts have near courses**, as long after their starts, in flows,
between levels, and with diffusivities that answer their cells alike. The cells of the other colony
may take no more of what they read than `L` times as much, for one `L` that is given beforehand. -/
theorem IsCourse.exists_near {b : ℝ}
    (course : colony.IsAnsweredFrom ports slowed flow b T c₀ z₀ p z)
    (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β) (answers : IsTimedRate flow)
    (supplies : ∀ t s, device.Supplies (flow t s).1) (T_nonneg : 0 ≤ T) :
    ∃ M : ℝ, ∀ L : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ (colony' : MovingColony device.volume κ ι J)
      (flow' : ℝ → Senses κ ι J → device.Flow) (ports' : κ → ℝ → (J → ℝ) → σ → ℝ)
      (slowed' : κ → (J → ℝ) → Lp ℝ ⊤ device.volume),
      colony.IsNear colony' M δ →
      (∀ s, ‖s‖ ≤ M → ∀ i k, 0 ≤ s.1 i k → colony'.takes s i k ≤ L * s.1 i k) →
      IsTimedRate flow' → (∀ t s, ‖s‖ ≤ M → ‖flow' t s - flow t s‖ ≤ δ) →
      (∀ k, device.CarriesAnswering (ports' k) (slowed' k) α β) →
      (∀ t z, ‖z‖ ≤ M → ∀ k i, |ports' k t z i - ports k t z i| ≤ δ) →
      (∀ z, ‖z‖ ≤ M → ∀ k, ‖slowed' k z - slowed k z‖ ≤ δ) →
      ∀ a c₀' z₀' p' z', ∀ T' ∈ Icc 0 T, |a - b| ≤ δ → a + T' ≤ b + T →
        (∀ k, ‖c₀' k - c₀ k‖ ≤ δ) → ‖z₀' - z₀‖ ≤ δ →
          colony'.IsAnsweredFrom ports' slowed' flow' a T' c₀' z₀' p' z' →
            ∀ t ∈ Icc 0 T', (∀ k, ‖(p' t k).fst - (p t k).fst‖ < ε) ∧ ‖z' t - z t‖ < ε := by
  obtain ⟨v, level, D, N, G, M, N_nonneg, carried, v_square, follow⟩ :=
    course.exists_followed carries answers supplies T_nonneg
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within 0 ⟨le_rfl, T_nonneg⟩)
  obtain ⟨m, m_nonneg, senses_le⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨K', K'_nonneg, senses_near⟩ := colony.isLipschitzWithin_senses (R + 2)
  obtain ⟨L₀, L₀_nonneg, takes_le⟩ := colony.exists_takes_le_read (m + 1)
  choose G₁ L₁ G₁_nonneg L₁_nonneg made_le using fun k => colony.exists_abs_signalRate_le (R + 1) k
  -- how high the restarted signals get between other ports
  choose H level_le using fun k => (carried k).level_bounded
  let g : ℝ := ∑ k, (G₁ k + L₁ k * N)
  have made_nonneg (k : κ) : 0 ≤ G₁ k + L₁ k * N :=
    add_nonneg (G₁_nonneg k) (mul_nonneg (L₁_nonneg k) N_nonneg)
  have g_nonneg : 0 ≤ g := Finset.sum_nonneg fun k _ => made_nonneg k
  let N' : ℝ := ∑ k, |H k| + N + g * T
  have H_nonneg : 0 ≤ ∑ k, |H k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have N'_nonneg : 0 ≤ N' := by positivity
  -- how far they are from the restarted signals there, for each unit of the difference
  let ω : ℝ := device.volume.real univ ^ (2 : ENNReal).toReal⁻¹ + √(G / α * Real.exp (2 * α * T))
  have ω_nonneg : 0 ≤ ω := by positivity
  have signals_continuous (k : κ) : ContinuousOn (fun t => (p t k).fst) (Icc 0 T) :=
    (course.signals k).continuousOn
  have numbers_continuous : ContinuousOn z (Icc 0 T) :=
    continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg
  refine ⟨max M (max (m + 1) (R + 2)), fun L ε ε_pos => ?_⟩
  -- how the difference of a signal grows with that of its rates
  choose K₂ K₂_nonneg rates using fun k => colony.exists_signalRate_near k
    (L := max L L₀) (L₀_nonneg.trans (le_max_right _ _))
    (s := fun t => colony.senses (contents (fun k => (p t k).fst) (z t))) (signals_continuous k)
    numbers_continuous (fun t t_mem => senses_le _ (within t t_mem)) (fun _ _ _ => rfl)
    (fun t t_mem i => (takes_le _ ((senses_le _ (within t t_mem)).trans (by linarith)) i k
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  choose A A_nonneg grows using fun k => Device.exists_sq_norm_sub_le (device := device) (K := K₂ k)
    (carries k).diffuses.pos T_nonneg
  -- the distances, each small for the next
  let κ₀ := ε / (12 * (∑ k, A k + 1))
  have A_sum : 0 ≤ ∑ k, A k := Finset.sum_nonneg fun k _ => A_nonneg k
  have κ₀_pos : 0 < κ₀ := by positivity
  have κ₀_small (k : κ) : A k * (κ₀ ^ 2 + κ₀ ^ 2) < (ε / 6) ^ 2 := by
    have one : A k ≤ ∑ k, A k := Finset.single_le_sum (fun k _ => A_nonneg k) (Finset.mem_univ k)
    have whole : κ₀ * (12 * (∑ k, A k + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    have : (ε / 6) ^ 2 = κ₀ ^ 2 * (4 * (∑ k, A k + 1) ^ 2) := by
      rw [← whole]
      ring
    have less : A k * 2 < 4 * (∑ k, A k + 1) ^ 2 := by nlinarith
    rw [this, show A k * (κ₀ ^ 2 + κ₀ ^ 2) = κ₀ ^ 2 * (A k * 2) by ring]
    exact mul_lt_mul_of_pos_left less (by positivity)
  obtain ⟨δ₂, ⟨near_rates, δ₂_le⟩, δ₂_pos⟩ := (((eventually_all.mpr fun k =>
    rates k (κ₀ / 4) (by positivity)).and (eventually_mul_le (a := 1) one_pos)).and
      self_mem_nhdsWithin).exists
  rw [one_mul] at δ₂_le
  replace δ₂_pos : 0 < δ₂ := δ₂_pos
  let C := 2 * K' + 1
  have C_pos : 0 < C := by positivity
  let B := 4 * ((N' + 1) * ‖device.stir‖ + (2 + ω) * ∑ k, K₂ k + 1)
  have K₂_sum : 0 ≤ ∑ k, K₂ k := Finset.sum_nonneg fun k _ => K₂_nonneg k
  have B_pos : 0 < B := by positivity
  let ρ := min (min 1 (ε / (6 * (ω + 1)))) (min (δ₂ / (2 * C)) (κ₀ / B))
  have ρ_pos : 0 < ρ := by positivity
  have ρ_one : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have ρ_levels : ρ * (6 * (ω + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp
    ((min_le_left _ _).trans (min_le_right _ _))
  have ρ_ε : ρ ≤ ε / 6 := by linarith [mul_nonneg ρ_pos.le ω_nonneg]
  have ρ_sensed : ρ * (2 * C) ≤ δ₂ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have ρ_rate : ρ * B ≤ κ₀ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ₁, δ₁_pos, follow⟩ := follow ρ ρ_pos
  -- the first course hardly moves in the moment between the starts
  obtain ⟨η, η_pos, moment⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ((continuousOn_pi.mpr
      signals_continuous).prodMk numbers_continuous)) (ε / 3) (by positivity)
  let δ := min (min δ₁ (η / 2)) (min (δ₂ / (2 * (R + 2))) κ₀)
  have δ_pos : 0 < δ := by positivity
  have δ_follow : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have δ_moment : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have δ_sensed : δ * (2 * (R + 2)) ≤ δ₂ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have δ_start : δ ≤ κ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have δ_rate : δ ≤ δ₂ := by nlinarith
  refine ⟨δ, δ_pos, ?_⟩
  intro colony' flow' ports' slowed' near takes'_le answers' flow_near carries' ports_near
    slowed_near a c₀' z₀' p' z' T' T'_mem a_near ends c₀_near z₀_near course' t₀ t₀_mem
  have T'_nonneg := T'_mem.1
  obtain ⟨q, w, again, steep, close⟩ := follow colony' flow' ports' slowed'
    (near.mono (le_max_left _ _) δ_follow) answers'
    (fun t s s_le => (flow_near t s (s_le.trans (le_max_left _ _))).trans δ_follow)
    (fun t z z_le k i => (ports_near t z (z_le.trans (le_max_left _ _)) k i).trans δ_follow)
    (fun k => (carries' k).diffuses)
    (fun z z_le k => (slowed_near z (z_le.trans (le_max_left _ _)) k).trans δ_follow)
    a c₀' z₀' p' z' T' (a_near.trans δ_follow) T'_nonneg ends (fun k => (c₀_near k).trans δ_follow)
    (z₀_near.trans δ_follow) course'
  let y (t : ℝ) := contents (device := device) (fun k => (p (since b a t) k).fst) (z (since b a t))
  let ŷ (t : ℝ) := contents (device := device) (fun k => (q t k).fst) (w t)
  let y' (t : ℝ) := contents (device := device) (fun k => (p' t k).fst) (z' t)
  have ŷ_le (t) (t_mem : t ∈ Icc 0 T') : ‖ŷ t‖ ≤ R + 1 := by
    linarith [norm_le_norm_add_norm_sub' (ŷ t) (y t), within _ (since_mem T_nonneg ends t_mem),
      (close t t_mem).2.2.1]
  -- the restarted signal, between the ports and among the cells of the second course
  have along (k : κ) : device.Diffuses (Icc 0 T') (fun t => slowed' k (z' t)) α β :=
    (carries' k).diffuses.along measurableSet_Icc (course'.continuousOn_numbers T'_nonneg)
  have between (k : κ) : ∃ r : ℝ → device.SoluteField,
      device.IsCarried (fun t => ports' k (a + t) (z' t)) (fun t => slowed' k (z' t)) 0
        (fun t => v (a + t)) T' r
        (fun t => colony.signalRate 2 (colony.senses (ŷ t)) k (q t k).fst) ∧
      (r 0).fst = (q 0 k).fst ∧ ∀ t ∈ Icc 0 T', (∀ᵐ x ∂device.volume, |(r t).fst x| ≤ N' + 1) ∧
        ‖(r t).fst - (q t k).fst‖ ≤ ω * ρ := by
    obtain ⟨S, z'_gentle⟩ := course'.exists_gentle T'_nonneg
    have one : G₁ k + L₁ k * N ≤ g :=
      Finset.single_le_sum (fun k _ => made_nonneg k) (Finset.mem_univ k)
    have steep_one : ∫ s in 0..T', ‖(q s k).snd‖ ^ 2 ≤ G := by
      refine (intervalIntegral.integral_mono_on T'_nonneg
        ((intervalIntegrable_iff_integrableOn_Icc_of_le T'_nonneg).mpr
          (device.fieldSlope.comp_memLp' (again.signals k).square_integrable).norm.integrable_sq)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le T'_nonneg).mpr
          again.memLp_steepness.integrable_sq) fun s _ => ?_).trans steep
      exact pow_le_pow_left₀ (norm_nonneg _) (Finset.single_le_sum
        (f := fun k => ‖(q s k).snd‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) 2
    have level_same (t) (t_mem : t ∈ Icc 0 T') :
        ports' k (a + t) (z' (projIcc 0 T' T'_nonneg t)) = ports' k (a + t) (z' t) := by
      rw [projIcc_of_mem T'_nonneg t_mem]
    obtain ⟨r, signal, start, r_near⟩ := (again.signals k).exists_with_media
      ((carried k).later a).admits (((carries' k).later a).admits z'_gentle)
      (((carried k).later a).diffusing T') (along k) le_rfl (v_square a T')
      (again.memLp_signalRate T'_nonneg k) T'_mem H_nonneg N_nonneg g_nonneg
      (fun t i => (abs_of_nonneg ((carried k).level_nonneg _ i)).trans_le
        ((level_le k _ i).trans ((le_abs_self _).trans (Finset.single_le_sum
          (f := fun k => |H k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))))
      ((close 0 ⟨le_rfl, T'_nonneg⟩).1 k)
      (fun t t_mem => (made_le k (ŷ t) (ŷ_le t t_mem) _ N N_nonneg
        ((close t t_mem).1 k)).mono fun _ le => le.trans one) ρ_pos.le
      (fun t t_mem i => by
        rw [level_same t t_mem]
        exact (close t t_mem).2.2.2.2.2.1 k i)
      (fun t t_mem => (close t t_mem).2.2.2.2.2.2 k) steep_one
    exact ⟨r, signal.congr T'_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl)
      (.of_forall level_same) (.of_forall fun _ _ => rfl), start, fun t t_mem =>
        ⟨(r_near t t_mem).1.mono fun _ le => le.trans (add_le_add_right ρ_one _),
          (r_near t t_mem).2⟩⟩
  choose r r_signal r_start r_near using between
  have r_close (k : κ) (t) (t_mem : t ∈ Icc 0 T') : ‖(r k t).fst - (q t k).fst‖ ≤ ω * ρ :=
    (r_near k t t_mem).2
  have signals_near (k : κ) (t) (t_mem : t ∈ Icc 0 T') : ‖(p' t k).fst - (q t k).fst‖ < ε / 3 := by
    suffices ‖(p' t k).fst - (r k t).fst‖ < ε / 6 by
      linarith [norm_sub_le_norm_sub_add_norm_sub (p' t k).fst (r k t).fst (q t k).fst,
        r_close k t t_mem]
    have grown := grows k T'_mem (along k) (along k) (course'.signals k) (r_signal k)
      (course'.memLp_answer (answers'.later a) T'_nonneg) (v_square a T')
      (course'.memLp_signalRate T'_nonneg k) (again.memLp_signalRate T'_nonneg k)
      (by linarith : 0 ≤ N' + 1) (fun t t_mem => (r_near k t t_mem).1)
      (c := κ₀) (e := 0) (fun t t_mem => ?_) (by simp) t t_mem
    · have first : ‖(p' 0 k).fst - (r k 0).fst‖ ≤ κ₀ := by
        rw [r_start, course'.c_start, again.c_start]
        exact (c₀_near k).trans δ_start
      have steep : 0 ≤ α * ∫ s in 0..t, ‖p' s k - r k s‖ ^ 2 :=
        mul_nonneg (carries k).diffuses.pos.le
          (intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _)
      refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (lt_of_le_of_lt ?_ (κ₀_small k))
      rw [add_zero] at grown
      exact ((le_add_of_nonneg_right steep).trans grown).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) first 2) _) (A_nonneg k))
    · obtain ⟨-, signals, again_near, followed, flows, -, -⟩ := close t t_mem
      have s_mem := since_mem T_nonneg ends t_mem
      have y_le : ‖y t‖ ≤ R := within _ s_mem
      have ŷ_le := ŷ_le t t_mem
      have y'_le : ‖y' t‖ ≤ R + 2 := by linarith [norm_le_norm_add_norm_sub' (y' t) (ŷ t)]
      have apart : ‖y' t - y t‖ ≤ 2 * ρ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub (y' t) (ŷ t) (y t)]
      -- what the cells sense along the two courses
      have sensed : ‖colony.senses (ŷ t) - colony.senses (y t)‖ ≤ δ₂ := by
        have := senses_near (ŷ t) (y t) (ŷ_le.trans (by linarith)) (y_le.trans (by linarith))
        have := mul_le_mul_of_nonneg_left again_near.le K'_nonneg
        simp only [C] at ρ_sensed
        linarith
      have sensed' : ‖colony'.senses (y' t) - colony.senses (y t)‖ ≤ δ₂ := by
        have first := (colony.norm_senses_sub_le near δ_pos.le
          (y'_le.trans ((le_max_right _ _).trans (le_max_right _ _)))).trans
          (mul_le_mul_of_nonneg_left y'_le δ_pos.le)
        have second := (senses_near (y' t) (y t) y'_le (y_le.trans (by linarith))).trans
          (mul_le_mul_of_nonneg_left apart K'_nonneg)
        have := norm_sub_le_norm_sub_add_norm_sub (colony'.senses (y' t)) (colony.senses (y' t))
          (colony.senses (y t))
        simp only [C] at ρ_sensed
        linarith
      have small {s : Senses κ ι J} (s_near : ‖s - colony.senses (y t)‖ ≤ δ₂) : ‖s‖ ≤ m + 1 := by
        linarith [norm_le_norm_add_norm_sub' s (colony.senses (y t)), senses_le _ y_le]
      have rate' := near_rates k colony' (near.mono ((le_max_left _ _).trans (le_max_right _ _))
        δ_rate) _ s_mem _ sensed' (fun i => ⟨norm_nonneg _, (takes'_le _ ((small sensed').trans
          ((le_max_left _ _).trans (le_max_right _ _))) i k (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩) (p' t k).fst
      have rate := near_rates k colony (colony.isNear_self _ δ₂_pos.le) _ s_mem _ sensed
        (fun i => ⟨norm_nonneg _, (takes_le _ (small sensed) i k (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩) (q t k).fst
      have one : K₂ k ≤ ∑ k, K₂ k :=
        Finset.single_le_sum (fun k _ => K₂_nonneg k) (Finset.mem_univ k)
      have K₂_small := mul_le_mul_of_nonneg_right one ρ_pos.le
      have K₂_levels := mul_le_mul_of_nonneg_left K₂_small ω_nonneg
      have signal' := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (p' t k).fst
        (q t k).fst (p (since b a t) k).fst) (K₂_nonneg k)
      have signal := mul_le_mul_of_nonneg_left (signals k).le (K₂_nonneg k)
      have ports := mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub (p' t k).fst
        (r k t).fst (q t k).fst).trans (add_le_add_right (r_close k t t_mem) _)) (K₂_nonneg k)
      have moved := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left flows (norm_nonneg device.stir)) (by linarith : 0 ≤ N' + 1)
      have rates_near := norm_sub_le_norm_sub_add_norm_sub
        (colony'.signalRate 2 (colony'.senses (y' t)) k (p' t k).fst)
        (colony.signalRate 2 (colony.senses (y t)) k (p (since b a t) k).fst)
        (colony.signalRate 2 (colony.senses (ŷ t)) k (q t k).fst)
      rw [norm_sub_rev (colony.signalRate 2 (colony.senses (y t)) k _)] at rates_near
      change ‖colony'.signalRate 2 (colony'.senses (y' t)) k (p' t k).fst -
        colony.signalRate 2 (colony.senses (ŷ t)) k (q t k).fst‖ + _ ≤ _
      simp only [B] at ρ_rate
      linarith
  obtain ⟨-, signals, again_near, followed, -, -, -⟩ := close t₀ t₀_mem
  have moved := moment _ (since_mem T_nonneg ends t₀_mem) t₀ ⟨t₀_mem.1, t₀_mem.2.trans T'_mem.2⟩ (by
    rw [Real.dist_eq]
    exact ((abs_since_sub_le t₀_mem.1).trans (a_near.trans δ_moment)).trans_lt
      (half_lt_self η_pos))
  refine ⟨fun k => ?_, ?_⟩
  · have part : dist (p (since b a t₀) k).fst (p t₀ k).fst < ε / 3 :=
      ((dist_le_pi_dist _ _ k).trans (le_max_left _ _)).trans_lt moved
    rw [dist_eq_norm] at part
    linarith [signals_near k t₀ t₀_mem, signals k,
      norm_sub_le_norm_sub_add_norm_sub (p' t₀ k).fst (q t₀ k).fst (p t₀ k).fst,
      norm_sub_le_norm_sub_add_norm_sub (q t₀ k).fst (p (since b a t₀) k).fst (p t₀ k).fst]
  · have part : dist (z (since b a t₀)) (z t₀) < ε / 3 := (le_max_right _ _).trans_lt moved
    rw [dist_eq_norm] at part
    have first : ‖z' t₀ - w t₀‖ < ρ := (norm_snd_le (y' t₀ - ŷ t₀)).trans_lt followed
    have second : ‖w t₀ - z (since b a t₀)‖ < ρ := (norm_snd_le (ŷ t₀ - y t₀)).trans_lt again_near
    linarith [norm_sub_le_norm_sub_add_norm_sub (z' t₀) (w t₀) (z t₀),
      norm_sub_le_norm_sub_add_norm_sub (w t₀) (z (since b a t₀)) (z t₀)]

end MicroSimulator.MovingColony
