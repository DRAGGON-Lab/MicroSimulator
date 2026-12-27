module

public import MicroSimulator.Flow.Stokes.Sides /- Keeps, exists_signs, exists_mem_of_steps -/

/-!
# Drawing the fluid off its walls

`DrawsOff` moves the walls of a device out of the fluid. The field of this module does the reverse:
moved along it, however little, no place of the fluid lies on a wall, and every place of a port
lies outside of the device, `DrawsIn`. A field that is zero behind the ports, read a little farther
along, is then read off the walls, and is zero near the ports.

Such a field exists for the same walls that can be drawn off, those that face one way along each
axis, `exists_drawsIn`. It points into the fluid where a step along an axis leads there, and out of
the device at the ports.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {c : σ → ℝ}

variable (device) in
/-- **A field that draws the fluid off its walls** and out of its ports. -/
structure DrawsIn (μ : ℝ³ → ℝ³) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ μ
  /-- it vanishes far away -/
  compact : HasCompactSupport μ
  /-- the fluid leaves the walls -/
  enters : ∃ T > 0, ∀ t ∈ Ioc 0 T, ∀ x ∈ closure device.Ω, nudge μ t x ∉ closure device.wall
  /-- the ports leave the device -/
  exits : ∃ T > 0, ∀ t ∈ Ioc 0 T, ∀ i, ∀ x ∈ device.port i, nudge μ t x ∉ closure device.Ω

/-- What holds at all times near zero holds up to some time. -/
private theorem exists_time {P : ℝ → Prop} (soon : ∀ᶠ t in 𝓝 0, 0 < t → P t) :
    ∃ T > 0, ∀ t ∈ Ioc 0 T, P t := by
  obtain ⟨T, T_pos, sub⟩ := Metric.eventually_nhds_iff.mp soon
  refine ⟨T / 2, by positivity, fun t t_mem => sub ?_ t_mem.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos t_mem.1]
  linarith [t_mem.2]

/-- **The fluid can be drawn off walls that face one way along each axis.** The set `Ω'` holds the
fluid, and goes on behind the ports. -/
theorem exists_drawsIn (bounded : Bornology.IsBounded device.Ω) (flush : device.Flush axis c)
    {Ω' : Set ℝ³} (over : device.Ω ⊆ Ω') (off : ∀ x ∈ closure device.wall, x ∉ Ω')
    (one_way : ∀ x ∈ closure device.wall, ∀ i, Keeps Ω' i true x ∨ Keeps Ω' i false x)
    (behind : ∀ p, ∀ x ∈ device.port p, ∀ up, Keeps Ω' (axis p) up x) :
    ∃ μ, device.DrawsIn μ := by
  have wall_sub : closure device.wall ⊆ closure device.Ω :=
    closure_minimal (sdiff_subset.trans frontier_subset_closure) isClosed_closure
  have wall_compact : IsCompact (closure device.wall) :=
    bounded.isCompact_closure.of_isClosed_subset isClosed_closure wall_sub
  have port_mem {p : σ} {x : ℝ³} (x_mem : x ∈ device.port p) : x ∈ closure device.Ω :=
    frontier_subset_closure (device.port_subset p x_mem)
  choose s s_ne side using flush.inward
  -- where moving along an axis leads into the fluid, and the ports from which it leads out
  let leads (i : Fin 3) (up : Bool) : Set ℝ³ := closure device.wall ∩ {x | ¬Keeps Ω' i up x}
  let outs (i : Fin 3) (up : Bool) : Set ℝ³ :=
    ⋃ p ∈ flush.busy, {x ∈ device.port p | axis p = i ∧ if up then s p < 0 else 0 < s p}
  have leads_closed (i up) : IsClosed (leads i up) :=
    isClosed_closure.inter (isOpen_keeps Ω' i up).isClosed_compl
  have outs_closed (i up) : IsClosed (outs i up) := by
    refine isClosed_biUnion_finset fun p _ => ?_
    by_cases same : axis p = i ∧ if up then s p < 0 else 0 < s p
    · simpa only [same, and_true, ofPred_mem_eq] using (flush.closed p).isClosed
    · simp only [same, and_false]
      exact isClosed_empty
  have clear (i up up') : Disjoint (leads i up) (outs i up') := by
    refine disjoint_left.mpr fun x x_mem x_out => ?_
    obtain ⟨p, -, x_mem', rfl, -⟩ := mem_iUnion₂.mp x_out
    exact x_mem.2 (behind p x x_mem' up)
  have outs_apart (i) : Disjoint (outs i false) (outs i true) := by
    refine disjoint_left.mpr fun x x_mem x_mem' => ?_
    obtain ⟨p, -, x_p, -, p_pos⟩ := mem_iUnion₂.mp x_mem
    obtain ⟨q, -, x_q, -, q_neg⟩ := mem_iUnion₂.mp x_mem'
    by_cases same : p = q
    · subst same
      simp only [Bool.false_eq_true, ite_false, ite_true] at p_pos q_neg
      linarith
    · exact disjoint_left.mp (flush.apart p q same) x_p x_q
  choose g g_smooth g_down g_up _ using fun i => exists_signs
    ((leads_closed i false).union (outs_closed i false))
    ((leads_closed i true).union (outs_closed i true)) isClosed_empty
    (((disjoint_left.mpr fun x x_mem x_mem' => (one_way x x_mem.1 i).elim x_mem'.2 x_mem.2 :
      Disjoint (leads i false) (leads i true)).union_right (clear i false true)).union_left
        ((clear i true false).symm.union_right (outs_apart i)))
    (disjoint_empty _) (disjoint_empty _)
  let field (x : ℝ³) : ℝ³ := WithLp.toLp 2 fun i => g i x
  have field_smooth : ContDiff ℝ ∞ field := contDiff_piLp' 2 fun i => g_smooth i
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded.closure
  let μ (x : ℝ³) : ℝ³ := χ x • field x
  have μ_smooth : ContDiff ℝ ∞ μ := χ_smooth.smul field_smooth
  have μ_compact : HasCompactSupport μ := χ_compact.smul_right
  have μ_eq {x : ℝ³} (x_mem : x ∈ closure device.Ω) (i : Fin 3) : μ x i = g i x := by
    have one : χ x = 1 := (χ_one x x_mem).self_of_nhds
    simp [μ, field, one]
  have moved {t : ℝ} {x : ℝ³} (x_mem : x ∈ closure device.Ω) (i : Fin 3) :
      nudge μ t x i = x i + t * g i x := by
    rw [← μ_eq x_mem]
    rfl
  obtain ⟨M, M_le⟩ := μ_compact.exists_bound_of_continuous μ_smooth.continuous
  have M_nonneg : 0 ≤ M := (norm_nonneg _).trans (M_le 0)
  refine ⟨μ, μ_smooth, μ_compact, exists_time ?_, exists_time ?_⟩
  · suffices each : ∀ w₀ ∈ closure device.wall, ∀ᶠ z : ℝ × ℝ³ in 𝓝 (0, w₀),
        z.2 ∈ closure device.wall → 0 < z.1 → ∀ x ∈ closure device.Ω, nudge μ z.1 x ≠ z.2 by
      filter_upwards [wall_compact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t w => w ∈ closure device.wall → 0 < t → ∀ x ∈ closure device.Ω,
          nudge μ t x ≠ w) each] with t all t_pos x x_mem inside
      exact all _ inside inside t_pos x x_mem rfl
    intro w₀ w₀_mem
    -- the side from which the field comes about `w₀`
    classical
    let v : ℝ³ := WithLp.toLp 2 fun i =>
      if w₀ ∈ leads i true then -1 else if w₀ ∈ leads i false then 1 else 0
    have v_eq (i : Fin 3) :
        v i = if w₀ ∈ leads i true then -1 else if w₀ ∈ leads i false then 1 else 0 := rfl
    have keeps (i : Fin 3) : v i = 1 ∧ Keeps Ω' i true w₀ ∨ v i = -1 ∧ Keeps Ω' i false w₀ ∨
        Keeps Ω' i true w₀ ∧ Keeps Ω' i false w₀ := by
      rw [v_eq]
      by_cases one : Keeps Ω' i true w₀ <;> by_cases two : Keeps Ω' i false w₀
      · exact .inr (.inr ⟨one, two⟩)
      · simp [leads, one, two, w₀_mem]
      · simp [leads, one, two, w₀_mem]
      · exact absurd (one_way w₀ w₀_mem i) (not_or.mpr ⟨one, two⟩)
    obtain ⟨ε, ε_pos, steps⟩ := exists_mem_of_steps keeps
    have signs : ∀ᶠ y in 𝓝 w₀, ∀ i, (w₀ ∈ leads i true → g i y = 1) ∧
        (w₀ ∈ leads i false → g i y = -1) := by
      refine eventually_all.mpr fun i => Filter.Eventually.and ?_ ?_
      · by_cases mem : w₀ ∈ leads i true
        · exact (eventually_nhdsSet_iff_forall.mp (g_up i) w₀ (.inl mem)).mono fun _ eq _ => eq
        · exact .of_forall fun _ mem' => absurd mem' mem
      · by_cases mem : w₀ ∈ leads i false
        · exact (eventually_nhdsSet_iff_forall.mp (g_down i) w₀ (.inl mem)).mono fun _ eq _ => eq
        · exact .of_forall fun _ mem' => absurd mem' mem
    obtain ⟨r, r_pos, near⟩ := Metric.eventually_nhds_iff.mp signs
    let m : ℝ := min r ε / 4
    have m_pos : 0 < m := by positivity
    have m_r : 4 * m ≤ r := by simp only [m]; linarith [min_le_left r ε]
    have m_ε : 4 * m ≤ ε := by simp only [m]; linarith [min_le_right r ε]
    filter_upwards [continuous_fst.continuousAt.eventually
        (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < m / (M + 1))),
      continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds w₀ m_pos)]
        with ⟨t, w⟩ t_near w_near w_mem t_pos x x_mem same
    simp only at t_near w_near w_mem t_pos same
    have t_small : t * (M + 1) < m := by
      have : dist t 0 < m / (M + 1) := t_near
      rwa [Real.dist_eq, sub_zero, abs_of_pos t_pos, lt_div_iff₀ (by positivity)] at this
    have w_near : dist w w₀ < m := w_near
    have x_w : dist x w ≤ t * M := by
      rw [← same, nudge, dist_eq_norm, ← sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg t_pos.le]
      exact mul_le_mul_of_nonneg_left (M_le x) t_pos.le
    have x_near : dist x w₀ < 2 * m := by
      nlinarith [dist_triangle x w w₀]
    obtain ⟨z, z_mem, z_near⟩ := Metric.mem_closure_iff.mp x_mem (t / 2) (by positivity)
    have part (a b : ℝ³) (j : Fin 3) : |a j - b j| ≤ dist a b := by
      rw [dist_eq_norm, ← PiLp.sub_apply, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (a - b) j
    have t_m : t < m := by nlinarith
    refine off w w_mem (steps w z (fun j => (part w w₀ j).trans_lt (by linarith))
      (fun j => (part z w₀ j).trans_lt ?_) (fun j => ?_) (over z_mem))
    · linarith [dist_triangle_left z w₀ x]
    · have gap := abs_lt.mp ((part x z j).trans_lt z_near)
      have sign := near (x_near.trans_le (by linarith)) j
      rw [← same, moved x_mem, v_eq]
      split_ifs with one two
      · rw [sign.1 one]
        exact .inl (by linarith [gap.1, gap.2])
      · rw [sign.2 two]
        exact .inl (by linarith [gap.1, gap.2])
      · exact .inr (by norm_num)
  · have each : ∀ p ∈ flush.busy, ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ device.port p, x ∈ device.port p →
        0 < t → nudge μ t x ∉ closure device.Ω := by
      intro p p_mem
      refine (flush.closed p).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t x => x ∈ device.port p → 0 < t → nudge μ t x ∉ closure device.Ω)
          fun x₀ x₀_mem => ?_
      have moves : ContinuousAt (fun z : ℝ × ℝ³ => nudge μ z.1 z.2) (0, x₀) :=
        (continuous_snd.add (continuous_fst.smul
          (μ_smooth.continuous.comp continuous_snd))).continuousAt
      have inward := eventually_nhdsSet_iff_forall.mp (side p) x₀ x₀_mem
      have out : ∀ᶠ y in 𝓝 x₀, s p * g (axis p) y < 0 := by
        rcases (s_ne p).lt_or_gt with neg | pos
        · have up := eventually_nhdsSet_iff_forall.mp (g_up (axis p)) x₀
            (.inr (mem_biUnion p_mem ⟨x₀_mem, rfl, by simpa using neg⟩))
          filter_upwards [up] with y one
          rw [one]
          linarith
        · have down := eventually_nhdsSet_iff_forall.mp (g_down (axis p)) x₀
            (.inr (mem_biUnion p_mem ⟨x₀_mem, rfl, by simpa using pos⟩))
          filter_upwards [down] with y one
          rw [one]
          linarith
      have start : nudge μ 0 x₀ = x₀ := by simp [nudge]
      rw [← start] at inward
      filter_upwards [moves.eventually inward, continuous_snd.continuousAt.eventually out]
        with ⟨t, x⟩ within away x_mem t_pos inside
      have := (within inside).1
      rw [moved (port_mem x_mem), flush.on p x x_mem] at this
      have away : s p * g (axis p) x < 0 := away
      simp only at this
      nlinarith
    filter_upwards [(Finset.eventually_all flush.busy).mpr each] with t all t_pos p x x_mem
    refine all p ?_ x x_mem x_mem t_pos
    by_contra shut
    rw [flush.port_eq_empty shut] at x_mem
    exact x_mem

end MicroSimulator.Device
