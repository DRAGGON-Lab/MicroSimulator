module

public import MicroSimulator.Flow.Stokes.Sides /- LeadsOut, isCompact_closure_wall -/

/-!
# Drawing the fluid off its walls

`DrawsOff` moves the walls of a device out of the fluid. The field of this module does the reverse:
moved along it, however little, no place of the fluid lies on a wall, and every place of a port
lies outside of the device, `DrawsIn`. A field that is zero behind the ports, read a little farther
along, is then read off the walls, and is zero near the ports.

Such a field exists for the same walls that can be drawn off, `exists_drawsIn`. At a wall it goes
against a direction that leads out of the fluid, and at a port it goes out of the device.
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

/-- **The fluid can be drawn off its walls** if at each of their places some direction leads out of
it, and beside a port one that runs along the port. The set `Ω'` holds the fluid, and goes on behind
the ports. -/
theorem exists_drawsIn (bounded : Bornology.IsBounded device.Ω) (flush : device.Flush axis c)
    {Ω' : Set ℝ³} (over : device.Ω ⊆ Ω') (off : ∀ x ∈ closure device.wall, x ∉ Ω')
    (out : ∀ x ∈ closure device.wall, ∃ v, LeadsOut Ω' x v)
    (beside : ∀ p, ∀ x ∈ device.port p, x ∈ closure device.wall →
      ∃ v, v (axis p) = 0 ∧ LeadsOut Ω' x v) :
    ∃ μ, device.DrawsIn μ := by
  have port_mem {p : σ} {x : ℝ³} (x_mem : x ∈ device.port p) : x ∈ closure device.Ω :=
    frontier_subset_closure (device.port_subset p x_mem)
  choose s s_ne side using flush.inward
  -- out of a port goes what goes against the side of the fluid
  obtain ⟨g, g_smooth, leads, δ, δ_pos, inward⟩ := exists_leadsOut (Ω := Ω') isClosed_closure
    flush.busy flush.closed flush.apart (D := fun p => {v | 0 < s p * v (axis p)})
    (fun p v v_mem w w_mem a b a_nonneg b_nonneg sum => by
      simp only [mem_ofPred_eq] at v_mem w_mem ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases a_nonneg.eq_or_lt with rfl | a_pos
      · simp_all
      · nlinarith [mul_pos a_pos v_mem, mul_nonneg b_nonneg w_mem.le])
    (fun p => ⟨s p • EuclideanSpace.single (axis p) 1, by simp [← sq, sq_pos_of_ne_zero (s_ne p)]⟩)
    out fun p _ x x_mem x_wall => by
      -- a little to the side of the fluid leads out as well
      obtain ⟨v, v_eq, leads⟩ := beside p x x_mem x_wall
      let turned (η : ℝ) : ℝ³ := v + η • s p • EuclideanSpace.single (axis p) 1
      have goes : Tendsto turned (𝓝[>] 0) (𝓝 v) := by
        have : Continuous turned := by fun_prop
        simpa [turned] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨η, leads, η_pos⟩ := ((goes.eventually leads.eventually_nhds').and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      refine ⟨turned η, ?_, leads⟩
      have : turned η (axis p) = η * s p := by simp [turned, v_eq]
      have square := sq_pos_of_ne_zero (s_ne p)
      have η_pos : 0 < η := η_pos
      change 0 < s p * turned η (axis p)
      rw [this]
      nlinarith [mul_pos η_pos square]
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded.closure
  let μ (x : ℝ³) : ℝ³ := χ x • -g x
  have μ_smooth : ContDiff ℝ ∞ μ := χ_smooth.smul g_smooth.neg
  have μ_compact : HasCompactSupport μ := χ_compact.smul_right
  have μ_eq {x : ℝ³} (x_mem : x ∈ closure device.Ω) : μ x = -g x := by
    have one : χ x = 1 := (χ_one x x_mem).self_of_nhds
    simp [μ, one]
  obtain ⟨M, M_le⟩ := μ_compact.exists_bound_of_continuous μ_smooth.continuous
  have M_nonneg : 0 ≤ M := (norm_nonneg _).trans (M_le 0)
  refine ⟨μ, μ_smooth, μ_compact, ?_, exists_time ?_⟩
  · obtain ⟨T, T_pos, steps⟩ := exists_steps_leadOut (isCompact_closure_wall bounded) off
      g_smooth.continuous leads
    refine ⟨T / (M + 1), by positivity, fun t t_mem x x_mem inside => ?_⟩
    have short : t * (M + 1) ≤ T := (le_div_iff₀ (by positivity)).mp t_mem.2
    have t_le : t ≤ T := by nlinarith [t_mem.1]
    obtain ⟨z, z_mem, z_near⟩ := Metric.mem_closure_iff.mp x_mem (T * t) (mul_pos T_pos t_mem.1)
    refine steps t ⟨t_mem.1, t_le⟩ _ inside x ?_ z ?_ (over z_mem)
    · rw [nudge, dist_eq_norm, ← sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg t_mem.1.le]
      nlinarith [mul_le_mul_of_nonneg_left (M_le x) t_mem.1.le, t_mem.1]
    · have back : nudge μ t x + t • g x = x := by
        rw [nudge, μ_eq x_mem, smul_neg, neg_add_cancel_right]
      rw [back, dist_comm]
      exact z_near.le
  · have each : ∀ p ∈ flush.busy, ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ device.port p, x ∈ device.port p →
        0 < t → nudge μ t x ∉ closure device.Ω := by
      intro p p_mem
      refine (flush.closed p).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t x => x ∈ device.port p → 0 < t → nudge μ t x ∉ closure device.Ω)
          fun x₀ x₀_mem => ?_
      have moves : ContinuousAt (fun z : ℝ × ℝ³ => nudge μ z.1 z.2) (0, x₀) :=
        (continuous_snd.add (continuous_fst.smul
          (μ_smooth.continuous.comp continuous_snd))).continuousAt
      have before := eventually_nhdsSet_iff_forall.mp (side p) x₀ x₀_mem
      have start : nudge μ 0 x₀ = x₀ := by simp [nudge]
      rw [← start] at before
      filter_upwards [moves.eventually before] with ⟨t, x⟩ within x_mem t_pos inside
      have := (within inside).1
      have away : 0 < s p * g x (axis p) :=
        inward p p_mem x (Metric.self_subset_cthickening _ x_mem)
      have moved : nudge μ t x (axis p) = c p - t * g x (axis p) := by
        rw [nudge, μ_eq (port_mem x_mem)]
        simp [flush.on p x x_mem, sub_eq_add_neg]
      simp only at this t_pos
      rw [moved] at this
      nlinarith [mul_pos t_pos away]
    filter_upwards [(Finset.eventually_all flush.busy).mpr each] with t all t_pos p x x_mem
    refine all p ?_ x x_mem x_mem t_pos
    by_contra shut
    rw [flush.port_eq_empty shut] at x_mem
    exact x_mem

end MicroSimulator.Device
