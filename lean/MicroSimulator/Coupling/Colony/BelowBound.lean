module

public import MicroSimulator.Coupling.Colony.AboveLevels /- signalRate_le -/
public import MicroSimulator.Transport.Signals.Bounded /- IsCarried.le -/

/-!
# A signal that cells release has a greatest concentration

What a cell releases is spread over the space around it, so it raises the concentration at any one
place no faster than some rate. Diffusion and flow only even a signal out. So if a signal starts at
or below `M`, and no port stands higher, then along a course of a colony

  `c(x, t) ≤ M + G t`

at almost every place, where the cells and the feeds of the reservoirs add at most `G` anywhere.
This is `MovingColony.IsCourse.le_later`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.MovingColony

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume] {colony : MovingColony device.volume κ ι J}

/-- A multiple of weights that are at most `W` is at most that multiple of `W`, everywhere. -/
private theorem smul_field_le {weight : Weight device.volume} {a W : ℝ} (a_nonneg : 0 ≤ a)
    (le : ∀ x, weight.w x ≤ W) :
    a • weight.field (μ := device.volume) 2 ≤ (device.standing (a * W)).fst := by
  refine (Lp.coeFn_le _ _).mp ?_
  filter_upwards [Lp.coeFn_smul a (weight.field (μ := device.volume) 2),
    weight.coeFn_field (p := 2), Device.coeFn_standing (device := device) (a * W)]
    with x scaled same stands
  rw [scaled, Pi.smul_apply, same, stands, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le x) a_nonneg

/-- **Cells raise a signal nowhere faster** than their weights spread what they release. -/
theorem signalRate_le_standing {s : Senses κ ι J} (k : κ) (read_nonneg : ∀ i, 0 ≤ s.1 i k)
    {W F : ℝ} (near_le : ∀ i x, (colony.near s.2 i).w x ≤ W)
    (feed_le : ∀ x, (colony.feed k).w x ≤ F)
    {f : Lp ℝ 2 device.volume} (f_nonneg : 0 ≤ f) :
    colony.signalRate 2 s k f ≤
      (device.standing ((∑ i, colony.releases s i k) * W + F)).fst := by
  have split : (device.standing ((∑ i, colony.releases s i k) * W + F)).fst =
      ∑ i, (device.standing (colony.releases s i k * W)).fst + (device.standing F).fst := by
    have linear (a b : ℝ) : (device.standing (a + b)).fst =
        (device.standing a).fst + (device.standing b).fst :=
      congrArg WithLp.fst (map_add device.standing a b)
    rw [linear, Finset.sum_mul]
    refine congrArg (· + _) ?_
    exact map_sum (AddMonoidHom.mk' (fun a => (device.standing a).fst) linear) _ _
  rw [split]
  refine (signalRate_le k read_nonneg f_nonneg).trans (add_le_add
    (Finset.sum_le_sum fun i _ => smul_field_le (le_max_right _ _) (near_le i)) ?_)
  simpa using smul_field_le (weight := colony.feed k) zero_le_one feed_le

variable {level : κ → ℝ → σ → ℝ} {D : κ → ℝ → Lp ℝ ⊤ device.volume}
  {u : ℝ → device.Flow} {T α β a : ℝ}
  {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ} {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}

/-- **Along a course a signal stays below** a bound that its start and its ports are below, but for
what the cells and the feeds add at any one place. -/
theorem IsCourse.le_later (course : (colony.later a).IsCourse level D u T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) (bounded : Bornology.IsBounded device.Ω) {k : κ}
    (diffuses : device.Diffuses (Icc 0 T) (D k) α β)
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T))) {M G W F : ℝ} (M_nonneg : 0 ≤ M)
    (G_nonneg : 0 ≤ G) (level_le : ∀ t i, level k t i ≤ M)
    (start_le : ∀ᵐ x ∂device.volume, c₀ k x ≤ M)
    (near_le : ∀ t ∈ Icc 0 T, ∀ i x, (colony.near (z t) i).w x ≤ W)
    (feed_le : ∀ x, (colony.feed k).w x ≤ F)
    (made_le : ∀ t ∈ Icc 0 T, (∑ i, colony.releases (colony.senses
      (contents (fun k => (p t k).fst) (z t))) i k) * W + F ≤ G) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ∀ᵐ x ∂device.volume, (p t k).fst x ≤ M + G * t := by
  have square := course.memLp_made T_nonneg le_rfl k
  have rate : made (colony.later a) 0 p z k = fun t =>
      colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst :=
    funext fun t => by rw [made, zero_smul, zero_add]; rfl
  rw [rate] at square
  have law : Integrates T (fun t => M + G * t) fun _ => G := by
    refine ⟨intervalIntegrable_const, fun t _ => ?_⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  refine (course.signals k).le bounded diffuses le_rfl u_square square law (memLp_const G)
    (fun t t_mem => add_nonneg M_nonneg (mul_nonneg G_nonneg t_mem.1))
    (.of_forall fun t t_mem i => (level_le t i).trans
      (le_add_of_nonneg_right (mul_nonneg G_nonneg t_mem.1))) ?_
    (.of_forall fun t t_mem => ?_) t_mem
  · rw [course.c_start k, mul_zero, add_zero]
    exact start_le
  · have le := signalRate_le_standing (colony := colony)
      (s := colony.senses (contents (fun k => (p t k).fst) (z t))) k (fun i => norm_nonneg _)
        (near_le t t_mem) feed_le (course.c_nonneg t t_mem k)
    filter_upwards [(Lp.coeFn_le _ _).mpr le, Device.coeFn_standing (device := device) _]
      with x x_le stands
    exact (x_le.trans_eq stands).trans (made_le t t_mem)

end MicroSimulator.MovingColony
