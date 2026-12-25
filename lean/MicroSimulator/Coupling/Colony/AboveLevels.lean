module

public import MicroSimulator.Coupling.Colony.MovingCourse /- IsCourse -/
public import MicroSimulator.Transport.Signals.Level /- above, IsCarried.above_le -/

/-!
# A colony among ports

Signals enter a device through its ports, and the cells of a colony release more. For a level `M`
that no port exceeds, `Device.above` measures a signal by `∫ max(c, M)`, which what enters does not
raise. Along a course of a colony it therefore grows by at most what the cells release,

  `∫ max(c(t), M) ≤ ∫ max(c(0), M) + ∫₀ᵗ Σᵢ releaseᵢ`,

which is `MovingColony.IsCourse.above_le`. What they take up and break down only lowers it.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator

section Excess

variable {μ : Measure ℝ³} {f g : Lp ℝ 2 μ}

variable [IsFiniteMeasure μ]

/-- A larger field has a larger excess. -/
theorem excess_mono (le : f ≤ g) : excess f ≤ excess g := by
  refine integral_mono_ae (integrable_field f).pos_part (integrable_field g).pos_part ?_
  filter_upwards [(Lp.coeFn_le f g).mpr le] with x le
  exact max_le_max_right 0 le

/-- The excess of a sum is at most the sum of the excesses. -/
theorem excess_add_le (f g : Lp ℝ 2 μ) : excess (f + g) ≤ excess f + excess g := by
  unfold excess
  rw [← integral_add (integrable_field f).pos_part (integrable_field g).pos_part]
  refine integral_mono_ae (integrable_field _).pos_part
    ((integrable_field f).pos_part.add (integrable_field g).pos_part) ?_
  filter_upwards [Lp.coeFn_add f g] with x same
  simp only [same, Pi.add_apply]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

omit [IsFiniteMeasure μ] in
/-- Nothing has no excess. -/
theorem excess_zero : excess (0 : Lp ℝ 2 μ) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x zero
  rw [zero, Pi.zero_apply, max_self]

/-- The excess of several fields together. -/
theorem excess_sum_le {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    excess (∑ i ∈ s, f i) ≤ ∑ i ∈ s, excess (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [excess_zero]
  | insert i s out known =>
    rw [Finset.sum_insert out, Finset.sum_insert out]
    exact (excess_add_le _ _).trans (add_le_add le_rfl known)

/-- The excess of a multiple of the weights of a cell. -/
theorem excess_smul_field (weight : Weight μ) {a : ℝ} (a_nonneg : 0 ≤ a) :
    excess (a • weight.field (μ := μ) 2) = a * ∫ x, weight.w x ∂μ := by
  unfold excess
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a (weight.field (μ := μ) 2), weight.coeFn_field (p := 2)]
    with x scaled same
  rw [scaled, Pi.smul_apply, same, smul_eq_mul,
    max_eq_left (mul_nonneg a_nonneg (weight.nonneg x))]

end Excess

namespace MovingColony

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume] {colony : MovingColony device.volume κ ι J}

/-- **Cells add no more to a signal than they release**, at each place, where it is not negative.
The rest is made without them. -/
theorem signalRate_le {s : Senses κ ι J} (k : κ) (read_nonneg : ∀ i, 0 ≤ s.1 i k)
    {f : Lp ℝ 2 device.volume} (f_nonneg : 0 ≤ f) :
    colony.signalRate 2 s k f ≤
      ∑ i, colony.releases s i k • (colony.near s.2 i).field 2 + (colony.feed k).field 2 := by
  refine add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
  have taken := smul_field_nonneg (div_nonneg (le_max_right (-colony.gives s i k) 0)
    (read_nonneg i)) ((colony.near s.2 i).weigh_nonneg 2 f_nonneg)
  have broken := smul_field_nonneg (colony.breaks_nonneg s i k)
    ((colony.around s.2 i).weigh_nonneg 2 f_nonneg)
  exact (sub_le_self _ broken).trans (sub_le_self _ taken)

variable (colony) in
/-- **What is made of a signal without the cells** beyond the concentration `M` in what runs into
the reservoirs. -/
noncomputable def surplus (k : κ) (M : ℝ) : ℝ :=
  excess ((colony.feed k).field 2 - M • device.renewal)

/-- It is not negative. -/
theorem surplus_nonneg (k : κ) (M : ℝ) : 0 ≤ colony.surplus k M := excess_nonneg _

/-- **It is nothing** where no more is made than such liquid brings. -/
theorem surplus_eq_zero {k : κ} {M : ℝ} (le : (colony.feed k).field 2 ≤ M • device.renewal) :
    colony.surplus k M = 0 :=
  le_antisymm ((excess_mono (sub_nonpos.mpr le)).trans_eq excess_zero) (surplus_nonneg k M)

/-- **The cells make no more of a signal than they release.** -/
theorem excess_signalRate_le {s : Senses κ ι J} (k : κ) (read_nonneg : ∀ i, 0 ≤ s.1 i k)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) {f : Lp ℝ 2 device.volume}
    (f_nonneg : 0 ≤ f) (M : ℝ) :
    excess (colony.signalRate 2 s k f - M • device.renewal) ≤
      ∑ i, colony.releases s i k + colony.surplus k M := by
  refine (excess_mono (sub_le_sub_right (signalRate_le k read_nonneg f_nonneg) _)).trans ?_
  rw [add_sub_assoc]
  refine (excess_add_le _ _).trans (add_le_add_left ((excess_sum_le _ _).trans ?_) _)
  refine Finset.sum_le_sum fun i _ => ?_
  have released : 0 ≤ colony.releases s i k := le_max_right _ _
  rw [excess_smul_field _ released]
  exact mul_le_of_le_one_right released (whole _ i)

variable {level : κ → ℝ → σ → ℝ} {D : κ → ℝ} {u : ℝ → device.Flow} {T : ℝ}
  {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ} {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}

/-- What the cells sense along a course varies continuously. -/
theorem IsCourse.continuousOn_senses (course : colony.IsCourse level D u T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) :
    ContinuousOn (fun t => colony.senses (contents (fun k => (p t k).fst) (z t))) (Icc 0 T) :=
  colony.continuous_senses.comp_continuousOn (course.continuousOn_contents T_nonneg)

/-- What the cells release along a course varies continuously. -/
theorem IsCourse.continuousOn_releases (course : colony.IsCourse level D u T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) (k : κ) : ContinuousOn (fun s => ∑ i,
      colony.releases (colony.senses (contents (fun k => (p s k).fst) (z s))) i k) (Icc 0 T) := by
  refine continuousOn_finsetSum _ fun i _ => ContinuousOn.sup ?_ continuousOn_const
  exact ((continuous_apply k).comp ((continuous_apply i).comp
    colony.gives_lipschitz.continuous)).comp_continuousOn (course.continuousOn_senses T_nonneg)

/-- **Along a course a signal above the ports grows by at most what the cells release**, and what is
made without them beyond the level of the ports. -/
theorem IsCourse.above_le (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T)
    (bounded : Bornology.IsBounded device.Ω) {k : κ} (D_nonneg : 0 ≤ D k)
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T))) {M : ℝ} (level_le : ∀ t i, level k t i ≤ M)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    device.above M (p t k).fst ≤ device.above M (c₀ k) + ((∫ s in 0..t,
      ∑ i, colony.releases (colony.senses (contents (fun k => (p s k).fst) (z s))) i k) +
        t * colony.surplus k M) := by
  have square := course.memLp_made T_nonneg le_rfl k
  have rate : made colony 0 p z k = fun t =>
      colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst :=
    funext fun t => by rw [made, zero_smul, zero_add]
  rw [rate] at square
  have grows := (course.signals k).above_le D_nonneg bounded u_square level_le square t_mem
  rw [course.c_start k] at grows
  refine grows.trans (add_le_add le_rfl ?_)
  have part : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le t_mem.1]
    exact Icc_subset_Icc_right t_mem.2
  have made : IntervalIntegrable (fun s => excess (colony.signalRate 2
      (colony.senses (contents (fun k => (p s k).fst) (z s))) k (p s k).fst -
        M • device.renewal)) volume 0 t := by
    have whole : IntegrableOn (fun s => excess (colony.signalRate 2
        (colony.senses (contents (fun k => (p s k).fst) (z s))) k (p s k).fst -
          M • device.renewal)) (Icc 0 T) := by
      replace square := square.sub (memLp_const (M • device.renewal))
      refine Integrable.mono' ((toAmount device.volume).comp_memLp' square |>.integrable
        one_le_two).norm (continuous_excess.comp_aestronglyMeasurable square.aestronglyMeasurable)
          (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (excess_nonneg _)]
      exact excess_le_norm _
    exact (whole.mono_set part).intervalIntegrable
  have released :=
    ((course.continuousOn_releases T_nonneg k).mono part).intervalIntegrable (μ := volume)
  have fed : IntervalIntegrable (fun _ => colony.surplus k M) volume 0 t := intervalIntegrable_const
  have total : t * colony.surplus k M = ∫ _ in 0..t, colony.surplus k M := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [total, ← intervalIntegral.integral_add released fed]
  exact intervalIntegral.integral_mono_on t_mem.1 made (released.add fed)
    fun s s_mem => excess_signalRate_le k (fun i => norm_nonneg _) whole
      (course.c_nonneg s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩ k) M

/-- **The same along a course of the colony from the time `a` on**, whose cells release what those
of the colony itself do. What they release varies continuously. -/
theorem IsCourse.above_le_later {a : ℝ} (course : (colony.later a).IsCourse level D u T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) (bounded : Bornology.IsBounded device.Ω) {k : κ} (D_nonneg : 0 ≤ D k)
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T))) {M : ℝ} (level_le : ∀ t i, level k t i ≤ M)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) :
    ContinuousOn (fun s => ∑ i,
      colony.releases (colony.senses (contents (fun k => (p s k).fst) (z s))) i k) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, device.above M (p t k).fst ≤ device.above M (c₀ k) + ((∫ s in 0..t,
      ∑ i, colony.releases (colony.senses (contents (fun k => (p s k).fst) (z s))) i k) +
        t * colony.surplus k M) :=
  ⟨course.continuousOn_releases T_nonneg k,
    fun _ t_mem => course.above_le T_nonneg bounded D_nonneg u_square level_le whole t_mem⟩

end MovingColony

end MicroSimulator
