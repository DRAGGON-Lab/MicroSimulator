module

public import MicroSimulator.Cells.Tent /- tent, tentMass, Kernel.tent -/
public import MicroSimulator.Device.Fields /- Device.volume -/

/-!
# Tents are bounded

What a cell reads of a signal is at most a multiple of the amount of the signal in the device. The
multiple is the greatest weight of its kernel, and in a bounded device one number is above the
weights of all cells whose tents have radii between two positive numbers. The tent itself is at most
one, so the question is how small its mass can be. The mass varies continuously with the radius and
the place of the tent, and it is positive for all places of the closed device, which is compact.

The weights themselves vary continuously with the radius and the place, and at all points of the
device alike, by `Kernel.exists_tent_near`. A cell that moves a little reads almost the same.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- A tent is at most one. -/
theorem tent_le_one {R : ℝ} (R_pos : 0 < R) (y x : ℝ³) : tent R y x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => le_max_left _ _) fun _ _ =>
    max_le zero_le_one (sub_le_self _ (by positivity))

variable {σ : Type*} (device : Device σ)

/-- The mass of a tent varies continuously with its radius and place. -/
theorem continuousOn_tentMass (finite : volume device.Ω ≠ ⊤) :
    ContinuousOn (fun p : ℝ × ℝ³ => tentMass device p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have : IsFiniteMeasure (volume.restrict device.Ω) := ⟨by simpa using finite.lt_top⟩
  unfold tentMass
  refine continuousOn_of_dominated (bound := fun _ => 1)
    (fun p _ => (continuous_tent _ _).aestronglyMeasurable) (fun p p_mem => .of_forall fun x => ?_)
    (integrable_const _) (.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (tent_nonneg _ _ _)]
    exact tent_le_one p_mem.1 _ _
  · unfold tent
    refine continuousOn_finsetProd _ fun i _ => ?_
    refine continuousOn_const.sup (continuousOn_const.sub (ContinuousOn.div ?_ ?_ ?_))
    · fun_prop
    · fun_prop
    · exact fun p p_mem => (ne_of_gt p_mem.1)

/-- **One number is above the weights** of all tents in a bounded device whose radii lie between two
positive numbers. -/
theorem Kernel.exists_tent_le (bounded : Bornology.IsBounded device.Ω) (nearest : ℝ³ → ℝ³)
    (nearest_mem : ∀ x, nearest x ∈ closure device.Ω) (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ rod, least ≤ R rod → R rod ≤ greatest →
      ∀ x, (Kernel.tent device nearest nearest_mem R R_pos).w rod x ≤ W := by
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  let places := Icc least greatest ×ˢ closure device.Ω
  have compact : IsCompact places := isCompact_Icc.prod bounded.isCompact_closure
  have inside : places ⊆ Ioi 0 ×ˢ univ := fun p p_mem => ⟨least_pos.trans_le p_mem.1.1, trivial⟩
  have positive : ∀ p ∈ places, 0 < tentMass device p.1 p.2 := fun p p_mem =>
    tentMass_pos device (inside p_mem).1 p_mem.2
  obtain ⟨m, m_pos, m_le⟩ : ∃ m > 0, ∀ p ∈ places, m ≤ tentMass device p.1 p.2 := by
    rcases places.eq_empty_or_nonempty with empty | nonempty
    · exact ⟨1, one_pos, by simp [empty]⟩
    · obtain ⟨p, p_mem, least⟩ :=
        compact.exists_isMinOn nonempty ((continuousOn_tentMass device finite).mono inside)
      exact ⟨_, positive p p_mem, fun q q_mem => least q_mem⟩
  refine ⟨m⁻¹, by positivity, fun rod low high x => ?_⟩
  simp only [Kernel.tent]
  by_cases inside : x ∈ device.Ω
  · rw [indicator_of_mem inside, ← one_div]
    exact div_le_div₀ zero_le_one (tent_le_one (R_pos rod) _ _) m_pos
      (m_le (R rod, nearest rod.x) ⟨⟨low, high⟩, nearest_mem _⟩)
  · rw [indicator_of_notMem inside]
    exact (inv_pos.mpr m_pos).le

/-- **The weights of near tents are near**, at all points of a bounded device at once. -/
theorem Kernel.exists_tent_near (bounded : Bornology.IsBounded device.Ω) (nearest : ℝ³ → ℝ³)
    (nearest_mem : ∀ x, nearest x ∈ closure device.Ω) (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    (rod : Rod) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ rod' : Rod, |R rod' - R rod| < δ → dist (nearest rod'.x) (nearest rod.x) < δ →
      ∀ x, |(Kernel.tent device nearest nearest_mem R R_pos).w rod' x -
        (Kernel.tent device nearest nearest_mem R R_pos).w rod x| ≤ ε := by
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  let places : Set (ℝ × ℝ³) := Ioi 0 ×ˢ closure device.Ω
  let weight (p : ℝ × ℝ³) (x : ℝ³) : ℝ := MicroSimulator.tent p.1 p.2 x / tentMass device p.1 p.2
  have continuous : ContinuousOn (Function.uncurry weight) (places ×ˢ closure device.Ω) := by
    refine ContinuousOn.div ?_ (((continuousOn_tentMass device finite).mono fun p p_mem =>
      ⟨p_mem.1, trivial⟩).comp continuousOn_fst fun p p_mem => p_mem.1) fun p p_mem =>
        (tentMass_pos device p_mem.1.1 p_mem.1.2).ne'
    unfold MicroSimulator.tent
    refine continuousOn_finsetProd _ fun i _ => ?_
    refine continuousOn_const.sup (continuousOn_const.sub (ContinuousOn.div ?_ ?_ ?_))
    · fun_prop
    · fun_prop
    · exact fun p p_mem => (ne_of_gt p_mem.1.1)
  obtain ⟨v, v_mem, near⟩ := bounded.isCompact_closure.mem_uniformity_of_prod continuous
    (⟨R_pos rod, nearest_mem _⟩ : (R rod, nearest rod.x) ∈ places)
    (Metric.dist_mem_uniformity ε_pos)
  obtain ⟨δ, δ_pos, inside⟩ := Metric.mem_nhdsWithin_iff.mp v_mem
  refine ⟨δ, δ_pos, fun rod' R_near place_near x => ?_⟩
  simp only [Kernel.tent]
  by_cases x_mem : x ∈ device.Ω
  · rw [indicator_of_mem x_mem, indicator_of_mem x_mem]
    have close := near (R rod', nearest rod'.x)
      (inside ⟨max_lt R_near place_near, R_pos rod', nearest_mem _⟩) x (subset_closure x_mem)
    exact (Real.dist_eq _ _ ▸ close : |_| < ε).le
  · rw [indicator_of_notMem x_mem, indicator_of_notMem x_mem, sub_self, abs_zero]
    exact ε_pos.le

/-- The weights of a tent in the device sum to one, wherever its cell is. -/
theorem Kernel.setIntegral_tent (nearest : ℝ³ → ℝ³)
    (nearest_mem : ∀ x, nearest x ∈ closure device.Ω) (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    (rod : Rod) :
    ∫ x in device.Ω, (Kernel.tent device nearest nearest_mem R R_pos).w rod x = 1 := by
  have same : ∀ x ∈ device.Ω, (Kernel.tent device nearest nearest_mem R R_pos).w rod x =
      MicroSimulator.tent (R rod) (nearest rod.x) x / tentMass device (R rod) (nearest rod.x) :=
    fun x x_mem => by
      simp only [Kernel.tent, indicator_of_mem x_mem]
  rw [setIntegral_congr_fun device.open_Ω.measurableSet same, integral_div]
  exact div_self (tentMass_pos device (R_pos rod) (nearest_mem _)).ne'

/-- **What a cell reads of a field that is not negative** is at most a multiple of its amount. -/
theorem Kernel.read_le {device : Device σ} (kernel : Kernel device) {rod : Rod} {W : ℝ}
    (weight_le : ∀ x, kernel.w rod x ≤ W) {f : ℝ³ → ℝ}
    (f_nonneg : 0 ≤ᵐ[device.volume] f) (integrable : Integrable f device.volume) :
    kernel.read rod f ≤ W * ∫ x in device.Ω, f x := by
  unfold Kernel.read
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (integrable.const_mul W) ?_
  · filter_upwards [f_nonneg] with x x_nonneg
    exact mul_nonneg (kernel.nonneg rod x) x_nonneg
  · filter_upwards [f_nonneg] with x x_nonneg
    exact mul_le_mul_of_nonneg_right (weight_le x) x_nonneg

end MicroSimulator
