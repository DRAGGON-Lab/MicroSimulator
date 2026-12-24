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

The weights follow the radius and the place of the tent, at all points of the device alike, and
change by at most a multiple of what these change by, `Kernel.exists_tent_sub_le`. So a cell that
moves a little reads almost the same.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- A tent is at most one. -/
theorem tent_le_one {R : ℝ} (R_pos : 0 < R) (y x : ℝ³) : tent R y x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => le_max_left _ _) fun _ _ =>
    max_le zero_le_one (sub_le_self _ (by positivity))

/-- One factor of a tent follows its radius and its place, for radii that are at least `r`. -/
private theorem abs_factor_sub_le {r R R' a b D : ℝ} (r_pos : 0 < r) (le : r ≤ R) (le' : r ≤ R')
    (b_nonneg : 0 ≤ b) (b_le : b ≤ D) :
    |max 0 (1 - a / R) - max 0 (1 - b / R')| ≤ |a - b| / r + D / r ^ 2 * |R - R'| := by
  have R_pos := r_pos.trans_le le
  have R'_pos := r_pos.trans_le le'
  have D_nonneg := b_nonneg.trans b_le
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left]
  have split : b / R' - a / R = -((a - b) / R) + b * (R - R') / (R * R') := by
    field_simp
    ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_div, abs_of_pos R_pos]
    gcongr
  · rw [abs_div, abs_mul, abs_of_nonneg b_nonneg, abs_of_pos (mul_pos R_pos R'_pos),
      div_mul_eq_mul_div, sq]
    gcongr

/-- **A tent follows its radius and its place**, at points no farther than `D` from it and for radii
that are at least `r`. -/
theorem abs_tent_sub_le {r R R' D : ℝ} (r_pos : 0 < r) (le : r ≤ R) (le' : r ≤ R') {y y' x : ℝ³}
    (near : ‖x - y'‖ ≤ D) :
    |tent R y x - tent R' y' x| ≤ 3 * (dist y y' / r + D / r ^ 2 * |R - R'|) := by
  let a (i : Fin 3) := max 0 (1 - |x i - y i| / R)
  let b (i : Fin 3) := max 0 (1 - |x i - y' i| / R')
  have R_pos := r_pos.trans_le le
  have R'_pos := r_pos.trans_le le'
  have a_nonneg i : 0 ≤ a i := le_max_left _ _
  have b_nonneg i : 0 ≤ b i := le_max_left _ _
  have a_le i : a i ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have b_le i : b i ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have part i : |a i - b i| ≤ dist y y' / r + D / r ^ 2 * |R - R'| := by
    refine (abs_factor_sub_le r_pos le le' (abs_nonneg _)
      ((PiLp.norm_apply_le (x - y') i).trans near)).trans ?_
    gcongr
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm, dist_eq_norm]
    change |x i - y' i - (x i - y i)| ≤ _
    rw [sub_sub_sub_cancel_left]
    exact PiLp.norm_apply_le (y - y') i
  have split : tent R y x - tent R' y' x =
      (a 0 - b 0) * (a 1 * a 2) + (a 1 - b 1) * (b 0 * a 2) + (a 2 - b 2) * (b 0 * b 1) := by
    unfold tent
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    ring
  have small {s u v : ℝ} (u_nonneg : 0 ≤ u) (u_le : u ≤ 1) (v_nonneg : 0 ≤ v) (v_le : v ≤ 1) :
      |s * (u * v)| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg u_nonneg v_nonneg)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_left v_nonneg u_le).trans v_le)
  rw [split]
  refine (abs_add_three _ _ _).trans ?_
  linarith [part 0, part 1, part 2,
    small (s := a 0 - b 0) (a_nonneg 1) (a_le 1) (a_nonneg 2) (a_le 2),
    small (s := a 1 - b 1) (b_nonneg 0) (b_le 0) (a_nonneg 2) (a_le 2),
    small (s := a 2 - b 2) (b_nonneg 0) (b_le 0) (b_nonneg 1) (b_le 1)]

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

/-- **One number is above the inverse of the mass** of all tents in a bounded device whose radii lie
between two positive numbers. -/
theorem exists_inv_tentMass_le (bounded : Bornology.IsBounded device.Ω) {least greatest : ℝ}
    (least_pos : 0 < least) : ∃ W : ℝ, 0 ≤ W ∧ ∀ R y, least ≤ R → R ≤ greatest →
      y ∈ closure device.Ω → (tentMass device R y)⁻¹ ≤ W := by
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  let places := Icc least greatest ×ˢ closure device.Ω
  have compact : IsCompact places := isCompact_Icc.prod bounded.isCompact_closure
  have inside : places ⊆ Ioi 0 ×ˢ univ := fun p p_mem => ⟨least_pos.trans_le p_mem.1.1, trivial⟩
  rcases places.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨0, le_rfl, fun R y low high y_mem =>
      absurd (show (R, y) ∈ places from ⟨⟨low, high⟩, y_mem⟩) (empty ▸ notMem_empty _)⟩
  · obtain ⟨p, p_mem, smallest⟩ :=
      compact.exists_isMinOn nonempty ((continuousOn_tentMass device finite).mono inside)
    have pos := tentMass_pos device (inside p_mem).1 p_mem.2
    refine ⟨(tentMass device p.1 p.2)⁻¹, (inv_pos.mpr pos).le, fun R y low high y_mem => ?_⟩
    have le := isMinOn_iff.mp smallest (R, y) ⟨⟨low, high⟩, y_mem⟩
    exact inv_anti₀ pos le

/-- **One number is above the weights** of all tents in a bounded device whose radii lie between two
positive numbers. -/
theorem Kernel.exists_tent_le (bounded : Bornology.IsBounded device.Ω) (nearest : ℝ³ → ℝ³)
    (nearest_mem : ∀ x, nearest x ∈ closure device.Ω) (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ rod, least ≤ R rod → R rod ≤ greatest →
      ∀ x, (Kernel.tent device nearest nearest_mem R R_pos).w rod x ≤ W := by
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  refine ⟨W, W_nonneg, fun rod low high x => ?_⟩
  simp only [Kernel.tent]
  by_cases inside : x ∈ device.Ω
  · rw [indicator_of_mem inside, div_eq_mul_inv]
    have mass_pos := tentMass_pos device (R_pos rod) (nearest_mem rod.x)
    exact (mul_le_of_le_one_left (inv_pos.mpr mass_pos).le (tent_le_one (R_pos rod) _ _)).trans
      (W_le _ _ low high (nearest_mem _))
  · rw [indicator_of_notMem inside]
    exact W_nonneg

/-- **The weights of a tent follow its radius and its place**, at all points of a bounded device
alike, for radii that are at least `least`. -/
theorem Kernel.exists_tent_sub_le (bounded : Bornology.IsBounded device.Ω) (nearest : ℝ³ → ℝ³)
    (nearest_mem : ∀ x, nearest x ∈ closure device.Ω) (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ rod rod' : Rod, least ≤ R rod → R rod ≤ greatest → least ≤ R rod' →
      R rod' ≤ greatest → ∀ x, |(Kernel.tent device nearest nearest_mem R R_pos).w rod x -
        (Kernel.tent device nearest nearest_mem R R_pos).w rod' x| ≤
          K * (dist (nearest rod.x) (nearest rod'.x) + |R rod - R rod'|) := by
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict device.Ω) := ⟨by simpa using finite.lt_top⟩
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  obtain ⟨D, D_le⟩ := Metric.isBounded_iff.mp bounded.closure
  set V := (volume.restrict device.Ω).real univ
  let K := 3 * (1 / least + |D| / least ^ 2)
  have K_nonneg : 0 ≤ K := by positivity
  refine ⟨W * V * K * W + W * K, by positivity, fun rod rod' low high low' high' x => ?_⟩
  set d := dist (nearest rod.x) (nearest rod'.x) + |R rod - R rod'| with d_eq
  have d_nonneg : 0 ≤ d := by positivity
  have tents : ∀ x ∈ device.Ω, |MicroSimulator.tent (R rod) (nearest rod.x) x -
      MicroSimulator.tent (R rod') (nearest rod'.x) x| ≤ K * d := by
    intro x x_mem
    refine (abs_tent_sub_le (D := |D|) least_pos low low' ?_).trans ?_
    · rw [← dist_eq_norm]
      exact (D_le (subset_closure x_mem) (nearest_mem _)).trans (le_abs_self D)
    · simp only [K, d_eq]
      have a : 0 ≤ 1 / least * |R rod - R rod'| := by positivity
      have b : 0 ≤ |D| / least ^ 2 * dist (nearest rod.x) (nearest rod'.x) := by positivity
      rw [div_eq_mul_one_div (dist _ _)]
      linarith
  set m := tentMass device (R rod) (nearest rod.x) with m_eq
  set m' := tentMass device (R rod') (nearest rod'.x) with m'_eq
  have m_pos : 0 < m := tentMass_pos device (R_pos rod) (nearest_mem _)
  have m'_pos : 0 < m' := tentMass_pos device (R_pos rod') (nearest_mem _)
  have integrable (rod : Rod) : Integrable (MicroSimulator.tent (R rod) (nearest rod.x))
      (volume.restrict device.Ω) := (integrable_tent (R_pos rod) _).integrableOn
  have masses : |m' - m| ≤ K * d * V := by
    rw [abs_sub_comm, m_eq, m'_eq]
    unfold tentMass
    rw [← integral_sub (integrable rod) (integrable rod')]
    refine (norm_setIntegral_le_of_norm_le_const (C := K * d) finite.lt_top
      fun x x_mem => (Real.norm_eq_abs _).trans_le (tents x x_mem)).trans_eq ?_
    simp [V, measureReal_def]
  simp only [Kernel.tent]
  by_cases inside : x ∈ device.Ω
  · rw [indicator_of_mem inside, indicator_of_mem inside]
    set t := MicroSimulator.tent (R rod) (nearest rod.x) x
    set t' := MicroSimulator.tent (R rod') (nearest rod'.x) x
    have split : t / m - t' / m' = m⁻¹ * (t * (m' - m)) * m'⁻¹ + m'⁻¹ * (t - t') := by
      field_simp
      ring
    have low_m : m⁻¹ ≤ W := W_le _ _ low high (nearest_mem _)
    have low_m' : m'⁻¹ ≤ W := W_le _ _ low' high' (nearest_mem _)
    have first : |t * (m' - m)| ≤ V * K * d := by
      rw [abs_mul, abs_of_nonneg (tent_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (tent_le_one (R_pos rod) _ _)).trans
        (masses.trans_eq (by ring))
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul (m'⁻¹), abs_of_pos (inv_pos.mpr m_pos),
      abs_of_pos (inv_pos.mpr m'_pos), add_mul]
    refine add_le_add ?_ ?_
    · calc m⁻¹ * |t * (m' - m)| * m'⁻¹ ≤ W * (V * K * d) * W := by gcongr
        _ = _ := by ring
    · calc m'⁻¹ * |t - t'| ≤ W * (K * d) := by
            gcongr
            exact tents x inside
        _ = _ := by ring
  · rw [indicator_of_notMem inside, indicator_of_notMem inside, sub_self, abs_zero]
    positivity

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
