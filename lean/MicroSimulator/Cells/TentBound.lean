module

public import MicroSimulator.Cells.Reading /- Kernel.read_eq -/
public import MicroSimulator.Cells.Tent /- tent, tentMass, Kernel.tent -/

/-!
# Tents are bounded

What a cell reads of a signal is at most a multiple of the amount of the signal in the device. The
multiple is the greatest weight of its kernel, and in a bounded device one number is above the
weights of all cells whose tents have radii between two positive numbers. The tent itself is at most
one, so the question is how small its mass can be. The mass varies continuously with the radius and
the place of the tent, and it is positive for all places that touch the fluid, which form a compact
set.

The same number serves tents that stand beside their cells.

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

/-- The places that a tent of at most some radius may have and touch the fluid lie in a ball. -/
private theorem exists_dist_le (bounded : Bornology.IsBounded device.Ω) (greatest : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ device.Ω, ∀ y, Metric.infDist y device.Ω ≤ 4 / 5 * greatest →
      dist x y ≤ D := by
  obtain ⟨D, D_le⟩ := Metric.isBounded_iff.mp bounded
  refine ⟨|D| + |4 / 5 * greatest + 1|, by positivity, fun x x_mem y near => ?_⟩
  obtain ⟨z, z_mem, z_near⟩ :=
    (Metric.infDist_lt_iff ⟨x, x_mem⟩).mp (near.trans_lt (lt_add_one _))
  refine (dist_triangle x z y).trans (add_le_add ((D_le x_mem z_mem).trans (le_abs_self D)) ?_)
  rw [dist_comm]
  exact z_near.le.trans (le_abs_self _)

/-- **One number is above the inverse of the mass** of all tents that touch the fluid of a bounded
device and whose radii lie between two positive numbers. -/
theorem exists_inv_tentMass_le (bounded : Bornology.IsBounded device.Ω) {least greatest : ℝ}
    (least_pos : 0 < least) : ∃ W : ℝ, 0 ≤ W ∧ ∀ R y, least ≤ R → R ≤ greatest →
      Metric.infDist y device.Ω ≤ 4 / 5 * R → (tentMass device R y)⁻¹ ≤ W := by
  rcases device.Ω.eq_empty_or_nonempty with empty | ⟨x₀, x₀_mem⟩
  · exact ⟨0, le_rfl, fun R y _ _ _ => by simp [tentMass, empty]⟩
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  obtain ⟨D, -, D_le⟩ := exists_dist_le device bounded greatest
  let places := {p : ℝ × ℝ³ | p.1 ∈ Icc least greatest ∧ Metric.infDist p.2 device.Ω ≤ 4 / 5 * p.1}
  have closed : IsClosed places := (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le ((Metric.continuous_infDist_pt _).comp continuous_snd) (by fun_prop))
  have compact : IsCompact places :=
    (isCompact_Icc.prod (isCompact_closedBall x₀ D)).of_isClosed_subset closed
      fun p ⟨within, near⟩ => ⟨within, Metric.mem_closedBall'.mpr
        (D_le x₀ x₀_mem _ (near.trans (by linarith [within.2])))⟩
  have inside : places ⊆ Ioi 0 ×ˢ univ := fun p p_mem => ⟨least_pos.trans_le p_mem.1.1, trivial⟩
  rcases places.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨0, le_rfl, fun R y low high near =>
      absurd (show (R, y) ∈ places from ⟨⟨low, high⟩, near⟩) (empty ▸ notMem_empty _)⟩
  · obtain ⟨p, p_mem, smallest⟩ :=
      compact.exists_isMinOn nonempty ((continuousOn_tentMass device finite).mono inside)
    have p_pos : 0 < p.1 := (inside p_mem).1
    have pos := tentMass_pos device p_pos ⟨x₀, x₀_mem⟩ (p_mem.2.trans_lt (by linarith))
    refine ⟨(tentMass device p.1 p.2)⁻¹, (inv_pos.mpr pos).le, fun R y low high near => ?_⟩
    exact inv_anti₀ pos (isMinOn_iff.mp smallest (R, y) ⟨⟨low, high⟩, near⟩)

/-- **One number is above the weights** of all tents in a bounded device whose radii lie between two
positive numbers. -/
theorem Kernel.exists_tent_le (bounded : Bornology.IsBounded device.Ω) (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ rod, least ≤ R rod → R rod ≤ greatest →
      ∀ x, (Kernel.tent device seat seat_mem R R_pos shift small).w rod x ≤ W := by
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  refine ⟨W, W_nonneg, fun rod low high x => ?_⟩
  simp only [Kernel.tent]
  refine indicator_le' (fun x _ => ?_) (fun _ _ => W_nonneg) x
  by_cases touches : exposure device (R rod) (seat rod.x) = 0
  · rwa [touches, zero_mul]
  have mass_nonneg : 0 ≤ (tentMass device (R rod) (seat rod.x + shift rod))⁻¹ :=
    inv_nonneg.mpr (integral_nonneg (tent_nonneg _ _))
  rw [div_eq_mul_inv]
  refine (mul_le_of_le_one_left (mul_nonneg (tent_nonneg _ _ _) mass_nonneg)
    (exposure_le_one device (R_pos rod) _)).trans ?_
  exact (mul_le_of_le_one_left mass_nonneg (tent_le_one (R_pos rod) _ _)).trans
    (W_le _ _ low high ((infDist_add_le device _ _).trans
      (by linarith [infDist_lt_of_exposure device (R_pos rod) touches, small rod])))

/-- **The weights of all tents follow the place alike** within a bounded device, for radii that lie
between two positive numbers. -/
theorem Kernel.exists_tent_follows (bounded : Bornology.IsBounded device.Ω) (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ rod, least ≤ R rod → R rod ≤ greatest →
      ∀ x ∈ device.Ω, ∀ x' ∈ device.Ω,
        |(Kernel.tent device seat seat_mem R R_pos shift small).w rod x -
          (Kernel.tent device seat seat_mem R R_pos shift small).w rod x'| ≤ K * dist x x' := by
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  refine ⟨W * (3 / least), by positivity, fun rod low high x x_mem x' x'_mem => ?_⟩
  simp only [Kernel.tent]
  rw [indicator_of_mem x_mem, indicator_of_mem x'_mem]
  by_cases touches : exposure device (R rod) (seat rod.x) = 0
  · rw [touches, zero_mul, zero_mul, sub_self, abs_zero]
    positivity
  set y := seat rod.x + shift rod
  have mass_nonneg : 0 ≤ (tentMass device (R rod) y)⁻¹ :=
    inv_nonneg.mpr (integral_nonneg (tent_nonneg _ _))
  have mass_le : (tentMass device (R rod) y)⁻¹ ≤ W :=
    W_le _ _ low high ((infDist_add_le device _ _).trans
      (by linarith [infDist_lt_of_exposure device (R_pos rod) touches, small rod]))
  -- a tent is as high at one place about another as the other way around
  have turn (z : ℝ³) : MicroSimulator.tent (R rod) y z = MicroSimulator.tent (R rod) z y :=
    Finset.prod_congr rfl fun i _ => by rw [abs_sub_comm]
  have near : |MicroSimulator.tent (R rod) y x - MicroSimulator.tent (R rod) y x'| ≤
      3 / least * dist x x' := by
    rw [turn, turn]
    refine (abs_tent_sub_le least_pos low low le_rfl).trans_eq ?_
    rw [sub_self, abs_zero, mul_zero, add_zero]
    ring
  rw [← mul_sub, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, abs_mul, abs_mul,
    abs_of_nonneg (exposure_nonneg _ _ _), abs_of_nonneg mass_nonneg]
  calc _ ≤ 1 * (3 / least * dist x x' * W) := by
        gcongr
        exact exposure_le_one device (R_pos rod) _
    _ = _ := by ring

/-- How much a cell is in touch with the fluid follows the radius and the place of its tent, where
the second of two tents touches the fluid. -/
private theorem abs_exposure_sub_le {r R R' : ℝ} (r_pos : 0 < r) (le : r ≤ R) (le' : r ≤ R')
    {D : ℝ} {y y' : ℝ³} (near : Metric.infDist y' device.Ω ≤ D) :
    |exposure device R y - exposure device R' y'| ≤
      5 / 2 / r * dist y y' + 5 / 2 * D / r ^ 2 * |R - R'| := by
  refine (abs_factor_sub_le (r := 2 / 5 * r) (by positivity) (by linarith) (by linarith)
    Metric.infDist_nonneg near).trans (add_le_add ?_ (le_of_eq ?_))
  · rw [div_le_iff₀ (by positivity)]
    refine (Metric.lipschitz_infDist_pt device.Ω).dist_le_mul y y' |>.trans_eq ?_
    rw [NNReal.coe_one]
    field_simp
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    field_simp

/-- What two tents that touch the fluid weigh at a point of it follows their radii and places. -/
private theorem exists_quotient_sub_le (bounded : Bornology.IsBounded device.Ω)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R R' y y', least ≤ R → R ≤ greatest → least ≤ R' → R' ≤ greatest →
      Metric.infDist y device.Ω < 4 / 5 * R → Metric.infDist y' device.Ω < 4 / 5 * R' →
      ∀ x ∈ device.Ω,
        |tent R y x / tentMass device R y - tent R' y' x / tentMass device R' y'| ≤
          K * (dist y y' + |R - R'|) := by
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict device.Ω) := ⟨by simpa using finite.lt_top⟩
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  obtain ⟨D, D_nonneg, D_le⟩ := exists_dist_le device bounded greatest
  set V := (volume.restrict device.Ω).real univ
  let K := 3 * (1 / least + D / least ^ 2)
  have K_nonneg : 0 ≤ K := by positivity
  refine ⟨W * V * K * W + W * K, by positivity,
    fun R R' y y' low high low' high' near near' x inside => ?_⟩
  have R_pos := least_pos.trans_le low
  have R'_pos := least_pos.trans_le low'
  set d := dist y y' + |R - R'| with d_eq
  have d_nonneg : 0 ≤ d := by positivity
  have tents : ∀ x ∈ device.Ω, |tent R y x - tent R' y' x| ≤ K * d := by
    intro x x_mem
    refine (abs_tent_sub_le (D := D) least_pos low low' ?_).trans ?_
    · rw [← dist_eq_norm]
      exact D_le x x_mem _ (near'.le.trans (by linarith))
    · simp only [K, d_eq]
      have a : 0 ≤ 1 / least * |R - R'| := by positivity
      have b : 0 ≤ D / least ^ 2 * dist y y' := by positivity
      rw [div_eq_mul_one_div (dist _ _)]
      linarith
  set m := tentMass device R y with m_eq
  set m' := tentMass device R' y' with m'_eq
  have m_pos : 0 < m := tentMass_pos device R_pos ⟨x, inside⟩ (near.trans (by linarith))
  have m'_pos : 0 < m' :=
    tentMass_pos device R'_pos ⟨x, inside⟩ (near'.trans (by linarith))
  have masses : |m' - m| ≤ K * d * V := by
    rw [abs_sub_comm, m_eq, m'_eq]
    unfold tentMass
    rw [← integral_sub (integrable_tent R_pos y).integrableOn
      (integrable_tent R'_pos y').integrableOn]
    refine (norm_setIntegral_le_of_norm_le_const (C := K * d) finite.lt_top
      fun x x_mem => (Real.norm_eq_abs _).trans_le (tents x x_mem)).trans_eq ?_
    simp [V, measureReal_def]
  set t := tent R y x
  set t' := tent R' y' x
  have split : t / m - t' / m' = m⁻¹ * (t * (m' - m)) * m'⁻¹ + m'⁻¹ * (t - t') := by
    field_simp
    ring
  have low_m : m⁻¹ ≤ W := W_le _ _ low high near.le
  have low_m' : m'⁻¹ ≤ W := W_le _ _ low' high' near'.le
  have first : |t * (m' - m)| ≤ V * K * d := by
    rw [abs_mul, abs_of_nonneg (tent_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (tent_le_one R_pos _ _)).trans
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

/-- **The weights of a tent follow its radius and its place**, at all points of a bounded device
alike, for radii that are at least `least`. -/
theorem Kernel.exists_tent_sub_le (bounded : Bornology.IsBounded device.Ω) (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ rod rod' : Rod, least ≤ R rod → R rod ≤ greatest → least ≤ R rod' →
      R rod' ≤ greatest → ∀ x, |(Kernel.tent device seat seat_mem R R_pos shift small).w rod x -
        (Kernel.tent device seat seat_mem R R_pos shift small).w rod' x| ≤
          K * (dist (seat rod.x) (seat rod'.x) + dist (shift rod) (shift rod') +
            |R rod - R rod'|) := by
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  obtain ⟨K, K_nonneg, quotient_near⟩ :=
    exists_quotient_sub_le device bounded (greatest := greatest) least_pos
  let C := 5 / 2 / least + 5 / 2 * |2 / 5 * greatest| / least ^ 2
  have C_nonneg : 0 ≤ C := by positivity
  refine ⟨C * W + K, by positivity, ?_⟩
  -- the second of the two cells may be taken to touch the fluid
  suffices half : ∀ rod rod' : Rod, least ≤ R rod → R rod ≤ greatest → least ≤ R rod' →
      R rod' ≤ greatest → exposure device (R rod') (seat rod'.x) ≠ 0 → ∀ x,
        |(Kernel.tent device seat seat_mem R R_pos shift small).w rod x -
          (Kernel.tent device seat seat_mem R R_pos shift small).w rod' x| ≤
            (C * W + K) * (dist (seat rod.x) (seat rod'.x) + dist (shift rod) (shift rod') +
              |R rod - R rod'|) by
    intro rod rod' low high low' high' x
    by_cases touches' : exposure device (R rod') (seat rod'.x) = 0
    · by_cases touches : exposure device (R rod) (seat rod.x) = 0
      · have none {rod : Rod} (zero : exposure device (R rod) (seat rod.x) = 0) :
            (Kernel.tent device seat seat_mem R R_pos shift small).w rod x = 0 := by
          simp [Kernel.tent, zero]
        rw [none touches, none touches', sub_self, abs_zero]
        positivity
      · rw [abs_sub_comm, dist_comm (seat _), dist_comm (shift _), abs_sub_comm (R rod)]
        exact half rod' rod low' high' low high touches x
    · exact half rod rod' low high low' high' touches' x
  intro rod rod' low high low' high' touches' x
  set d := dist (seat rod.x) (seat rod'.x) + dist (shift rod) (shift rod') + |R rod - R rod'|
    with d_eq
  have d_nonneg : 0 ≤ d := by positivity
  have near' := infDist_lt_of_exposure device (R_pos rod') touches'
  simp only [Kernel.tent]
  by_cases inside : x ∈ device.Ω
  swap
  · rw [indicator_of_notMem inside, indicator_of_notMem inside, sub_self, abs_zero]
    positivity
  rw [indicator_of_mem inside, indicator_of_mem inside]
  have quotient_nonneg (rod : Rod) : 0 ≤ MicroSimulator.tent (R rod) (seat rod.x + shift rod) x /
      tentMass device (R rod) (seat rod.x + shift rod) :=
    div_nonneg (tent_nonneg _ _ _) (integral_nonneg (tent_nonneg _ _))
  have quotient_le (rod : Rod) (low : least ≤ R rod) (high : R rod ≤ greatest)
      (near : Metric.infDist (seat rod.x) device.Ω < 2 / 5 * R rod) :
      MicroSimulator.tent (R rod) (seat rod.x + shift rod) x /
        tentMass device (R rod) (seat rod.x + shift rod) ≤ W := by
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (integral_nonneg (tent_nonneg _ _)))
      (tent_le_one (R_pos rod) _ _)).trans (W_le _ _ low high
        ((infDist_add_le device _ _).trans (by linarith [small rod])))
  have touch : |exposure device (R rod) (seat rod.x) - exposure device (R rod') (seat rod'.x)| ≤
      C * d := by
    refine (abs_exposure_sub_le device least_pos low low'
      (near'.le.trans ((mul_le_mul_of_nonneg_left high' (by norm_num)).trans
        (le_abs_self _)))).trans ?_
    simp only [C, d_eq]
    have a : 0 ≤ 5 / 2 / least * |R rod - R rod'| := by positivity
    have b : 0 ≤ 5 / 2 * |2 / 5 * greatest| / least ^ 2 *
        (dist (seat rod.x) (seat rod'.x) + dist (shift rod) (shift rod')) := by
      positivity
    have c : 0 ≤ 5 / 2 / least * dist (shift rod) (shift rod') := by positivity
    linarith
  set e := exposure device (R rod) (seat rod.x)
  set e' := exposure device (R rod') (seat rod'.x)
  set q := MicroSimulator.tent (R rod) (seat rod.x + shift rod) x /
    tentMass device (R rod) (seat rod.x + shift rod)
  set q' := MicroSimulator.tent (R rod') (seat rod'.x + shift rod') x /
    tentMass device (R rod') (seat rod'.x + shift rod')
  by_cases touches : e = 0
  · have e'_le : e' ≤ C * d := by
      rw [touches, zero_sub, abs_neg] at touch
      exact (le_abs_self _).trans touch
    rw [touches, zero_mul, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (exposure_nonneg _ _ _) (quotient_nonneg rod'))]
    calc e' * q' ≤ C * d * W := mul_le_mul e'_le (quotient_le rod' low' high' near')
          (quotient_nonneg rod') (by positivity)
      _ ≤ (C * W + K) * d := by nlinarith [mul_nonneg K_nonneg d_nonneg]
  · have near := infDist_lt_of_exposure device (R_pos rod) touches
    have beside := quotient_near (R rod) (R rod') (seat rod.x + shift rod)
      (seat rod'.x + shift rod') low high low' high'
      ((infDist_add_le device _ _).trans_lt (by linarith [small rod]))
      ((infDist_add_le device _ _).trans_lt (by linarith [small rod'])) x inside
    have split : e * q - e' * q' = (e - e') * q + e' * (q - q') := by ring
    rw [split, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (quotient_nonneg rod)]
      calc |e - e'| * q ≤ C * d * W :=
            mul_le_mul touch (quotient_le rod low high near) (quotient_nonneg rod) (by positivity)
        _ = C * W * d := by ring
    · rw [abs_mul, abs_of_nonneg (exposure_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exposure_le_one device (R_pos rod') _)).trans
        (beside.trans (mul_le_mul_of_nonneg_left
          (add_le_add (dist_add_add_le _ _ _ _) le_rfl) K_nonneg))

/-- **The weights of a tent in the device sum to how much its cell is in touch with the fluid.** -/
theorem Kernel.setIntegral_tent (part : device.Ω.Nonempty) (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    (rod : Rod) :
    ∫ x in device.Ω, (Kernel.tent device seat seat_mem R R_pos shift small).w rod x =
      exposure device (R rod) (seat rod.x) := by
  simp only [Kernel.tent]
  rw [setIntegral_indicator device.open_Ω.measurableSet, inter_self, integral_const_mul,
    integral_div]
  by_cases touches : exposure device (R rod) (seat rod.x) = 0
  · rw [touches, zero_mul]
  · refine (congrArg _ (div_self (tentMass_pos device (R_pos rod) part ?_).ne')).trans (mul_one _)
    exact (infDist_add_le device _ _).trans_lt (by
      linarith [infDist_lt_of_exposure device (R_pos rod) touches, small rod, R_pos rod])

/-- The weights of a tent in the device sum to at most one. -/
theorem Kernel.setIntegral_tent_le_one (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    (rod : Rod) :
    ∫ x in device.Ω, (Kernel.tent device seat seat_mem R R_pos shift small).w rod x ≤ 1 := by
  rcases device.Ω.eq_empty_or_nonempty with empty | part
  · simp [empty]
  · rw [Kernel.setIntegral_tent device part]
    exact exposure_le_one device (R_pos rod) _

/-- **What a cell reads of a field that is not negative** is at most a multiple of its amount. -/
theorem Kernel.read_le {device : Device σ} (kernel : Kernel device) {rod : Rod} {W : ℝ}
    (weight_le : ∀ x, kernel.w rod x ≤ W) {f : ℝ³ → ℝ}
    (f_nonneg : 0 ≤ᵐ[device.volume] f) (integrable : Integrable f device.volume) :
    kernel.read rod f ≤ W * ∫ x, f x ∂device.volume := by
  rw [kernel.read_eq, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (integrable.const_mul W) ?_
  · filter_upwards [f_nonneg] with x x_nonneg
    exact mul_nonneg (kernel.nonneg rod x) x_nonneg
  · filter_upwards [f_nonneg] with x x_nonneg
    exact mul_le_mul_of_nonneg_right (weight_le x) x_nonneg

end MicroSimulator
