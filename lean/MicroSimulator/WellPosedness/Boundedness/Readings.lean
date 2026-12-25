module

public import MicroSimulator.Transport.Signals.Inside /- exists_isInside_near -/
public import MicroSimulator.WellPosedness.Equations.Slowing /- exists_tentOf_sub_le -/

/-!
# What a cell reads of a signal, seen through finitely many fields

A cell reads a signal by weights that follow its center and its radius. For centers within a bound
and radii between two positive numbers, a few of these weights are near all of them, and each is
near a smooth field that vanishes at the walls. So finitely many such fields `φ` tell what any of
the cells reads,

  `|∫ w c - ∫ c φ| ≤ M ε`,

for one of the fields and for every signal that is nowhere above `M`. That is `exists_seeing` and
`abs_read_sub_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **One number is above the weights** by which cells read signals, for radii that are not too
small. -/
theorem exists_exchangeKernel_le (bounded : Bornology.IsBounded model.device.Ω) {least : ℝ}
    (greatest : ℝ) (least_pos : 0 < least) : ∃ W : ℝ, 0 ≤ W ∧ ∀ rod : Rod, least ≤ rod.r →
      rod.r ≤ greatest → ∀ x, model.exchangeKernel.w rod x ≤ W := by
  have R_pos (rod : Rod) : 0 < 5 / 2 * rod.r := mul_pos (by norm_num) rod.r_pos
  obtain ⟨W, W_nonneg, le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem
    (fun rod => 5 / 2 * rod.r) R_pos _ (norm_zero_le_tent R_pos) (least := 5 / 2 * least)
    (greatest := 5 / 2 * greatest) (by positivity)
  exact ⟨W, W_nonneg, fun rod low high => le rod (by linarith) (by linarith)⟩

/-- The weights by which a cell reads sum to at most one, wherever it is. -/
theorem setIntegral_exchangeKernel_le_one (rod : Rod) :
    ∫ x in model.device.Ω, model.exchangeKernel.w rod x ≤ 1 :=
  Kernel.setIntegral_tent_le_one model.device model.environment.device.region.seat
    model.environment.device.region.seat_mem (fun rod => 5 / 2 * rod.r)
      (fun rod => mul_pos (by norm_num) rod.r_pos) _
      (norm_zero_le_tent fun rod => mul_pos (by norm_num) rod.r_pos) _

/-- **Cells that are near each other read by near weights**, summed over the fluid. -/
theorem exists_integral_exchangeKernel_sub_le (bounded : Bornology.IsBounded model.device.Ω)
    {least : ℝ} (greatest : ℝ) (least_pos : 0 < least) : ∃ K : ℝ, 0 ≤ K ∧ ∀ rod rod' : Rod,
      least ≤ rod.r → rod.r ≤ greatest → least ≤ rod'.r → rod'.r ≤ greatest →
        ∫ x in model.device.Ω, |model.exchangeKernel.w rod x - model.exchangeKernel.w rod' x| ≤
          K * (dist rod.x rod'.x + |rod.r - rod'.r|) := by
  obtain ⟨K, K_nonneg, near⟩ := exists_tentOf_sub_le bounded (fun rod => 5 / 2 * rod.r)
    (fun rod => mul_pos (by norm_num) rod.r_pos) (least := 5 / 2 * least)
    (greatest := 5 / 2 * greatest) (by positivity)
  set V := volume.real model.device.Ω
  refine ⟨5 / 2 * K * V, by positivity, fun rod rod' low high low' high' => ?_⟩
  have each (x : ℝ³) : |model.exchangeKernel.w rod x - model.exchangeKernel.w rod' x| ≤
      5 / 2 * K * (dist rod.x rod'.x + |rod.r - rod'.r|) := by
    refine (near rod rod' (by linarith) (by linarith) (by linarith) (by linarith) x).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    have := mul_nonneg K_nonneg (dist_nonneg (x := rod.x) (y := rod'.x))
    linarith
  have whole := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := model.device.Ω)
    bounded.measure_lt_top fun x _ => (norm_norm _).trans_le ((Real.norm_eq_abs _).trans_le
      (each x))
  refine ((le_abs_self _).trans whole).trans_eq ?_
  ring

/-- **A few cells are near all others** whose centers are within `far` and whose radii are between
two numbers. -/
private theorem exists_few (least greatest far : ℝ) {η : ℝ} (η_pos : 0 < η) :
    ∃ few : Set Rod, few.Finite ∧ (∀ rod ∈ few, least ≤ rod.r ∧ rod.r ≤ greatest) ∧
      ∀ rod : Rod, ‖rod.x‖ ≤ far → least ≤ rod.r → rod.r ≤ greatest →
        ∃ rod' ∈ few, dist rod.x rod'.x + |rod.r - rod'.r| ≤ 2 * η := by
  let known : Set Rod := {rod | ‖rod.x‖ ≤ far ∧ least ≤ rod.r ∧ rod.r ≤ greatest}
  let place (rod : Rod) : ℝ³ × ℝ := (rod.x, rod.r)
  have small : TotallyBounded (place '' known) :=
    ((isCompact_closedBall (0 : ℝ³) far).prod isCompact_Icc).totallyBounded.subset (by
      rintro _ ⟨rod, ⟨inside, low, high⟩, rfl⟩
      exact ⟨mem_closedBall_zero_iff.mpr inside, low, high⟩)
  obtain ⟨centers, centers_mem, centers_finite, covers⟩ :=
    Metric.finite_approx_of_totallyBounded small η η_pos
  obtain ⟨few, few_mem, few_finite, few_eq⟩ :=
    exists_subset_image_finite_and.mp ⟨centers, centers_mem, centers_finite, rfl⟩
  refine ⟨few, few_finite, fun rod rod_mem => (few_mem rod_mem).2, fun rod far_le low high => ?_⟩
  obtain ⟨y, y_mem, close⟩ := mem_iUnion₂.mp (covers ⟨rod, ⟨far_le, low, high⟩, rfl⟩)
  obtain ⟨rod', rod'_mem, rfl⟩ := few_eq ▸ y_mem
  refine ⟨rod', rod'_mem, ?_⟩
  have first : dist rod.x rod'.x ≤ η := (le_max_left _ _).trans (Metric.mem_ball.mp close).le
  have second : dist rod.r rod'.r ≤ η := (le_max_right _ _).trans (Metric.mem_ball.mp close).le
  rw [Real.dist_eq] at second
  linarith

/-- **Finitely many fields inside the fluid see all cells**: the weights of any cell whose center
is within `far` and whose radius is between two positive numbers are near one of them. -/
theorem exists_seeing (bounded : Bornology.IsBounded model.device.Ω) {least : ℝ} (greatest far : ℝ)
    (least_pos : 0 < least) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ fields : Set (ℝ³ → ℝ), fields.Finite ∧ (∀ φ ∈ fields, model.device.IsInside φ) ∧
      ∀ rod : Rod, ‖rod.x‖ ≤ far → least ≤ rod.r → rod.r ≤ greatest →
        ∃ φ ∈ fields, ∫ x in model.device.Ω, |model.exchangeKernel.w rod x - φ x| ≤ ε := by
  have finite := model.device.isFiniteMeasure_volume bounded
  have finite' : IsFiniteMeasure (volume.restrict model.device.Ω) :=
    isFiniteMeasure_of_le model.device.volume (Measure.le_add_right le_rfl)
  obtain ⟨W, W_nonneg, W_le⟩ := exists_exchangeKernel_le bounded greatest least_pos
  obtain ⟨K, K_nonneg, near⟩ := exists_integral_exchangeKernel_sub_le bounded greatest least_pos
  obtain ⟨few, few_finite, few_mem, covers⟩ := exists_few least greatest far
    (show 0 < ε / (4 * (K + 1)) by positivity)
  have weights (rod : Rod) :
      Integrable (model.exchangeKernel.w rod) (volume.restrict model.device.Ω) :=
    (model.exchangeKernel.integrable rod).restrict
  have square (rod : Rod) (rod_mem : rod ∈ few) :
      MemLp (model.exchangeKernel.w rod) 2 (volume.restrict model.device.Ω) :=
    .of_bound (weights rod).aestronglyMeasurable W
      (.of_forall fun x => (Real.norm_of_nonneg (model.exchangeKernel.nonneg rod x)).trans_le
        (W_le rod (few_mem rod rod_mem).1 (few_mem rod rod_mem).2 x))
  choose! seen inside seen_near using fun rod rod_mem =>
    Device.exists_isInside_near (square rod rod_mem) (half_pos ε_pos)
  refine ⟨seen '' few, few_finite.image _, ?_, fun rod far_le low high => ?_⟩
  · rintro _ ⟨rod, rod_mem, rfl⟩
    exact inside rod rod_mem
  obtain ⟨rod', rod'_mem, close⟩ := covers rod far_le low high
  refine ⟨_, mem_image_of_mem _ rod'_mem, ?_⟩
  have field : Integrable (seen rod') (volume.restrict model.device.Ω) :=
    ((inside rod' rod'_mem).smooth.continuous.integrable_of_hasCompactSupport
      (inside rod' rod'_mem).compact).restrict
  have first := ((weights rod).sub (weights rod')).abs
  have second := ((weights rod').sub field).abs
  have between : ∫ x in model.device.Ω, |model.exchangeKernel.w rod x - seen rod' x| ≤
      (∫ x in model.device.Ω, |model.exchangeKernel.w rod x - model.exchangeKernel.w rod' x|) +
        ∫ x in model.device.Ω, |model.exchangeKernel.w rod' x - seen rod' x| :=
    (integral_mono ((weights rod).sub field).abs (first.add second)
      fun x => abs_sub_le _ _ _).trans_eq (integral_add first second)
  have moved := (near rod rod' low high (few_mem _ rod'_mem).1 (few_mem _ rod'_mem).2).trans
    (mul_le_mul_of_nonneg_left close K_nonneg)
  have small : K * (2 * (ε / (4 * (K + 1)))) ≤ ε / 2 := by
    rw [show K * (2 * (ε / (4 * (K + 1)))) = K / (K + 1) * (ε / 2) by field_simp; ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  linarith [seen_near rod' rod'_mem]

/-- **What a cell reads is near what a field sees**, if its weights are near the field and the
signal is bounded. -/
theorem abs_read_sub_le {rod : Rod} {φ : ℝ³ → ℝ} (field : model.device.IsInside φ) {ε most : ℝ}
    (near : ∫ x in model.device.Ω, |model.exchangeKernel.w rod x - φ x| ≤ ε)
    (most_nonneg : 0 ≤ most)
    {c : Lp ℝ 2 model.device.volume} (c_le : ∀ᵐ x ∂model.device.volume, |c x| ≤ most) :
    |model.exchangeKernel.read rod c - ∫ x, c x * φ x ∂model.device.volume| ≤ most * ε := by
  have inside : volume.restrict model.device.Ω ≤ model.device.volume :=
    Measure.le_add_right le_rfl
  have measurable := (Lp.aestronglyMeasurable c).mono_measure inside
  have c_le' := ae_mono inside c_le
  have weights : Integrable (model.exchangeKernel.w rod) (volume.restrict model.device.Ω) :=
    (model.exchangeKernel.integrable rod).restrict
  have values : Integrable φ (volume.restrict model.device.Ω) :=
    (field.smooth.continuous.integrable_of_hasCompactSupport field.compact).restrict
  have reads : IntegrableOn (fun x => model.exchangeKernel.w rod x • c x) model.device.Ω :=
    weights.mul_bdd (c := most) measurable c_le'
  have sees : IntegrableOn (fun x => c x * φ x) model.device.Ω :=
    values.bdd_mul (c := most) measurable c_le'
  rw [model.device.integral_volume fun x outside => by rw [field.eq_zero outside, mul_zero],
    Kernel.read, ← integral_sub reads sees, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((weights.sub values).abs.const_mul most) ?_).trans ?_
  · filter_upwards [c_le'] with x x_le
    rw [smul_eq_mul, mul_comm (c x), ← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right x_le (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left near most_nonneg

end MicroSimulator.Model
