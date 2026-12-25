module

public import MicroSimulator.Cells.Reading /- Kernel.norm_read_sub_le -/
public import MicroSimulator.Cells.TentBound /- Kernel.exists_tent_sub_le -/
public import MicroSimulator.Document.Meaning.Basic /- Model.coupled -/

/-!
# What a cell feels of the fluid

The fluid of a document may be rough: past the corner of a wall its velocity has no bound. A cell
does not feel it at a point. It feels a mean of the velocity around its center, and it is turned by
the difference of such means to either side of it. The two together are what it *feels*,
`Model.felt`, a velocity and a gradient.

What is felt is linear in the flow, and it has no jump. Where the device is bounded, the weights of
the means follow the place and the radius of the cell, and so does what is felt. It is at most a
multiple of the energy of the flow (`Model.exists_felt_sub_le`). In a device without end the fluid
is still, and nothing is felt.

These facts need nothing of the flow but its energy, so they hold for a flow that goes around walls
and among cells as they do for one that moves alike everywhere.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **What a cell feels of the fluid**: a velocity, and a gradient of the velocity. -/
abbrev Felt := ℝ³ × (ℝ³ →L[ℝ] ℝ³)

namespace Model

open Document

variable (model : Model)

/-- **What a rod feels** of the flow `u`. -/
noncomputable def felt (u : Lp ℝ³ 2 model.device.volume) (rod : Rod) : Felt :=
  (model.coupled.dragKernel.read rod u, model.coupled.shear rod u)

/-- **What a cell reads of the fluid through a tent** is bounded and follows the cell, for tents
whose radius and shift follow the radius of the cell. -/
private theorem exists_read_sub_le (bounded : Bornology.IsBounded model.device.Ω) {R : Rod → ℝ}
    (R_pos : ∀ rod, 0 < R rod) {shift : Rod → ℝ³} (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    (R_near : ∀ rod rod', |R rod - R rod'| ≤ 5 / 2 * |rod.r - rod'.r|)
    (shift_near : ∀ rod rod', dist (shift rod) (shift rod') ≤ |rod.r - rod'.r|)
    {least greatest : ℝ} (low : ∃ a > 0, ∀ rod, least ≤ rod.r → a ≤ R rod)
    (high : ∃ b, ∀ rod, rod.r ≤ greatest → R rod ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Lp ℝ³ 2 model.device.volume) (rod rod' : Rod),
      least ≤ rod.r → rod.r ≤ greatest → least ≤ rod'.r → rod'.r ≤ greatest →
        ‖(model.tentBeside R R_pos shift small).read rod u‖ ≤ K * ‖u‖ ∧
        ‖(model.tentBeside R R_pos shift small).read rod u -
          (model.tentBeside R R_pos shift small).read rod' u‖ ≤
            K * ‖u‖ * (dist rod.x rod'.x + |rod.r - rod'.r|) := by
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  obtain ⟨a, a_pos, a_le⟩ := low
  obtain ⟨b, le_b⟩ := high
  obtain ⟨W, W_nonneg, W_le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos shift
      small (greatest := b) a_pos
  obtain ⟨K, K_nonneg, near⟩ := Kernel.exists_tent_sub_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos shift
      small (greatest := b) a_pos
  set V := √(model.device.volume.real univ)
  have V_nonneg : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨W * V + K * (7 / 2) * V, by positivity,
    fun u rod rod' low high low' high' => ⟨?_, ?_⟩⟩
  · refine (Kernel.norm_read_le _ (W_le rod (a_le rod low) (le_b rod high)) _).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg u)
  set d := dist rod.x rod'.x + |rod.r - rod'.r|
  have d_nonneg : 0 ≤ d := by positivity
  have weights (x : ℝ³) := (near rod rod' (a_le rod low) (le_b rod high) (a_le rod' low')
    (le_b rod' high') x).trans (mul_le_mul_of_nonneg_left (b := _) (c := 7 / 2 * d) (by
      have seats := model.lipschitzWith_seat.dist_le_mul rod.x rod'.x
      rw [NNReal.coe_one, one_mul] at seats
      have := R_near rod rod'
      have := shift_near rod rod'
      have : 0 ≤ dist rod.x rod'.x := dist_nonneg
      simp only [d]
      linarith) K_nonneg)
  refine (Kernel.norm_read_sub_le _ (W_le rod (a_le rod low) (le_b rod high))
    (W_le rod' (a_le rod' low') (le_b rod' high')) weights _).trans ?_
  calc K * (7 / 2 * d) * V * ‖u‖ = K * (7 / 2) * V * ‖u‖ * d := by ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)

/-- What a cell reads beside it is bounded and follows the cell. -/
private theorem exists_beside_sub_le (bounded : Bornology.IsBounded model.device.Ω) (axis : Fin 3)
    (up : Bool) {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Lp ℝ³ 2 model.device.volume) (rod rod' : Rod),
      least ≤ rod.r → rod.r ≤ greatest → least ≤ rod'.r → rod'.r ≤ greatest →
        ‖(model.besideKernel axis up).read rod u‖ ≤ K * ‖u‖ ∧
        ‖(model.besideKernel axis up).read rod u -
          (model.besideKernel axis up).read rod' u‖ ≤
            K * ‖u‖ * (dist rod.x rod'.x + |rod.r - rod'.r|) := by
  refine model.exists_read_sub_le bounded _ _ (fun rod rod' => ?_) (fun rod rod' => ?_)
    ⟨5 / 2 * least, by positivity, fun rod low => by linarith⟩
    ⟨5 / 2 * greatest, fun rod high => by linarith⟩
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  · have split (a b : ℝ) : (EuclideanSpace.single axis a - EuclideanSpace.single axis b : ℝ³) =
        EuclideanSpace.single axis (a - b) := by
      ext j
      by_cases same : j = axis <;> simp [same]
    rw [dist_eq_norm, split, PiLp.norm_single, Real.norm_eq_abs]
    cases up
    · simp only [Bool.false_eq_true, ite_false]
      rw [neg_sub_neg, abs_sub_comm]
    · simp only [ite_true, le_refl]

/-- What a cell reads of the velocity is bounded and follows the cell. -/
private theorem exists_around_sub_le (bounded : Bornology.IsBounded model.device.Ω)
    {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Lp ℝ³ 2 model.device.volume) (rod rod' : Rod),
      least ≤ rod.r → rod.r ≤ greatest → least ≤ rod'.r → rod'.r ≤ greatest →
        ‖model.coupled.dragKernel.read rod u‖ ≤ K * ‖u‖ ∧
        ‖model.coupled.dragKernel.read rod u -
          model.coupled.dragKernel.read rod' u‖ ≤
            K * ‖u‖ * (dist rod.x rod'.x + |rod.r - rod'.r|) := by
  refine model.exists_read_sub_le bounded model.flowReach_pos
    (norm_zero_le_tent model.flowReach_pos) (fun rod rod' => ?_) (fun rod rod' => ?_) ?_ ?_
  · unfold flowReach
    split_ifs
    · rw [sub_self, abs_zero]
      positivity
    · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  · rw [dist_self]
    positivity
  · unfold flowReach
    split_ifs
    · exact ⟨_, model.averagingRadius_pos, fun _ _ => le_rfl⟩
    · exact ⟨5 / 2 * least, by positivity, fun rod low => by linarith⟩
  · unfold flowReach
    split_ifs
    · exact ⟨_, fun _ _ => le_rfl⟩
    · exact ⟨5 / 2 * greatest, fun rod high => by linarith⟩

/-- Fluid at rest is not felt. -/
theorem felt_zero (rod : Rod) : model.felt 0 rod = 0 := by
  unfold felt CoupledModel.shear
  simp only [Kernel.read_zero, sub_self, smul_zero, ContinuousLinearMap.smulRight_zero,
    Finset.sum_const_zero, Prod.mk_zero_zero]

/-- The size of a gradient that is made of its three differences. -/
private theorem norm_sum_smulRight_le (v : Fin 3 → ℝ³) {C : ℝ} (le : ∀ axis, ‖v axis‖ ≤ C) :
    ‖∑ axis, (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).smulRight (v axis)‖ ≤ 3 * C := by
  have C_nonneg : 0 ≤ C := (norm_nonneg _).trans (le 0)
  refine (norm_sum_le_of_le Finset.univ (f := fun axis =>
    (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).smulRight (v axis)) (n := fun _ => C)
      fun axis _ => ?_).trans_eq (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ C_nonneg fun x => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm]
  exact mul_le_mul (le axis) (PiLp.norm_apply_le x axis) (norm_nonneg _) C_nonneg

/-- **What is felt is bounded and has no jump**: it follows the place and the radius of the cell, by
a multiple of the energy of the flow, for cells whose radii are at least `least`. -/
theorem exists_felt_sub_le (bounded : Bornology.IsBounded model.device.Ω) {least greatest : ℝ}
    (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Lp ℝ³ 2 model.device.volume) (rod rod' : Rod),
      least ≤ rod.r → rod.r ≤ greatest → least ≤ rod'.r → rod'.r ≤ greatest →
        ‖model.felt u rod‖ ≤ K * ‖u‖ ∧
        ‖model.felt u rod - model.felt u rod'‖ ≤
          K * ‖u‖ * (dist rod.x rod'.x + |rod.r - rod'.r|) := by
  obtain ⟨A, A_nonneg, around⟩ :=
    model.exists_around_sub_le bounded (greatest := greatest) least_pos
  choose B B_nonneg beside using fun side : Fin 3 × Bool =>
    model.exists_beside_sub_le bounded side.1 side.2 (greatest := greatest) least_pos
  have B_sum_nonneg : 0 ≤ ∑ side, B side := Finset.sum_nonneg fun side _ => B_nonneg side
  refine ⟨A + 3 * ((∑ side, B side) / least + (∑ side, B side) / least ^ 2), by positivity,
    fun u rod rod' low high low' high' => ?_⟩
  set C := (∑ side, B side) * ‖u‖
  have C_nonneg : 0 ≤ C := by positivity
  have B_le (side) : B side * ‖u‖ ≤ C := mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun side _ => B_nonneg side) (Finset.mem_univ side)) (norm_nonneg u)
  have whole : (A + 3 * ((∑ side, B side) / least + (∑ side, B side) / least ^ 2)) * ‖u‖ =
      A * ‖u‖ + 3 * (C / least + C / least ^ 2) := by ring
  rw [whole]
  set d := dist rod.x rod'.x + |rod.r - rod'.r| with d_eq
  have d_nonneg : 0 ≤ d := by positivity
  -- the difference across the cell, over its width
  let across (rod : Rod) (axis : Fin 3) : ℝ³ := (1 / (2 * rod.r)) •
    ((model.besideKernel axis true).read rod u - (model.besideKernel axis false).read rod u)
  have width {rod : Rod} (low : least ≤ rod.r) : 1 / (2 * rod.r) ≤ 1 / (2 * least) := by gcongr
  have width_nonneg (rod : Rod) : 0 ≤ 1 / (2 * rod.r) := by
    have := rod.r_pos
    positivity
  have pair {rod : Rod} (low : least ≤ rod.r) (high : rod.r ≤ greatest) (axis : Fin 3) :
      ‖(model.besideKernel axis true).read rod u - (model.besideKernel axis false).read rod u‖ ≤
        2 * C := by
    refine (norm_sub_le _ _).trans ?_
    linarith [(beside (axis, true) u rod rod low high low high).1, B_le (axis, true),
      (beside (axis, false) u rod rod low high low high).1, B_le (axis, false)]
  have size (axis : Fin 3) : ‖across rod axis‖ ≤ C / least := by
    rw [norm_smul, Real.norm_of_nonneg (width_nonneg rod)]
    refine (mul_le_mul (width low) (pair low high axis) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  have change (axis : Fin 3) :
      ‖across rod axis - across rod' axis‖ ≤ (C / least + C / least ^ 2) * d := by
    set D := (model.besideKernel axis true).read rod u - (model.besideKernel axis false).read rod u
    set D' := (model.besideKernel axis true).read rod' u -
      (model.besideKernel axis false).read rod' u
    have moved : ‖D - D'‖ ≤ 2 * C * d := by
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      have up := (beside (axis, true) u rod rod' low high low' high').2.trans
        (mul_le_mul_of_nonneg_right (B_le _) d_nonneg)
      have down := (beside (axis, false) u rod rod' low high low' high').2.trans
        (mul_le_mul_of_nonneg_right (B_le _) d_nonneg)
      linarith
    have widths : |1 / (2 * rod.r) - 1 / (2 * rod'.r)| ≤ 1 / (2 * least ^ 2) * d := by
      have r_pos := rod.r_pos
      have r'_pos := rod'.r_pos
      have split : 1 / (2 * rod.r) - 1 / (2 * rod'.r) =
          (rod'.r - rod.r) * (1 / (2 * (rod.r * rod'.r))) := by
        field_simp
      rw [split, abs_mul, abs_of_nonneg (a := 1 / _) (by positivity), abs_sub_comm, mul_comm]
      refine mul_le_mul ?_ (le_add_of_nonneg_left dist_nonneg) (abs_nonneg _) (by positivity)
      rw [sq]
      gcongr
    change ‖(1 / (2 * rod.r)) • D - (1 / (2 * rod'.r)) • D'‖ ≤ _
    have split : (1 / (2 * rod.r)) • D - (1 / (2 * rod'.r)) • D' =
        (1 / (2 * rod'.r)) • (D - D') + (1 / (2 * rod.r) - 1 / (2 * rod'.r)) • D := by
      module
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (width_nonneg rod'), Real.norm_eq_abs]
    refine (add_le_add
      (mul_le_mul (width low') moved (norm_nonneg _) (by positivity))
      (mul_le_mul widths (pair low high axis) (norm_nonneg _) (by positivity))).trans_eq ?_
    field_simp
  refine ⟨max_le ?_ ?_, max_le ?_ ?_⟩
  · refine (around u rod rod' low high low' high').1.trans ?_
    exact le_add_of_nonneg_right (by positivity)
  · refine (norm_sum_smulRight_le (across rod) size).trans ?_
    have : 0 ≤ C / least ^ 2 := by positivity
    have : 0 ≤ A * ‖u‖ := by positivity
    linarith
  · refine (around u rod rod' low high low' high').2.trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) d_nonneg
  · have split : (model.felt u rod - model.felt u rod').2 = ∑ axis,
        (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).smulRight (across rod axis - across rod' axis) := by
      change model.coupled.shear rod u - model.coupled.shear rod' u = _
      unfold CoupledModel.shear
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun axis _ => ?_
      ext x j
      simp [across, mul_sub, coupled]
    rw [split]
    refine (norm_sum_smulRight_le _ change).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) d_nonneg

/-- What is felt of a difference is the difference of what is felt, in a bounded device. -/
theorem felt_sub (bounded : Bornology.IsBounded model.device.Ω)
    (u v : Lp ℝ³ 2 model.device.volume) (rod : Rod) :
    model.felt (u - v) rod = model.felt u rod - model.felt v rod := by
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  have reads (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³)
      (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod) :
      (model.tentBeside R R_pos shift small).read rod (u - v) =
        (model.tentBeside R R_pos shift small).read rod u -
          (model.tentBeside R R_pos shift small).read rod v := by
    obtain ⟨W, -, W_le⟩ := Kernel.exists_tent_le model.device bounded
      model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos shift
        small (greatest := R rod) (R_pos rod)
    exact Kernel.read_sub _ (W_le rod le_rfl le_rfl) u v
  refine Prod.ext (reads model.flowReach model.flowReach_pos _
    (norm_zero_le_tent model.flowReach_pos)) ?_
  change model.coupled.shear rod (u - v : Lp ℝ³ 2 model.device.volume) =
    model.coupled.shear rod u - model.coupled.shear rod v
  unfold CoupledModel.shear
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun axis _ => ?_
  have side (up : Bool) : (model.coupled.besideKernel axis up).read rod
      (u - v : Lp ℝ³ 2 model.device.volume) =
      (model.coupled.besideKernel axis up).read rod u -
        (model.coupled.besideKernel axis up).read rod v :=
    reads _ (fun rod => mul_pos (by norm_num) rod.r_pos) _ fun rod => by
      cases up <;> simp [abs_of_pos rod.r_pos] <;> linarith
  rw [side, side]
  ext x j
  simp only [ContinuousLinearMap.smulRight_apply, sub_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

end Model

end MicroSimulator
