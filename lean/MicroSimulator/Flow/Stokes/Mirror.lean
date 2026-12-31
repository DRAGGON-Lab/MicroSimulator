module

public import MicroSimulator.Flow.Stokes.Smear /- rise, pulse -/
public import MicroSimulator.Flow.Stokes.Snug /- ClingsWeakly -/

/-!
# A motion continued through the ports

A motion that vanishes at the walls can be continued by nothing on their other side. At a port it
does not vanish, but it crosses the port along the normal. There it is continued by its mirror
image: what moves along the normal goes on through the port, and what moves across it is turned
around, `Device.extend`. The slopes of the continued motion are the continued slopes, and the
continued motion is not compressed.

A motion that clings weakly to the walls is known only by its integrals against smooth fields, and
these hold of the continued motion about every port, `ClingsWeakly.extend_slope` and
`ClingsWeakly.extend_incompressible`. To see this, fold the smooth field at the port. The integral
over both sides is then one over the device, against the field and its image, one of which is taken
from the other wherever a test field has to vanish at the port. The difference vanishes on the
port alone and not near it, so a thin layer is cut away first, `tendsto_cut`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Mirrors -/

/-- **The mirror image** of a place in the plane that crosses the axis `a` at `c`. -/
noncomputable def mirror (a : Fin 3) (c : ℝ) (y : ℝ³) : ℝ³ :=
  y + (2 * (c - y a)) • EuclideanSpace.single a 1

/-- Along the axis the image is as far on the other side. -/
@[simp] theorem mirror_same (a : Fin 3) (c : ℝ) (y : ℝ³) : mirror a c y a = 2 * c - y a := by
  simp [mirror]
  ring

/-- Across the axis it is where the place is. -/
theorem mirror_of_ne {a b : Fin 3} (ne : b ≠ a) (c : ℝ) (y : ℝ³) : mirror a c y b = y b := by
  simp [mirror, ne]

/-- The image of the image is the place. -/
@[simp] theorem mirror_mirror (a : Fin 3) (c : ℝ) (y : ℝ³) : mirror a c (mirror a c y) = y := by
  ext b
  by_cases same : b = a
  · subst same
    simp
  · simp [mirror_of_ne same]

/-- A place in the plane is its own image. -/
theorem mirror_eq_self {a : Fin 3} {c : ℝ} {y : ℝ³} (on : y a = c) : mirror a c y = y := by
  simp [mirror, on]

/-- Images are as far apart as the places. -/
theorem dist_mirror (a : Fin 3) (c : ℝ) (y z : ℝ³) :
    dist (mirror a c y) (mirror a c z) = dist y z := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases same : b = a
  · subst same
    rw [mirror_same, mirror_same, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    ring
  · rw [mirror_of_ne same, mirror_of_ne same]

/-- A mirror keeps volumes. -/
theorem measurePreserving_mirror (a : Fin 3) (c : ℝ) : MeasurePreserving (mirror a c) := by
  let turned : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    { toFun := mirror a 0
      invFun := mirror a 0
      left_inv := mirror_mirror a 0
      right_inv := mirror_mirror a 0
      map_add' := fun y z => by
        ext b
        by_cases same : b = a
        · subst same
          simp
          ring
        · simp [mirror_of_ne same]
      map_smul' := fun t y => by
        ext b
        by_cases same : b = a
        · subst same
          simp
        · simp [mirror_of_ne same]
      norm_map' := fun y => by
        have far := dist_mirror a 0 y 0
        rwa [mirror_eq_self (y := 0) (by simp), dist_zero_right, dist_zero_right] at far }
  have moved := (measurePreserving_add_right (volume : Measure ℝ³)
    ((2 * c) • EuclideanSpace.single a (1 : ℝ))).comp turned.measurePreserving
  convert moved using 1
  funext y
  ext b
  change _ = (mirror a 0 y + (2 * c) • EuclideanSpace.single a (1 : ℝ)) b
  by_cases same : b = a
  · subst same
    simp
    ring
  · simp [mirror_of_ne same, same]

/-- A mirror is smooth. -/
theorem contDiff_mirror (a : Fin 3) (c : ℝ) : ContDiff ℝ ∞ (mirror a c) := by
  exact contDiff_id.add ((contDiff_const.mul (contDiff_const.sub (contDiff_coordinate a))).smul
    contDiff_const)

/-- The sign that a slope along the axis `j` takes in a mirror across the axis `a`. -/
def mirrorSign (a j : Fin 3) : ℝ := if j = a then -1 else 1

/-- **The slope of an image** is the image of the slope, turned around along the axis. -/
theorem fderiv_comp_mirror {ψ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ ψ) (a : Fin 3) (c : ℝ) (j : Fin 3)
    (y : ℝ³) : fderiv ℝ (ψ ∘ mirror a c) y (EuclideanSpace.single j 1) =
      mirrorSign a j * fderiv ℝ ψ (mirror a c y) (EuclideanSpace.single j 1) := by
  have slope : HasFDerivAt (mirror a c) (.id ℝ ℝ³ +
      ((-2 : ℝ) • (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single a 1 : ℝ³)) y := by
    have along : HasFDerivAt (fun y : ℝ³ => 2 * (c - y a))
        ((-2 : ℝ) • (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ)) y := by
      refine ((((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt (x := y)).const_sub c).const_mul
        2).congr_fderiv ?_
      ext v
      simp
    exact (hasFDerivAt_id y).add (along.smul_const _)
  rw [fderiv_comp y (smooth.differentiable (by simp) _) slope.differentiableAt, slope.fderiv]
  have moved : (.id ℝ ℝ³ + ((-2 : ℝ) • (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single a 1 : ℝ³)) (EuclideanSpace.single j 1 : ℝ³) =
        mirrorSign a j • (EuclideanSpace.single j 1 : ℝ³) := by
    ext b
    by_cases same : j = a
    · subst same
      by_cases at_b : b = j <;> simp [mirrorSign, at_b]
      norm_num
    · by_cases at_b : b = a <;> simp [mirrorSign, same, at_b, Ne.symm same]
  rw [ContinuousLinearMap.comp_apply, moved, map_smul, smul_eq_mul]

/-! ### A thin layer cut away -/

/-- **What is left of a field** when a layer of the thickness `ε` about the plane that crosses the
axis `a` at `c` is cut away. -/
noncomputable def layer (a : Fin 3) (c ε : ℝ) (y : ℝ³) : ℝ :=
  1 - (rise 1 ((y a - c) / ε + 2) - rise 1 ((y a - c) / ε - 2))

/-- The cut is smooth. -/
theorem contDiff_layer (a : Fin 3) (c ε : ℝ) : ContDiff ℝ ∞ (layer a c ε) := by
  have along : ContDiff ℝ ∞ fun y : ℝ³ => (y a - c) / ε :=
    ((contDiff_coordinate a).sub contDiff_const).div_const ε
  exact contDiff_const.sub ((contDiff_rise.comp (along.add contDiff_const)).sub
    (contDiff_rise.comp (along.sub contDiff_const)))

/-- Nothing is left near the plane. -/
theorem layer_eq_zero {a : Fin 3} {c ε : ℝ} (ε_pos : 0 < ε) {y : ℝ³} (near : |y a - c| ≤ ε) :
    layer a c ε y = 0 := by
  have small : |(y a - c) / ε| ≤ 1 := by
    rw [abs_div, abs_of_pos ε_pos]
    exact (div_le_one ε_pos).mpr near
  obtain ⟨low, high⟩ := abs_le.mp small
  rw [layer, rise_of_ge one_pos (by linarith), rise_of_le one_pos (by linarith)]
  norm_num

/-- All is left farther away. -/
theorem layer_eq_one {a : Fin 3} {c ε : ℝ} (ε_pos : 0 < ε) {y : ℝ³} (far : 3 * ε ≤ |y a - c|) :
    layer a c ε y = 1 := by
  have large : 3 ≤ |(y a - c) / ε| := by
    rwa [abs_div, abs_of_pos ε_pos, le_div_iff₀ ε_pos]
  rcases le_abs.mp large with after | before
  · rw [layer, rise_of_ge one_pos (by linarith), rise_of_ge one_pos (by linarith)]
    norm_num
  · rw [layer, rise_of_le one_pos (by linarith), rise_of_le one_pos (by linarith)]
    norm_num

/-- **The edge of the cut** is as steep as the layer is thin. -/
theorem exists_abs_layer_le : ∃ M, 0 ≤ M ∧ ∀ (a : Fin 3) (c ε : ℝ), 0 < ε → ∀ y,
    |layer a c ε y| ≤ M ∧ ∀ j,
      |fderiv ℝ (layer a c ε) y (EuclideanSpace.single j 1)| ≤ M / ε := by
  have compact : HasCompactSupport (pulse 1) :=
    .of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun t some =>
      abs_le.mp (not_lt.mp fun far => some (pulse_eq_zero one_pos far))
  obtain ⟨B, B_le⟩ := compact.exists_bound_of_continuous contDiff_pulse.continuous
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans (B_le 0)
  refine ⟨3 + 2 * B, by positivity, fun a c ε ε_pos y => ⟨?_, fun j => ?_⟩⟩
  · have size (t : ℝ) : 0 ≤ rise 1 t ∧ rise 1 t ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have one := size ((y a - c) / ε + 2)
    have two := size ((y a - c) / ε - 2)
    rw [layer, abs_le]
    constructor <;> linarith [one.1, one.2, two.1, two.2]
  · have along : HasFDerivAt (fun y : ℝ³ => (y a - c) / ε)
        (ε⁻¹ • (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ)) y := by
      have whole :=
        (((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const c).const_mul ε⁻¹
      simp only [← div_eq_inv_mul] at whole
      exact whole
    have slope : HasFDerivAt (layer a c ε) _ y :=
      (((hasDerivAt_rise _).comp_hasFDerivAt y (along.add_const 2)).sub
        ((hasDerivAt_rise _).comp_hasFDerivAt y (along.sub_const 2))).const_sub 1
    rw [slope.fderiv]
    have first := B_le ((y a - c) / ε + 2)
    have second := B_le ((y a - c) / ε - 2)
    rw [Real.norm_eq_abs] at first second
    have unit : |(EuclideanSpace.single j 1 : ℝ³) a| ≤ 1 := by
      by_cases same : a = j <;> simp [same]
    have value : (-(pulse 1 ((y a - c) / ε + 2) • ε⁻¹ • (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ) -
        pulse 1 ((y a - c) / ε - 2) • ε⁻¹ • (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ)))
          (EuclideanSpace.single j 1) = (pulse 1 ((y a - c) / ε - 2) -
            pulse 1 ((y a - c) / ε + 2)) * (EuclideanSpace.single j 1 : ℝ³) a / ε := by
      simp only [neg_apply, sub_apply, smul_apply, smul_eq_mul]
      change -(_ * (ε⁻¹ * (EuclideanSpace.single j 1 : ℝ³) a) -
        _ * (ε⁻¹ * (EuclideanSpace.single j 1 : ℝ³) a)) = _
      ring
    rw [value, abs_div, abs_of_pos ε_pos]
    refine div_le_div_of_nonneg_right ?_ ε_pos.le
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) unit).trans ((abs_sub _ _).trans ?_)
    linarith

/-- A plane takes up no room. -/
theorem ae_coordinate_ne (a : Fin 3) (c : ℝ) : ∀ᵐ y : ℝ³, y a ≠ c := by
  have flat : ∀ᵐ f : Fin 3 → ℝ, f a ≠ c := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) a c
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).quasiMeasurePreserving.ae flat

/-- A field that is zero on a plane grows no faster than its slope away from it. -/
private theorem abs_le_mul_of_eq_zero {q : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ q) {L : ℝ}
    (L_le : ∀ y, ‖fderiv ℝ q y‖ ≤ L) {a : Fin 3} {c : ℝ} (zero : ∀ y, y a = c → q y = 0) (y : ℝ³) :
    |q y| ≤ L * |y a - c| := by
  let y' : ℝ³ := y + (c - y a) • EuclideanSpace.single a 1
  have on : y' a = c := by simp [y']
  have rise := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := q) (C := L)
    (fun x _ => smooth.differentiable (by simp) x) (fun x _ => L_le x) (mem_univ y') (mem_univ y)
  rw [zero y' on, sub_zero, Real.norm_eq_abs] at rise
  refine rise.trans_eq (congrArg (L * ·) ?_)
  have moved : y - y' = -((c - y a) • EuclideanSpace.single a (1 : ℝ)) := by
    simp only [y']
    abel
  rw [moved, norm_neg, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  simp

/-- **A layer that is thin enough does not count.** The integral of a field that is zero on a plane,
and of its slope, is the limit of those of the field with a thin layer about the plane cut away. -/
theorem tendsto_cut {Ω : Set ℝ³} {q F G : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ q)
    (compact : HasCompactSupport q) {a : Fin 3} {c : ℝ} (zero : ∀ y, y a = c → q y = 0) (j : Fin 3)
    (F_int : IntegrableOn F Ω) (G_int : IntegrableOn G Ω) :
    Tendsto (fun k : ℕ => ∫ y in Ω, (q * layer a c (1 / (k + 1))) y * F y +
      fderiv ℝ (q * layer a c (1 / (k + 1))) y (EuclideanSpace.single j 1) * G y) atTop
        (𝓝 (∫ y in Ω, q y * F y + fderiv ℝ q y (EuclideanSpace.single j 1) * G y)) := by
  obtain ⟨B, B_le⟩ := compact.exists_bound_of_continuous smooth.continuous
  obtain ⟨L, L_le⟩ := (compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (smooth.continuous_fderiv (by simp))
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans (B_le 0)
  have L_nonneg : 0 ≤ L := (norm_nonneg _).trans (L_le 0)
  obtain ⟨M, M_nonneg, M_le⟩ := exists_abs_layer_le
  have thin (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  have cut_smooth (k : ℕ) : ContDiff ℝ ∞ (q * layer a c (1 / (k + 1))) :=
    smooth.mul (contDiff_layer _ _ _)
  have slope (k : ℕ) (y : ℝ³) :
      fderiv ℝ (q * layer a c (1 / (k + 1))) y (EuclideanSpace.single j 1) =
        q y * fderiv ℝ (layer a c (1 / (k + 1))) y (EuclideanSpace.single j 1) +
          layer a c (1 / (k + 1)) y * fderiv ℝ q y (EuclideanSpace.single j 1) := by
    rw [fderiv_mul (smooth.differentiable (by simp) y)
      ((contDiff_layer _ _ _).differentiable (by simp) y)]
    rfl
  have unit (y : ℝ³) : |fderiv ℝ q y (EuclideanSpace.single j 1)| ≤ L := by
    refine ((fderiv ℝ q y).le_opNorm _).trans ?_
    simpa using L_le y
  -- far from the plane a thin layer changes nothing
  have same {k : ℕ} {y : ℝ³} (far : 3 * (1 / (k + 1) : ℝ) < |y a - c|) :
      layer a c (1 / (k + 1)) =ᶠ[𝓝 y] fun _ => 1 := by
    have continuous : Continuous fun y : ℝ³ => |y a - c| :=
      ((contDiff_coordinate a).continuous.sub continuous_const).abs
    filter_upwards [continuous.continuousAt.eventually (lt_mem_nhds far)] with x x_far
    exact layer_eq_one (thin k) x_far.le
  refine tendsto_integral_of_dominated_convergence
    (fun y => B * M * ‖F y‖ + (3 * L * M + M * L) * ‖G y‖) (fun k => ?_)
      ((F_int.norm.const_mul _).add (G_int.norm.const_mul _))
        (fun k => .of_forall fun y => ?_) ?_
  · exact ((cut_smooth k).continuous.aestronglyMeasurable.mul F_int.aestronglyMeasurable).add
      ((((cut_smooth k).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.mul G_int.aestronglyMeasurable)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (B_le y) ((M_le a c _ (thin k) y).1) (norm_nonneg _) B_nonneg
    · rw [norm_mul, slope]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      · rw [norm_mul]
        by_cases far : 3 * (1 / (k + 1) : ℝ) < |y a - c|
        · rw [(same far).fderiv_eq]
          simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, norm_zero, mul_zero]
          positivity
        · have small := abs_le_mul_of_eq_zero smooth L_le zero y
          have steep := (M_le a c _ (thin k) y).2 j
          calc ‖q y‖ * _ ≤ (L * (3 * (1 / (k + 1) : ℝ))) * (M / (1 / (k + 1) : ℝ)) :=
                mul_le_mul (small.trans (mul_le_mul_of_nonneg_left (not_lt.mp far) L_nonneg)) steep
                  (abs_nonneg _) (by positivity)
            _ = 3 * L * M := by field_simp
      · rw [norm_mul]
        exact mul_le_mul ((M_le a c _ (thin k) y).1) (unit y) (norm_nonneg _) M_nonneg
  · filter_upwards [ae_restrict_of_ae (ae_coordinate_ne a c)] with y off
    refine tendsto_const_nhds.congr' ?_
    have shrinks : Tendsto (fun k : ℕ => 3 * (1 / (k + 1) : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
    filter_upwards [shrinks.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr off)))]
      with k far
    rw [slope, (same far).fderiv_eq, Pi.mul_apply, (same far).eq_of_nhds]
    simp

namespace Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {c : σ → ℝ}

variable (device) in
/-- **Ports that stand flush in planes** across the axes `axis` at `c`. Near a port the fluid lies
on one side of its plane, and touches the plane in the port alone. So a channel runs straight into
its port, as wide as the port is. -/
structure Flush (axis : σ → Fin 3) (c : σ → ℝ) : Prop where
  /-- a port holds its edges -/
  closed : ∀ i, IsCompact (device.port i)
  /-- no two ports touch -/
  apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)
  /-- a port lies in its plane -/
  on : ∀ i, ∀ x ∈ device.port i, x (axis i) = c i
  /-- the axis is normal to it -/
  across : device.LiesAcross axis
  /-- finitely many ports are open -/
  few : {i | (device.port i).Nonempty}.Finite
  /-- the fluid lies on one side, and meets the plane in the port -/
  inward : ∀ i, ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ y in 𝓝ˢ (device.port i), y ∈ closure device.Ω →
    0 ≤ s * (y (axis i) - c i) ∧ (y (axis i) = c i → y ∈ device.port i)

/-- **The open ports**, all others being empty. -/
noncomputable def Flush.busy (flush : device.Flush axis c) : Finset σ := flush.few.toFinset

/-- All others are empty. -/
theorem Flush.port_eq_empty (flush : device.Flush axis c) {i : σ} (i_notMem : i ∉ flush.busy) :
    device.port i = ∅ :=
  not_nonempty_iff_eq_empty.mp (by simpa [busy] using i_notMem)

namespace ClingsWeakly

variable {W : device.VelocityField}

/-- **One slope of a weak motion** against a smooth field, which is zero near each port that the
slope and the motion both cross. -/
private theorem slope_of_clear (clings : device.ClingsWeakly axis W) {q : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ q) (compact : HasCompactSupport q) {j a : Fin 3}
    (clear : ∀ k, j = axis k → a = axis k → ∀ x ∈ device.port k, q =ᶠ[𝓝 x] 0) :
    ∫ x in device.Ω, q x * W.snd x j a + fderiv ℝ q x (EuclideanSpace.single j 1) * W.fst x a =
      0 := by
  let unit : VelocityGradient := PiLp.single 2 j (EuclideanSpace.single a 1)
  have test : device.IsTestStress axis fun x => q x • unit :=
    { smooth := smooth.smul contDiff_const
      compact := compact.smul_right
      free := fun k x x_mem => by
        by_cases both : j = axis k ∧ a = axis k
        · filter_upwards [clear k both.1 both.2 x x_mem] with y zero
          simp [zero]
        · refine .of_forall fun y => ?_
          by_cases first : axis k = j
          · have second : axis k ≠ a := fun same => both ⟨first.symm, same.symm⟩
            simp [unit, first, first ▸ second]
          · simp [unit, first] }
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (clings.gradient _ test)
  have turned : stressDiv (fun x => q x • unit) x =
      fderiv ℝ q x (EuclideanSpace.single j 1) • EuclideanSpace.single a 1 := by
    unfold stressDiv
    rw [fderiv_smul_const (smooth.differentiable (by simp) x)]
    refine (Finset.sum_eq_single j (fun k _ ne => ?_) (by simp)).trans ?_
    · simp [unit, ne]
    · simp [unit]
  change _ = ⟪q x • unit, W.snd x⟫ + ⟪stressDiv (fun x => q x • unit) x, W.fst x⟫
  rw [turned, real_inner_smul_left, real_inner_smul_left]
  have first : ⟪unit, W.snd x⟫ = W.snd x j a := by
    rw [PiLp.inner_apply]
    refine (Finset.sum_eq_single j (fun k _ ne => ?_) (by simp)).trans ?_
    · simp [unit, ne]
    · simp [unit, EuclideanSpace.inner_single_left]
  rw [first, EuclideanSpace.inner_single_left]
  simp

/-- What vanishes on the plane of a port vanishes near the port once a layer is cut away. -/
private theorem cut_eventually_zero {q : ℝ³ → ℝ} {b : Fin 3} {e : ℝ} {x : ℝ³} (on : x b = e)
    (k : ℕ) : q * layer b e (1 / (k + 1)) =ᶠ[𝓝 x] 0 := by
  have thin : (0 : ℝ) < 1 / (k + 1) := by positivity
  have continuous : Continuous fun y : ℝ³ => |y b - e| :=
    ((contDiff_coordinate b).continuous.sub continuous_const).abs
  have here : |x b - e| < 1 / (k + 1) := by simpa [on] using thin
  filter_upwards [continuous.continuousAt.eventually (gt_mem_nhds here)] with y y_near
  rw [Pi.mul_apply, layer_eq_zero thin y_near.le, mul_zero, Pi.zero_apply]

/-- A coordinate of a velocity can be summed over a bounded device. -/
theorem integrableOn_fst (bounded : Bornology.IsBounded device.Ω) (W : device.VelocityField)
    (a : Fin 3) : IntegrableOn (fun x => W.fst x a) device.Ω := by
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
  have whole := ((Lp.memLp W.fst).integrable one_le_two).restrict (s := device.Ω)
  rw [device.restrict_volume] at whole
  exact (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).integrable_comp whole

/-- So can one of its slopes. -/
theorem integrableOn_snd (bounded : Bornology.IsBounded device.Ω) (W : device.VelocityField)
    (j a : Fin 3) : IntegrableOn (fun x => W.snd x j a) device.Ω := by
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
  have whole := ((Lp.memLp W.snd).integrable one_le_two).restrict (s := device.Ω)
  rw [device.restrict_volume] at whole
  exact (((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ³) j : VelocityGradient →L[ℝ] ℝ³))).integrable_comp whole

/-- What a field that stays away from a port is near it. -/
private theorem eventually_zero {q : ℝ³ → ℝ} {k : σ} (apart : Disjoint (tsupport q) (device.port k))
    {x : ℝ³} (x_mem : x ∈ device.port k) : q =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun near => disjoint_left.mp apart near x_mem

/-- **One slope of a weak motion about a port.** The field need only be zero on the plane of the
port, if the slope and the motion both cross it. -/
private theorem slope_about (clings : device.ClingsWeakly axis W) (flush : device.Flush axis c)
    (bounded : Bornology.IsBounded device.Ω) {q : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ q)
    (compact : HasCompactSupport q) {i : σ}
    (apart : ∀ k, k ≠ i → Disjoint (tsupport q) (device.port k)) {j a : Fin 3}
    (zero : j = axis i → a = axis i → ∀ y, y (axis i) = c i → q y = 0) :
    ∫ x in device.Ω, q x * W.snd x j a + fderiv ℝ q x (EuclideanSpace.single j 1) * W.fst x a =
      0 := by
  by_cases both : j = axis i ∧ a = axis i
  · have limit := tendsto_cut smooth compact (zero both.1 both.2) j
      (integrableOn_snd bounded W j a) (integrableOn_fst bounded W a)
    refine tendsto_nhds_unique limit (tendsto_const_nhds.congr fun n => ?_)
    refine (clings.slope_of_clear (smooth.mul (contDiff_layer _ _ _)) compact.mul_right
      fun k _ _ x x_mem => ?_).symm
    by_cases same : k = i
    · subst same
      exact cut_eventually_zero (flush.on k x x_mem) n
    · filter_upwards [eventually_zero (apart k same) x_mem] with y none
      simp [none]
  · refine clings.slope_of_clear smooth compact fun k first second x x_mem => ?_
    by_cases same : k = i
    · exact absurd ⟨same ▸ first, same ▸ second⟩ both
    · exact eventually_zero (apart k same) x_mem

/-- The work of a pressure, by coordinates. -/
private theorem inner_gradient_eq (q : ℝ³ → ℝ) (x w : ℝ³) :
    ⟪∇ q x, w⟫ = ∑ a, fderiv ℝ q x (EuclideanSpace.single a 1) * w a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gradient_apply, real_inner_eq_re_inner ℝ]
  simp [mul_comm]

/-- A smooth field that is zero near the ports is a pressure at rest. -/
private theorem pressure_of_clear (passes : device.Passes W.fst) {q : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ q) (compact : HasCompactSupport q)
    (clear : ∀ k, ∀ x ∈ device.port k, q =ᶠ[𝓝 x] 0) :
    ∫ x in device.Ω, ∑ a, fderiv ℝ q x (EuclideanSpace.single a 1) * W.fst x a = 0 := by
  have test : device.untied.IsTestSolute 0 q :=
    ⟨smooth, compact, 0, fun k => eventually_nhdsSet_iff_forall.mpr (clear k)⟩
  simpa only [inner_gradient_eq] using (test.integral_inner_gradient _).symm.trans (passes q test)

/-- **What a weak motion carries about a port.** -/
private theorem pressure_about (passes : device.Passes W.fst) (flush : device.Flush axis c)
    (bounded : Bornology.IsBounded device.Ω) {q : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ q)
    (compact : HasCompactSupport q) {i : σ}
    (apart : ∀ k, k ≠ i → Disjoint (tsupport q) (device.port k))
    (zero : ∀ y, y (axis i) = c i → q y = 0) :
    ∫ x in device.Ω, ∑ a, fderiv ℝ q x (EuclideanSpace.single a 1) * W.fst x a = 0 := by
  have summable {f : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
      (a : Fin 3) : IntegrableOn
        (fun x => fderiv ℝ f x (EuclideanSpace.single a 1) * W.fst x a) device.Ω := by
    have slope : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single a 1) :=
      (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have slope_compact : HasCompactSupport fun x => fderiv ℝ f x (EuclideanSpace.single a 1) :=
      (compact.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) (by simp)
    obtain ⟨L, L_le⟩ := slope_compact.exists_bound_of_continuous slope
    exact (integrableOn_fst bounded W a).bdd_mul slope.aestronglyMeasurable (.of_forall L_le)
  have limit := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_cut smooth compact zero a (F := 0) integrableOn_zero (integrableOn_fst bounded W a)
  simp only [Pi.zero_apply, mul_zero, zero_add] at limit
  rw [integral_finsetSum _ fun a _ => summable smooth compact a]
  refine tendsto_nhds_unique limit (tendsto_const_nhds.congr fun n => ?_)
  have cut_smooth : ContDiff ℝ ∞ (q * layer (axis i) (c i) (1 / (n + 1))) :=
    smooth.mul (contDiff_layer _ _ _)
  have cut_compact : HasCompactSupport (q * layer (axis i) (c i) (1 / (n + 1))) :=
    compact.mul_right
  rw [← integral_finsetSum _ fun a _ => summable cut_smooth cut_compact a]
  refine (pressure_of_clear passes cut_smooth cut_compact fun k x x_mem => ?_).symm
  by_cases same : k = i
  · subst same
    exact cut_eventually_zero (flush.on k x x_mem) n
  · filter_upwards [eventually_zero (apart k same) x_mem] with y none
    simp [none]

end ClingsWeakly

/-! ### The continued motion -/

/-- The places near a port have their images near it. -/
theorem Flush.mirror_mem_thickening (flush : device.Flush axis c) {δ : ℝ} {i : σ} {y : ℝ³} :
    mirror (axis i) (c i) y ∈ Metric.thickening δ (device.port i) ↔
      y ∈ Metric.thickening δ (device.port i) := by
  have half {y : ℝ³} (y_mem : y ∈ Metric.thickening δ (device.port i)) :
      mirror (axis i) (c i) y ∈ Metric.thickening δ (device.port i) := by
    obtain ⟨x, x_mem, near⟩ := Metric.mem_thickening_iff.mp y_mem
    refine Metric.mem_thickening_iff.mpr ⟨x, x_mem, ?_⟩
    rwa [← mirror_eq_self (flush.on i x x_mem), dist_mirror]
  exact ⟨fun y_mem => by simpa using half y_mem, half⟩

variable (device) in
/-- **A field continued through the ports**, as far as `δ` around them. Its image behind the port
`i` of `F` is taken with the factor `s i`. -/
noncomputable def extend (F : Finset σ) (axis : σ → Fin 3) (c : σ → ℝ) (δ : ℝ) (s : σ → ℝ)
    (f : ℝ³ → ℝ) (y : ℝ³) : ℝ :=
  device.Ω.indicator f y + ∑ i ∈ F, s i *
    (device.Ω ∩ Metric.thickening δ (device.port i)).indicator f (mirror (axis i) (c i) y)

/-- **The integral of a continued field** against a weight is one over the device, against the
weight and its images. -/
theorem integral_mul_extend (F : Finset σ) {δ : ℝ} (s : σ → ℝ) {f ψ : ℝ³ → ℝ}
    (integrable : IntegrableOn f device.Ω) (continuous : Continuous ψ)
    (compact : HasCompactSupport ψ) :
    ∫ y, ψ y * device.extend F axis c δ s f y =
      ∫ y in device.Ω, (ψ y + ∑ i ∈ F, s i * (Metric.thickening δ (device.port i)).indicator
        (ψ ∘ mirror (axis i) (c i)) y) * f y := by
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  have near (i : σ) : MeasurableSet (Metric.thickening δ (device.port i)) :=
    Metric.isOpen_thickening.measurableSet
  obtain ⟨B, B_le⟩ := compact.exists_bound_of_continuous continuous
  have first : Integrable fun y => ψ y * device.Ω.indicator f y :=
    ((integrable_indicator_iff measurable).mpr integrable).bdd_mul
      continuous.aestronglyMeasurable (.of_forall B_le)
  have part (i : σ) :
      Integrable ((device.Ω ∩ Metric.thickening δ (device.port i)).indicator f) :=
    (integrable_indicator_iff (measurable.inter (near i))).mpr
      (integrable.mono_set inter_subset_left)
  have image (i : σ) : Integrable fun y => ψ y *
      (device.Ω ∩ Metric.thickening δ (device.port i)).indicator f (mirror (axis i) (c i) y) :=
    ((measurePreserving_mirror (axis i) (c i)).integrable_comp_of_integrable (part i)).bdd_mul
      continuous.aestronglyMeasurable (.of_forall B_le)
  have back (i : σ) : Integrable fun y => ψ (mirror (axis i) (c i) y) *
      (device.Ω ∩ Metric.thickening δ (device.port i)).indicator f y :=
    (part i).bdd_mul (continuous.comp (contDiff_mirror _ _).continuous).aestronglyMeasurable
      (.of_forall fun y => B_le _)
  have turned (i : σ) : ∫ y, ψ y * (device.Ω ∩ Metric.thickening δ (device.port i)).indicator f
      (mirror (axis i) (c i) y) = ∫ y, ψ (mirror (axis i) (c i) y) *
        (device.Ω ∩ Metric.thickening δ (device.port i)).indicator f y := by
    have embeds : MeasurableEmbedding (mirror (axis i) (c i)) :=
      (contDiff_mirror _ _).continuous.measurableEmbedding
        (Function.LeftInverse.injective (mirror_mirror (axis i) (c i)))
    have moved := (measurePreserving_mirror (axis i) (c i)).integral_comp embeds
      fun y => ψ (mirror (axis i) (c i) y) *
        (device.Ω ∩ Metric.thickening δ (device.port i)).indicator f y
    simpa using moved
  have expand : (fun y => ψ y * device.extend F axis c δ s f y) = fun y =>
      ψ y * device.Ω.indicator f y + ∑ i ∈ F, s i * (ψ y *
        (device.Ω ∩ Metric.thickening δ (device.port i)).indicator f
          (mirror (axis i) (c i) y)) := by
    funext y
    rw [extend, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [expand, integral_add first (integrable_finsetSum _ fun i _ => (image i).const_mul _),
    integral_finsetSum _ fun i _ => (image i).const_mul _]
  simp only [integral_const_mul, turned]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (back i).const_mul _,
    ← integral_add first (integrable_finsetSum _ fun i _ => (back i).const_mul _),
    ← integral_indicator measurable]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases y_mem : y ∈ device.Ω
  · simp only [indicator_of_mem y_mem, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases y_near : y ∈ Metric.thickening δ (device.port i) <;> simp [y_mem, y_near, mul_assoc]
  · simp [y_mem]

/-- **The factors of a continued motion** along the axis `a`: what crosses a port goes on, and what
moves along it is turned around. -/
def onward (axis : σ → Fin 3) (a : Fin 3) (i : σ) : ℝ := -mirrorSign (axis i) a

/-- **A place at which the continued motion obeys the laws of a motion**, as far as a weight about
it reaches: the weight meets no port and no image of the fluid, or it lies near one port. -/
def IsSmooth (device : Device σ) (axis : σ → Fin 3) (c : σ → ℝ) (δ : ℝ) (ψ : ℝ³ → ℝ) : Prop :=
  (∀ k, Disjoint (tsupport ψ) (device.port k) ∧
    ∀ y ∈ device.Ω ∩ Metric.thickening δ (device.port k),
      mirror (axis k) (c k) y ∉ tsupport ψ) ∨
    ∃ i, tsupport ψ ⊆ Metric.thickening δ (device.port i)

namespace ClingsWeakly

variable {W : device.VelocityField} {δ : ℝ}

/-- Only the image behind one port counts for a weight near that port. -/
theorem images_eq (flush : device.Flush axis c)
    (apart : ∀ i k, i ≠ k → Disjoint (Metric.thickening δ (device.port i))
      (Metric.thickening δ (device.port k))) {ψ : ℝ³ → ℝ} {i : σ}
    (near : tsupport ψ ⊆ Metric.thickening δ (device.port i)) (s : σ → ℝ) (y : ℝ³) :
    ∑ k ∈ flush.busy, s k *
      (Metric.thickening δ (device.port k)).indicator (ψ ∘ mirror (axis k) (c k)) y =
        s i * ψ (mirror (axis i) (c i) y) := by
  refine (Finset.sum_eq_single i (fun k _ ne => ?_) fun shut => by
    simp [flush.port_eq_empty shut]).trans ?_
  · by_cases y_mem : y ∈ Metric.thickening δ (device.port k)
    · have none : ψ (mirror (axis k) (c k) y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun y_near => disjoint_left.mp (apart k i ne)
          (flush.mirror_mem_thickening.mpr y_mem) (near y_near)
      rw [indicator_of_mem y_mem, Function.comp_apply, none, mul_zero]
    · rw [indicator_of_notMem y_mem, mul_zero]
  · by_cases y_mem : y ∈ Metric.thickening δ (device.port i)
    · rw [indicator_of_mem y_mem, Function.comp_apply]
    · have none : ψ (mirror (axis i) (c i) y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun y_near =>
          y_mem (flush.mirror_mem_thickening.mp (near y_near))
      rw [indicator_of_notMem y_mem, none]

/-- No image counts for a weight that meets none. -/
private theorem images_eq_zero (F : Finset σ) {ψ : ℝ³ → ℝ}
    (clear : ∀ k, ∀ y ∈ device.Ω ∩ Metric.thickening δ (device.port k),
      mirror (axis k) (c k) y ∉ tsupport ψ) (s : σ → ℝ) {y : ℝ³} (y_mem : y ∈ device.Ω) :
    ∑ k ∈ F, s k * (Metric.thickening δ (device.port k)).indicator (ψ ∘ mirror (axis k) (c k)) y =
      0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases near : y ∈ Metric.thickening δ (device.port k)
  · rw [indicator_of_mem near, Function.comp_apply,
      image_eq_zero_of_notMem_tsupport (clear k y ⟨y_mem, near⟩), mul_zero]
  · rw [indicator_of_notMem near, mul_zero]

/-- A weight folded at a port stays near it. -/
private theorem fold_facts (flush : device.Flush axis c)
    (apart : ∀ i k, i ≠ k → Disjoint (Metric.thickening δ (device.port i))
      (Metric.thickening δ (device.port k))) (δ_pos : 0 < δ) {ψ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) {i : σ}
    (near : tsupport ψ ⊆ Metric.thickening δ (device.port i)) (s : ℝ) :
    ContDiff ℝ ∞ (ψ + s • (ψ ∘ mirror (axis i) (c i))) ∧
      HasCompactSupport (ψ + s • (ψ ∘ mirror (axis i) (c i))) ∧
        ∀ k, k ≠ i → Disjoint (tsupport (ψ + s • (ψ ∘ mirror (axis i) (c i))))
          (device.port k) := by
  have continuous : Continuous (mirror (axis i) (c i)) := (contDiff_mirror _ _).continuous
  let turned : ℝ³ ≃ₜ ℝ³ :=
    { toFun := mirror (axis i) (c i)
      invFun := mirror (axis i) (c i)
      left_inv := mirror_mirror _ _
      right_inv := mirror_mirror _ _
      continuous_toFun := continuous
      continuous_invFun := continuous }
  have image_compact : HasCompactSupport (ψ ∘ mirror (axis i) (c i)) :=
    compact.comp_homeomorph turned
  have image_near : tsupport (ψ ∘ mirror (axis i) (c i)) ⊆
      Metric.thickening δ (device.port i) := by
    refine (tsupport_comp_subset_preimage ψ continuous).trans fun y y_mem => ?_
    exact flush.mirror_mem_thickening.mp (near y_mem)
  have scaled : tsupport (s • (ψ ∘ mirror (axis i) (c i))) ⊆
      tsupport (ψ ∘ mirror (axis i) (c i)) :=
    closure_mono (Function.support_const_smul_subset s _)
  refine ⟨smooth.add ((smooth.comp (contDiff_mirror _ _)).const_smul s),
    compact.add (image_compact.of_isClosed_subset (isClosed_tsupport _) scaled),
      fun k ne => ?_⟩
  refine Disjoint.mono ((tsupport_add _ _).trans (union_subset near (scaled.trans image_near)))
    (Metric.self_subset_thickening δ_pos _) (apart i k ne.symm)

/-- The slope of a folded weight. -/
private theorem fderiv_fold {ψ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ ψ) (b : Fin 3) (e s : ℝ)
    (j : Fin 3) (y : ℝ³) :
    fderiv ℝ (ψ + s • (ψ ∘ mirror b e)) y (EuclideanSpace.single j 1) =
      fderiv ℝ ψ y (EuclideanSpace.single j 1) +
        s * mirrorSign b j * fderiv ℝ ψ (mirror b e y) (EuclideanSpace.single j 1) := by
  have image : ContDiff ℝ ∞ (ψ ∘ mirror b e) := smooth.comp (contDiff_mirror _ _)
  have scaled : ContDiff ℝ ∞ (s • (ψ ∘ mirror b e)) := image.const_smul s
  rw [fderiv_add (smooth.differentiable (by simp) y) (scaled.differentiable (by simp) y),
    fderiv_const_smul (image.differentiable (by simp) y)]
  change _ + s * fderiv ℝ (ψ ∘ mirror b e) y (EuclideanSpace.single j 1) = _
  rw [fderiv_comp_mirror smooth, mul_assoc]
  rfl

/-- **The slopes of the continued motion are the continued slopes.** -/
theorem extend_slope (clings : device.ClingsWeakly axis W) (flush : device.Flush axis c)
    (bounded : Bornology.IsBounded device.Ω) (δ_pos : 0 < δ)
    (apart : ∀ i k, i ≠ k → Disjoint (Metric.thickening δ (device.port i))
      (Metric.thickening δ (device.port k))) {ψ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ ψ)
    (compact : HasCompactSupport ψ) (place : device.IsSmooth axis c δ ψ) (j a : Fin 3) :
    (∫ y, ψ y * device.extend flush.busy axis c δ (fun i => mirrorSign (axis i) j * onward axis a i)
      (fun x => W.snd x j a) y) + ∫ y, fderiv ℝ ψ y (EuclideanSpace.single j 1) *
        device.extend flush.busy axis c δ (onward axis a) (fun x => W.fst x a) y = 0 := by
  have slope : Continuous fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1) :=
    (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have slope_compact : HasCompactSupport fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1) :=
    (compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (by simp)
  have slope_support : tsupport (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) ⊆ tsupport ψ :=
    tsupport_fderiv_apply_subset ℝ _
  have summable {f F : ℝ³ → ℝ} (continuous : Continuous f) (compact : HasCompactSupport f)
      (integrable : IntegrableOn F device.Ω) : IntegrableOn (fun y => f y * F y) device.Ω := by
    obtain ⟨B, B_le⟩ := compact.exists_bound_of_continuous continuous
    exact integrable.bdd_mul continuous.aestronglyMeasurable (.of_forall B_le)
  have values := integrableOn_fst bounded W a
  have slopes := integrableOn_snd bounded W j a
  rw [integral_mul_extend _ _ slopes smooth.continuous compact,
    integral_mul_extend _ _ values slope slope_compact]
  rcases place with clear | ⟨i, near⟩
  · refine Eq.trans ?_ (clings.slope_of_clear smooth compact (j := j) (a := a)
      fun k _ _ x x_mem => eventually_zero (clear k).1 x_mem)
    rw [integral_add (summable smooth.continuous compact slopes)
      (summable slope slope_compact values)]
    congr 1 <;> refine setIntegral_congr_fun device.open_Ω.measurableSet fun y y_mem => ?_
    · simp only [images_eq_zero _ (fun k => (clear k).2) _ y_mem, add_zero]
    · simp only [images_eq_zero _ (fun k y y_mem y_near => (clear k).2 y y_mem
        (slope_support y_near)) _ y_mem, add_zero]
  · let s : ℝ := mirrorSign (axis i) j * onward axis a i
    obtain ⟨fold_smooth, fold_compact, fold_apart⟩ :=
      fold_facts flush apart δ_pos smooth compact near s
    refine Eq.trans ?_ (clings.slope_about flush bounded fold_smooth fold_compact fold_apart
      (j := j) (a := a) fun first second y on => ?_)
    · have fold_slope : Continuous fun y => fderiv ℝ (ψ + s • (ψ ∘ mirror (axis i) (c i))) y
          (EuclideanSpace.single j 1) :=
        (fold_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      rw [integral_add (summable fold_smooth.continuous fold_compact slopes)
        (summable fold_slope ((fold_compact.fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) (by simp)) values)]
      congr 1 <;> refine integral_congr_ae (.of_forall fun y => ?_)
      · simp only [images_eq flush apart near]
        rfl
      · simp only [images_eq flush apart (slope_support.trans near), fderiv_fold smooth]
        have sign : s * mirrorSign (axis i) j = onward axis a i := by
          simp only [s, mirrorSign]
          split_ifs <;> ring
        rw [sign]
    · have image : mirror (axis i) (c i) y = y := mirror_eq_self on
      change ψ y + s * ψ (mirror (axis i) (c i) y) = 0
      rw [image]
      simp only [s, onward, mirrorSign, first, second, ite_true]
      ring

/-- **The continued motion is not compressed**, whether or not it clings to the walls. -/
theorem extend_incompressible (passes : device.Passes W.fst) (flush : device.Flush axis c)
    (bounded : Bornology.IsBounded device.Ω) (δ_pos : 0 < δ)
    (apart : ∀ i k, i ≠ k → Disjoint (Metric.thickening δ (device.port i))
      (Metric.thickening δ (device.port k))) {ψ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ ψ)
    (compact : HasCompactSupport ψ) (place : device.IsSmooth axis c δ ψ) :
    ∑ a, ∫ y, fderiv ℝ ψ y (EuclideanSpace.single a 1) *
      device.extend flush.busy axis c δ (onward axis a) (fun x => W.fst x a) y = 0 := by
  have slope (a : Fin 3) : Continuous fun y => fderiv ℝ ψ y (EuclideanSpace.single a 1) :=
    (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have slope_compact (a : Fin 3) :
      HasCompactSupport fun y => fderiv ℝ ψ y (EuclideanSpace.single a 1) :=
    (compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single a 1))
      (by simp)
  have slope_support (a : Fin 3) :
      tsupport (fun y => fderiv ℝ ψ y (EuclideanSpace.single a 1)) ⊆ tsupport ψ :=
    tsupport_fderiv_apply_subset ℝ _
  have summable {f F : ℝ³ → ℝ} (continuous : Continuous f) (compact : HasCompactSupport f)
      (integrable : IntegrableOn F device.Ω) : IntegrableOn (fun y => f y * F y) device.Ω := by
    obtain ⟨B, B_le⟩ := compact.exists_bound_of_continuous continuous
    exact integrable.bdd_mul continuous.aestronglyMeasurable (.of_forall B_le)
  have values (a : Fin 3) := integrableOn_fst bounded W a
  simp only [integral_mul_extend _ _ (values _) (slope _) (slope_compact _)]
  rcases place with clear | ⟨i, near⟩
  · refine Eq.trans ?_ (pressure_of_clear passes smooth compact
      fun k x x_mem => eventually_zero (clear k).1 x_mem)
    rw [integral_finsetSum _ fun a _ => summable (slope a) (slope_compact a) (values a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine setIntegral_congr_fun device.open_Ω.measurableSet fun y y_mem => ?_
    simp only [images_eq_zero _ (fun k y y_mem y_near => (clear k).2 y y_mem
      (slope_support a y_near)) _ y_mem, add_zero]
  · obtain ⟨fold_smooth, fold_compact, fold_apart⟩ :=
      fold_facts flush apart δ_pos smooth compact near (-1)
    refine Eq.trans ?_ (pressure_about passes flush bounded fold_smooth fold_compact fold_apart
      fun y on => ?_)
    · rw [integral_finsetSum _ fun a _ => summable
        ((fold_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
          ((fold_compact.fderiv (𝕜 := ℝ)).comp_left
            (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) (by simp)) (values a)]
      refine Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun y => ?_)
      simp only [images_eq flush apart ((slope_support a).trans near), fderiv_fold smooth, onward]
      ring
    · change ψ y + -1 * ψ (mirror (axis i) (c i) y) = 0
      rw [mirror_eq_self on]
      ring

end ClingsWeakly

end Device

end MicroSimulator
