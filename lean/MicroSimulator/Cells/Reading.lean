module

public import MicroSimulator.Cells.Kernel /- Kernel.read -/
public import MicroSimulator.Device.Fields /- Device.volume -/

/-!
# What a cell reads of a field of finite energy

A flow past the corner of a wall has no greatest speed, and its velocity at a point of the wall has
no meaning. Its energy is finite all the same, and that is enough for a cell to read it. A cell
reads a mean, by weights that are at most some number `W`, so by the inequality of Cauchy and
Schwarz it reads at most `W √V` times the size of the field in the mean square, in a device of the
volume `V` (`Kernel.norm_read_le`). Two cells whose weights differ by at most `δ` read values that
differ by at most `δ √V` times that size (`Kernel.norm_read_sub_le`). So what a cell reads varies
with its place as smoothly as its weights do, however rough the field is.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E]

/-- **The integral of the size of a field** is at most its size in the mean square times the root of
the volume. -/
theorem integral_norm_le_sqrt_mul {μ : Measure ℝ³} [IsFiniteMeasure μ] (f : Lp E 2 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ √(μ.real Set.univ) * ‖f‖ := by
  have size := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2)
    one_le_two (Lp.aestronglyMeasurable f)
  have finite : eLpNorm f 2 μ * μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠
      ⊤ := ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
  have real := ENNReal.toReal_mono finite size
  rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f), ← integral_norm_eq_lintegral_enorm
    (Lp.aestronglyMeasurable f), ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow] at real
  refine real.trans_eq ?_
  rw [mul_comm, Real.sqrt_eq_rpow]
  norm_num [measureReal_def]

/-- **A cell reads nothing in a reservoir**: its weights lie in the fluid. -/
theorem Kernel.read_eq [NormedSpace ℝ E] {σ : Type*} {device : Device σ} (kernel : Kernel device)
    (rod : Rod) (f : ℝ³ → E) : kernel.read rod f = ∫ x, kernel.w rod x • f x ∂device.volume :=
  (device.integral_volume fun x outside => by rw [kernel.supported rod x outside, zero_smul]).symm

/-- The weights of a cell can be measured. -/
theorem Kernel.aestronglyMeasurable {σ : Type*} {device : Device σ} (kernel : Kernel device)
    (rod : Rod) : AEStronglyMeasurable (kernel.w rod) device.volume :=
  device.aestronglyMeasurable_volume (kernel.integrable rod).aestronglyMeasurable.restrict
    (kernel.supported rod)

namespace Kernel

variable [NormedSpace ℝ E] {σ : Type*} {device : Device σ} (kernel : Kernel device)
  [IsFiniteMeasure device.volume] {rod rod' : Rod}

/-- What weights that are at most `W` take of a field can be summed. -/
private theorem integrable_weigh {w : ℝ³ → ℝ} (measurable : AEStronglyMeasurable w device.volume)
    {W : ℝ} (le : ∀ x, |w x| ≤ W) (f : Lp E 2 device.volume) :
    Integrable (fun x => w x • f x) device.volume :=
  ((Lp.memLp f).integrable one_le_two).bdd_smul W measurable (.of_forall le)

/-- Weights that are at most `W` give at most `W √V` times the size of the field. -/
private theorem norm_integral_weigh_le {w : ℝ³ → ℝ} {W : ℝ} (le : ∀ x, |w x| ≤ W)
    (f : Lp E 2 device.volume) :
    ‖∫ x, w x • f x ∂device.volume‖ ≤ W * √(device.volume.real Set.univ) * ‖f‖ := by
  have W_nonneg : 0 ≤ W := (abs_nonneg _).trans (le 0)
  refine (norm_integral_le_of_norm_le (((Lp.memLp f).integrable one_le_two).norm.const_mul W)
    (.of_forall fun x => ?_)).trans ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (le x) (norm_nonneg _)
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mul f) W_nonneg

/-- **A cell reads at most a multiple of the size of a field** in the mean square. -/
theorem norm_read_le {W : ℝ} (le : ∀ x, kernel.w rod x ≤ W) (f : Lp E 2 device.volume) :
    ‖kernel.read rod f‖ ≤ W * √(device.volume.real Set.univ) * ‖f‖ := by
  rw [read_eq]
  exact norm_integral_weigh_le (fun x => (abs_of_nonneg (kernel.nonneg rod x)).trans_le (le x)) f

/-- **Cells of near weights read near values** of one field. -/
theorem norm_read_sub_le {W δ : ℝ} (le : ∀ x, kernel.w rod x ≤ W) (le' : ∀ x, kernel.w rod' x ≤ W)
    (near : ∀ x, |kernel.w rod x - kernel.w rod' x| ≤ δ) (f : Lp E 2 device.volume) :
    ‖kernel.read rod f - kernel.read rod' f‖ ≤ δ * √(device.volume.real Set.univ) * ‖f‖ := by
  have size (rod : Rod) (x : ℝ³) := abs_of_nonneg (kernel.nonneg rod x)
  simp only [read_eq]
  rw [← integral_sub
    (integrable_weigh (kernel.aestronglyMeasurable rod) (fun x => (size rod x).trans_le (le x)) f)
    (integrable_weigh (kernel.aestronglyMeasurable rod') (fun x => (size rod' x).trans_le (le' x))
      f)]
  simp only [← sub_smul]
  exact norm_integral_weigh_le near f

/-- **What a cell reads of a difference** is the difference of what it reads. -/
theorem read_sub {W : ℝ} (le : ∀ x, kernel.w rod x ≤ W) (f g : Lp E 2 device.volume) :
    kernel.read rod (f - g : Lp E 2 device.volume) = kernel.read rod f - kernel.read rod g := by
  have size (x : ℝ³) := (abs_of_nonneg (kernel.nonneg rod x)).trans_le (le x)
  simp only [read_eq]
  rw [← integral_sub (integrable_weigh (kernel.aestronglyMeasurable rod) size f)
    (integrable_weigh (kernel.aestronglyMeasurable rod) size g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x same
  rw [same, Pi.sub_apply, smul_sub]

/-- **What a cell reads varies continuously with the field.** -/
theorem continuous_read {W : ℝ} (le : ∀ x, kernel.w rod x ≤ W) :
    Continuous fun f : Lp E 2 device.volume => kernel.read rod f := by
  refine (LipschitzWith.of_dist_le_mul (K := (W * √(device.volume.real Set.univ)).toNNReal)
    fun f g => ?_).continuous
  have W_nonneg : 0 ≤ W := (kernel.nonneg rod 0).trans (le 0)
  rw [dist_eq_norm, dist_eq_norm, ← kernel.read_sub le, Real.coe_toNNReal _ (by positivity)]
  exact kernel.norm_read_le le _

end Kernel

/-- A cell reads nothing of nothing. -/
theorem Kernel.read_zero [NormedSpace ℝ E] {σ : Type*} {device : Device σ}
    (kernel : Kernel device) (rod : Rod) :
    kernel.read rod (0 : Lp E 2 device.volume) = 0 := by
  rw [read_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero E 2 device.volume] with x zero
  rw [zero, Pi.zero_apply, smul_zero]

end MicroSimulator
