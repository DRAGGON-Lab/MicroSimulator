module

public import MicroSimulator.Coupling.Model.CoupledModel /- transport -/
public import MicroSimulator.Transport.Signals.Inside /- IsInside -/

/-!
# How fast a signal changes, seen through a smooth field

A signal that is nowhere above `M` changes slowly against a field `φ` inside the fluid,

  `|d/dt ∫ c φ| ≤ A ((√V U + (3 (1 + K) D + L) V) M + N E)`,

where `A` bounds the field, its slopes, and how fast these change from place to place, and `K` does
so for the share of its diffusivity that the signal keeps among the cells. `V` is the volume of the
device, `U` the size of the flow in the mean square, `L` how fast the cells break the signal down,
and `E` how much each of the `N` cells gives or takes of it. This is
`CoupledModel.abs_transport_le`. The gradient of the signal does not enter, since its slopes are
moved onto the field.
-/

@[expose] public section

open MeasureTheory
open scoped Gradient NNReal RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ}

/-- **What a cell reads through a field** is at most the bound of the field times what it reads. -/
theorem Kernel.abs_read_mul_le (kernel : Kernel device) (rod : Rod) {c φ : ℝ³ → ℝ} {A most : ℝ}
    (φ_le : ∀ x, |φ x| ≤ A)
    (measurable : AEStronglyMeasurable c (volume.restrict device.Ω))
    (c_nonneg : ∀ᵐ x ∂volume.restrict device.Ω, 0 ≤ c x)
    (c_le : ∀ᵐ x ∂volume.restrict device.Ω, |c x| ≤ most) :
    |kernel.read rod fun x => c x * φ x| ≤ A * kernel.read rod c := by
  have integrable : IntegrableOn (fun x => kernel.w rod x • c x) device.Ω :=
    (kernel.integrable rod).integrableOn.mul_bdd (c := most) measurable c_le
  unfold read
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable.const_mul A) ?_
  filter_upwards [c_nonneg] with x x_nonneg
  have w_nonneg := kernel.nonneg rod x
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg w_nonneg,
    abs_of_nonneg x_nonneg]
  calc _ ≤ kernel.w rod x * (c x * A) := by gcongr; exact φ_le x
    _ = _ := by ring

namespace CoupledModel

variable {κ ξ η M : Type*} [DecidableEq η] (model : CoupledModel device κ ξ η M)
  (now : Instant device κ ξ η M)

/-- **What a cell gives of a signal and takes of it**, seen through a field, is at most the bound of
the field times how much that is. -/
theorem abs_given_le {k : κ} {φ : ℝ³ → ℝ} {A most : ℝ} (φ_le : ∀ x, |φ x| ≤ A)
    (whole : ∀ rod, ∫ x in device.Ω, model.exchangeKernel.w rod x ≤ 1) (c_nonneg : 0 ≤ now.c k)
    (c_le : ∀ᵐ x ∂device.volume, |now.c k x| ≤ most) (i : now.alive) :
    |max (model.exchange now i k) 0 * model.exchangeKernel.read (now.rod i) φ -
      max (-model.exchange now i k) 0 *
        (model.exchangeKernel.read (now.rod i) (fun x => now.c k x * φ x) /
          model.exchangeKernel.read (now.rod i) (now.c k))| ≤ |model.exchange now i k| * A := by
  have A_nonneg : 0 ≤ A := (abs_nonneg _).trans (φ_le 0)
  have inside : volume.restrict device.Ω ≤ device.volume := Measure.le_add_right le_rfl
  have c_nonneg' : ∀ᵐ x ∂device.volume, 0 ≤ now.c k x := (Lp.coeFn_nonneg _).mpr c_nonneg
  have reads : |model.exchangeKernel.read (now.rod i) φ| ≤ A := by
    have := model.exchangeKernel.abs_read_mul_le (now.rod i) (c := fun _ => 1) (most := 1)
      φ_le aestronglyMeasurable_const (.of_forall fun _ => zero_le_one)
        (.of_forall fun _ => abs_one.le)
    simp only [one_mul] at this
    refine this.trans (mul_le_of_le_one_right A_nonneg ?_)
    simpa [Kernel.read] using whole (now.rod i)
  have shares := model.exchangeKernel.abs_read_mul_le (now.rod i) (c := now.c k) φ_le
    ((Lp.aestronglyMeasurable _).mono_measure inside) (ae_mono inside c_nonneg')
      (ae_mono inside c_le)
  have read_nonneg : 0 ≤ model.exchangeKernel.read (now.rod i) (now.c k) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mono inside c_nonneg'] with x x_nonneg
    exact mul_nonneg (model.exchangeKernel.nonneg _ x) x_nonneg
  have share : |model.exchangeKernel.read (now.rod i) (fun x => now.c k x * φ x) /
      model.exchangeKernel.read (now.rod i) (now.c k)| ≤ A := by
    rw [abs_div, abs_of_nonneg read_nonneg]
    exact div_le_of_le_mul₀ read_nonneg A_nonneg shares
  rcases le_total 0 (model.exchange now i k) with gives | takes
  · rw [max_eq_left gives, max_eq_right (by linarith), zero_mul, sub_zero, abs_mul]
    exact mul_le_mul_of_nonneg_left reads (abs_nonneg _)
  · rw [max_eq_right takes, max_eq_left (by linarith), zero_mul, zero_sub, abs_neg, abs_mul,
      abs_neg]
    exact mul_le_mul_of_nonneg_left share (abs_nonneg _)

/-- **A signal changes slowly against a field inside the fluid**, if it is bounded and what the
cells leave of its diffusivity has no jumps in the fluid. -/
theorem abs_transport_le [IsFiniteMeasure device.volume] {k : κ} {φ : ℝ³ → ℝ}
    (field : device.IsInside φ) {A K : ℝ≥0} (φ_le : ∀ x, |φ x| ≤ A) (slope_le : ∀ x, ‖∇ φ x‖ ≤ A)
    (follows : LipschitzWith A (∇ φ)) {level : σ → ℝ}
    (mem : (WithLp.toLp 2 (now.c k, now.dc k) : device.SoluteField) ∈ device.solutes level)
    (share : LipschitzOnWith K (model.slowing now.rod fun i => (now.cell i).mark) device.Ω)
    (whole : ∀ rod, ∫ x in device.Ω, model.exchangeKernel.w rod x ≤ 1)
    {most U L E : ℝ} (c_nonneg : 0 ≤ now.c k) (c_le : ∀ᵐ x ∂device.volume, |now.c k x| ≤ most)
    (most_nonneg : 0 ≤ most) (u_le : ‖now.u‖ ≤ U) (loss_le : ∀ x, |model.loss now k x| ≤ L)
    (exchange_le : ∀ i, |model.exchange now i k| ≤ E) :
    |model.transport now k φ| ≤ A *
      ((√(device.volume.real Set.univ) * U + (3 * (1 + K) * model.D k + L) *
        device.volume.real Set.univ) * most + now.alive.card * E) := by
  set V := device.volume.real Set.univ
  have L_nonneg : 0 ≤ L := (abs_nonneg _).trans (loss_le 0)
  have D_nonneg : 0 ≤ model.D k := (model.D_pos k).le
  have a_le (x : ℝ³) : |model.slowing now.rod (fun i => (now.cell i).mark) x| ≤ 1 :=
    (abs_of_pos (model.slowing_pos _ _ x)).trans_le (model.slowing_le_one _ _ x)
  have moved := (field.abs_integral_flux_le slope_le follows most_nonneg mem c_le now.u a_le share
    D_nonneg).trans (show _ ≤ A * ((√V * U + 3 * (1 + K) * model.D k * V) * most) by gcongr)
  have lost : |∫ x, model.loss now k x * now.c k x * φ x ∂device.volume| ≤ L * most * A * V := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [c_le] with x x_le
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (loss_le x) x_le (norm_nonneg _) L_nonneg) (φ_le x)
      (norm_nonneg _) (by positivity)
  have exchanged := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i _ => (model.abs_given_le now (k := k) φ_le whole
      c_nonneg c_le i).trans (mul_le_mul_of_nonneg_right (exchange_le i) A.coe_nonneg))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at exchanged
  have fed : ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      (device.reservoirs.renewal j * model.feed k j * φ (device.reservoirs.mouth j)) = 0 :=
    Finset.sum_eq_zero fun j j_mem => by rw [field.mouth_eq_zero j_mem, mul_zero, mul_zero]
  unfold transport
  rw [field.integral_overflow_eq_zero, fed, sub_zero, add_zero]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add moved lost))
    exchanged).trans_eq ?_)
  ring

end CoupledModel

end MicroSimulator
