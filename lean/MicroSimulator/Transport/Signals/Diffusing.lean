module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm /- ae_le_lpNorm_exponent_top -/
public import MicroSimulator.Transport.Signals.Flows /- SoluteField, differences -/

/-!
# Diffusion that varies from place to place

Among cells a signal diffuses more slowly than in the medium, so its diffusivity `D` is a field, and
it changes as the cells move. `Device.Diffuses` says of a course of such fields what the theory of
signals needs of it: that it can be measured in time, and that at almost every place it stays
between one positive number and one greatest number. How much `D` changes from place to place does
not matter. Cells may have sharp edges.

Gradients enter with `D` through `Device.dim`, the field `D ∇c`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

variable (device) in
/-- **A bounded field times a gradient**, `a ∇c`. -/
def dim : Lp ℝ ⊤ device.volume →L[ℝ] Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL device.volume ⊤ 2 2

/-- At almost every place it is the product. -/
theorem coeFn_dim (a : Lp ℝ ⊤ device.volume) (w : Lp ℝ³ 2 device.volume) :
    device.dim a w =ᵐ[device.volume] fun x => a x • w x :=
  ContinuousLinearMap.coeFn_holder _ a w

/-- It is no larger than the greatest value of the field times the gradient. -/
theorem norm_dim_le (a : Lp ℝ ⊤ device.volume) (w : Lp ℝ³ 2 device.volume) :
    ‖device.dim a w‖ ≤ ‖a‖ * ‖w‖ :=
  (ContinuousLinearMap.norm_holder_apply_apply_le _ a w).trans (by
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.opNorm_lsmul_le)

/-- A bounded field is at almost every place no larger than its norm. -/
theorem ae_abs_le_norm (a : Lp ℝ ⊤ device.volume) : ∀ᵐ x ∂device.volume, |a x| ≤ ‖a‖ :=
  ae_le_lpNorm_exponent_top (Lp.memLp a)

/-- A field that is nowhere larger than a number has a norm that is not either. -/
theorem norm_le_of_ae_abs_le [IsFiniteMeasure device.volume] {a : Lp ℝ ⊤ device.volume} {C : ℝ}
    (C_nonneg : 0 ≤ C) (le : ∀ᵐ x ∂device.volume, |a x| ≤ C) : ‖a‖ ≤ C := by
  simpa using Lp.norm_le_of_ae_bound (f := a) C_nonneg (by simpa only [Real.norm_eq_abs] using le)

/-- **Diffusion lowers a gradient** by at least the least diffusivity. -/
theorem le_inner_dim {a : Lp ℝ ⊤ device.volume} {α : ℝ} (ge : ∀ᵐ x ∂device.volume, α ≤ a x)
    (w : Lp ℝ³ 2 device.volume) : α * ‖w‖ ^ 2 ≤ ⟪device.dim a w, w⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, L2.inner_def, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  filter_upwards [ge, coeFn_dim a w, Lp.coeFn_smul α w] with x least product scaled
  rw [product, scaled, Pi.smul_apply, real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_right least real_inner_self_nonneg

/-- **A course of diffusivities** at the times in `s`: at almost every place they are between `α`,
which is positive, and `β`. -/
structure Diffuses (device : Device σ) (s : Set ℝ) (D : ℝ → Lp ℝ ⊤ device.volume) (α β : ℝ) :
    Prop where
  /-- the signal diffuses everywhere -/
  pos : 0 < α
  /-- the diffusivity can be measured in time -/
  measurable : AEStronglyMeasurable D (MeasureTheory.volume.restrict s)
  /-- it is nowhere less than `α` -/
  ge : ∀ t ∈ s, ∀ᵐ x ∂device.volume, α ≤ D t x
  /-- it is nowhere more than `β` -/
  le : ∀ t ∈ s, ‖D t‖ ≤ β

namespace Diffuses

variable {s s' : Set ℝ} {D D' : ℝ → Lp ℝ ⊤ device.volume} {α β : ℝ}

/-- It is one at some of the times. -/
theorem mono (diffuses : device.Diffuses s D α β) (sub : s' ⊆ s) : device.Diffuses s' D α β where
  pos := diffuses.pos
  measurable := diffuses.measurable.mono_measure (Measure.restrict_mono sub le_rfl)
  ge t t_mem := diffuses.ge t (sub t_mem)
  le t t_mem := diffuses.le t (sub t_mem)

/-- What counts of a diffusivity is what it is at the times. -/
theorem congr (diffuses : device.Diffuses s D α β) (s_measurable : MeasurableSet s)
    (same : ∀ t ∈ s, D t = D' t) : device.Diffuses s D' α β where
  pos := diffuses.pos
  measurable := diffuses.measurable.congr
    ((ae_restrict_iff' s_measurable).mpr (.of_forall same))
  ge t t_mem := same t t_mem ▸ diffuses.ge t t_mem
  le t t_mem := same t t_mem ▸ diffuses.le t t_mem

/-- **By a clock** that started at another time it is one too. -/
theorem later (diffuses : device.Diffuses s D α β) (a : ℝ) :
    device.Diffuses ((a + ·) ⁻¹' s) (fun t => D (a + t)) α β where
  pos := diffuses.pos
  measurable := diffuses.measurable.comp_measurePreserving
    ((measurePreserving_add_left MeasureTheory.volume a).restrict_preimage_emb
      (measurableEmbedding_addLeft a) s)
  ge _ t_mem := diffuses.ge _ t_mem
  le _ t_mem := diffuses.le _ t_mem

/-- From any time on it is one. -/
theorem restart {T r : ℝ} (diffuses : device.Diffuses (Icc 0 T) D α β) (r_mem : r ∈ Icc 0 T) :
    device.Diffuses (Icc 0 (T - r)) (fun t => D (t + r)) α β := by
  have later := (diffuses.later r).mono (s' := Icc 0 (T - r)) fun t t_mem =>
    ⟨add_nonneg r_mem.1 t_mem.1, by linarith [t_mem.2]⟩
  simpa only [add_comm r] using later

/-- It is nowhere negative. -/
theorem nonneg (diffuses : device.Diffuses s D α β) {t : ℝ} (t_mem : t ∈ s) :
    ∀ᵐ x ∂device.volume, 0 ≤ D t x :=
  (diffuses.ge t t_mem).mono fun _ => diffuses.pos.le.trans

/-- It is square-integrable in time. -/
theorem memLp {T : ℝ} (diffuses : device.Diffuses (Icc 0 T) D α β) :
    MemLp D 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
  .of_bound diffuses.measurable β
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall diffuses.le))

/-- What it makes of a square-integrable course of gradients is square-integrable. -/
theorem memLp_dim {T : ℝ} (diffuses : device.Diffuses (Icc 0 T) D α β)
    {w : ℝ → Lp ℝ³ 2 device.volume} (square : MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    MemLp (fun t => device.dim (D t) (w t)) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
  square.of_le_mul (c := β)
    (device.dim.aestronglyMeasurable_comp₂ diffuses.measurable square.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem =>
      (norm_dim_le _ _).trans (mul_le_mul_of_nonneg_right (diffuses.le t t_mem) (norm_nonneg _))))

end Diffuses

end MicroSimulator.Device
