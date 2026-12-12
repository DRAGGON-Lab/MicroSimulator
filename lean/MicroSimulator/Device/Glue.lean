module

public import MicroSimulator.Device.Basic /- Device, IsRegular -/
public import Mathlib.MeasureTheory.Integral.Bochner.Set /- setIntegral_union -/

/-!
# Devices built from pieces

`Box` proves the divergence theorem for one box. A real device is a chamber with channels, and a
`Layout` draws it as boxes that meet along parts of their faces. This module proves that the
divergence theorem passes from the pieces to the whole.

Let two regular devices fill disjoint regions `Ω₁` and `Ω₂` inside a device `Ω`, which they fill
except for a set of no volume, the *interface* where they meet. Then

  `∫_Ω div F = ∫_{Ω₁} div F + ∫_{Ω₂} div F = ∫_{∂Ω₁} ⟪F, n₁⟫ + ∫_{∂Ω₂} ⟪F, n₂⟫`,

and the whole is regular as soon as the two boundary integrals add up to the boundary integral
of the whole. They do when the boundaries are what they should be. Write the area of each piece
as an outer part and a shared part, `area₁ = outer₁ + shared` and `area₂ = outer₂ + shared`, the
shared part being the same measure for both; let the two normals be opposite on the shared part;
and let the whole have the area `outer₁ + outer₂` with the normal of the piece it bounds. Then
the shared part enters once with each sign and cancels.

The statement can be applied again to the result, so a device of any number of pieces is regular
when each piece is and each interface is shared in this way. That two boxes of a `Layout` which
meet along a rectangle share it in this way is not proved here.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

namespace Device

variable {σ σ₁ σ₂ : Type*} {device : Device σ} {first : Device σ₁} {second : Device σ₂}

/-- **Regular pieces make a regular whole.** If two regular devices fill disjoint parts of a
device, all of it but a set of no volume, and their boundary integrals add up to the boundary
integral of the whole for every field, the whole is regular. -/
theorem IsRegular.glue (regular_first : first.IsRegular) (regular_second : second.IsRegular)
    (first_subset : first.Ω ⊆ device.Ω) (second_subset : second.Ω ⊆ device.Ω)
    (apart : Disjoint first.Ω second.Ω)
    (interface_null : volume (device.Ω \ (first.Ω ∪ second.Ω)) = 0)
    (cancels : ∀ F : ℝ³ → ℝ³, ContinuousOn F (closure device.Ω) →
      (∫ x, ⟪F x, first.n x⟫ ∂first.area) + ∫ x, ⟪F x, second.n x⟫ ∂second.area =
        ∫ x, ⟪F x, device.n x⟫ ∂device.area) :
    device.IsRegular := by
  intro F smooth continuous integrable
  have on_first := regular_first F (smooth.mono first_subset)
    (continuous.mono (closure_mono first_subset)) (integrable.mono_set first_subset)
  have on_second := regular_second F (smooth.mono second_subset)
    (continuous.mono (closure_mono second_subset)) (integrable.mono_set second_subset)
  have both_subset : first.Ω ∪ second.Ω ⊆ device.Ω := Set.union_subset first_subset second_subset
  have pieces : device.Ω = (first.Ω ∪ second.Ω) ∪ (device.Ω \ (first.Ω ∪ second.Ω)) :=
    (Set.union_sdiff_cancel both_subset).symm
  have measurable_interface : MeasurableSet (device.Ω \ (first.Ω ∪ second.Ω)) :=
    device.open_Ω.measurableSet.diff (first.open_Ω.union second.open_Ω).measurableSet
  have whole : ∫ x in device.Ω, div F x =
      (∫ x in first.Ω, div F x) + ∫ x in second.Ω, div F x := by
    conv_lhs => rw [pieces]
    rw [setIntegral_union Set.disjoint_sdiff_right measurable_interface
        (integrable.mono_set both_subset) (integrable.mono_set Set.sdiff_subset),
      setIntegral_measure_zero _ interface_null, add_zero]
    exact setIntegral_union apart second.open_Ω.measurableSet (integrable.mono_set first_subset)
      (integrable.mono_set second_subset)
  rw [whole, on_first, on_second, cancels F continuous]

/-- **A shared interface cancels.** Let the areas of two pieces be `outer₁ + shared` and
`outer₂ + shared`, with opposite normals on the shared part, and let the whole have the area
`outer₁ + outer₂` with the normal of the piece it bounds. Then the boundary integrals of the
pieces add up to that of the whole. -/
theorem integral_boundary_glue {outer₁ outer₂ shared : Measure ℝ³} {n₁ n₂ n F : ℝ³ → ℝ³}
    (opposite : n₂ =ᵐ[shared] fun x => -n₁ x) (agrees₁ : n =ᵐ[outer₁] n₁)
    (agrees₂ : n =ᵐ[outer₂] n₂)
    (integrable_outer₁ : Integrable (fun x => ⟪F x, n₁ x⟫) outer₁)
    (integrable_shared : Integrable (fun x => ⟪F x, n₁ x⟫) shared)
    (integrable_outer₂ : Integrable (fun x => ⟪F x, n₂ x⟫) outer₂) :
    (∫ x, ⟪F x, n₁ x⟫ ∂(outer₁ + shared)) + ∫ x, ⟪F x, n₂ x⟫ ∂(outer₂ + shared) =
      ∫ x, ⟪F x, n x⟫ ∂(outer₁ + outer₂) := by
  have flipped : (fun x => ⟪F x, n₂ x⟫) =ᵐ[shared] fun x => -⟪F x, n₁ x⟫ :=
    opposite.mono fun x at_x => by
      change ⟪F x, n₂ x⟫ = -⟪F x, n₁ x⟫
      rw [at_x, inner_neg_right]
  have integrable_shared₂ : Integrable (fun x => ⟪F x, n₂ x⟫) shared :=
    integrable_shared.neg.congr flipped.symm
  have same₁ : (fun x => ⟪F x, n x⟫) =ᵐ[outer₁] fun x => ⟪F x, n₁ x⟫ :=
    agrees₁.mono fun x at_x => by
      change ⟪F x, n x⟫ = ⟪F x, n₁ x⟫
      rw [at_x]
  have same₂ : (fun x => ⟪F x, n x⟫) =ᵐ[outer₂] fun x => ⟪F x, n₂ x⟫ :=
    agrees₂.mono fun x at_x => by
      change ⟪F x, n x⟫ = ⟪F x, n₂ x⟫
      rw [at_x]
  rw [integral_add_measure integrable_outer₁ integrable_shared,
    integral_add_measure integrable_outer₂ integrable_shared₂,
    integral_add_measure (integrable_outer₁.congr same₁.symm) (integrable_outer₂.congr same₂.symm),
    integral_congr_ae flipped, integral_neg, integral_congr_ae same₁, integral_congr_ae same₂]
  ring

end Device

end MicroSimulator
