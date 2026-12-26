module

public import MicroSimulator.Example /- Example -/
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Diffusion through a crowd

A solute that diffuses through a biofilm goes around the cells and slowly through the matrix, so on
the scale of many particles it spreads more slowly than in water.

## What fills the space

Maxwell (1873) worked out how a dilute suspension of spheres conducts. Let the solute diffuse inside
a particle `d` times as fast as in the medium, where `d = 0` is a particle that nothing enters, and
let the particles fill the share `φ` of the space. The whole then diffuses

  `g = (1 - 2 S) / (1 + S)`, with `S = β φ` and `β = (1 - d) / (2 + d)`,

times as fast as the medium (`relativeDiffusivity`). Where there are particles of several kinds, `S`
is the sum over them. A share of nothing leaves the medium as it is, and particles that fill all of
the space give their own diffusivity (`relativeDiffusivity_full`). For particles that nothing
enters, `g = (1 - φ) / (1 + φ / 2)`.

Cells that overlap, or whose volume is spread over nearby sites, can put more volume on a site than
the site has. They then fill it in proportion to their volumes, which divides `S` by the volume
fraction (`crowdedDiffusivity`). So the factor is always a share, between zero and one
(`crowdedDiffusivity_mem_Icc`).

## Across a face

The factor belongs to a site, and a face lies between two. From the center of one site to the face
the solute crosses half a spacing at `g_a`, and from there half a spacing at `g_b`. What leaves the
one half enters the other, and that sets the concentration at the face between them. The flux is
then that of a whole spacing at the harmonic mean `2 g_a g_b / (g_a + g_b)` (`faceShare_series`). It
is the same from either side, so diffusion still conserves the solute, and a site that nothing
passes closes its faces.
-/

@[expose] public section

namespace MicroSimulator

section Definitions

variable {K : Type*} [One K] [NatCast K] [Add K] [Sub K] [Mul K] [Div K]

/-- **How much a particle hinders**, `β = (1 - d) / (2 + d)`, for a solute that diffuses inside it
`d` times as fast as in the medium. -/
def hindrance (d : K) : K := (1 - d) / (2 + d)

/-- **The diffusivity of a crowded medium** over that of the medium, `(1 - 2 S) / (1 + S)`. -/
def relativeDiffusivity (S : K) : K := (1 - 2 * S) / (1 + S)

/-- **The share of the diffusivity that a site keeps**, for the sum `S` of the hindrances of the
cells in it times their volume fractions, and the sum `φ` of those fractions. -/
def crowdedDiffusivity [Max K] (S φ : K) : K := relativeDiffusivity (S / max φ 1)

/-- **The share of the diffusivity that a face keeps** between two sites, their harmonic mean. -/
def faceShare [Zero K] [LT K] [DecidableLT K] (a b : K) : K :=
  if 0 < a + b then 2 * a * b / (a + b) else 0

end Definitions

/-- An empty medium is as it is. -/
theorem relativeDiffusivity_zero : relativeDiffusivity (0 : ℝ) = 1 := by
  simp [relativeDiffusivity]

/-- **Particles that fill the space give their own diffusivity.** -/
theorem relativeDiffusivity_full {d : ℝ} (d_nonneg : 0 ≤ d) :
    relativeDiffusivity (hindrance d) = d := by
  unfold relativeDiffusivity hindrance
  have : 2 + d ≠ 0 := by positivity
  have whole : 1 + (1 - d) / (2 + d) ≠ 0 := by
    rw [show 1 + (1 - d) / (2 + d) = 3 / (2 + d) by field_simp; ring]
    positivity
  field_simp
  ring

/-- **For particles that nothing enters** the factor is `(1 - φ) / (1 + φ / 2)`. -/
theorem relativeDiffusivity_solid (φ : ℝ) :
    relativeDiffusivity (hindrance 0 * φ) = (1 - φ) / (1 + φ / 2) := by
  unfold relativeDiffusivity hindrance
  congr 1 <;> ring

/-- **More crowding means slower diffusion.** -/
theorem relativeDiffusivity_anti {S T : ℝ} (S_nonneg : 0 ≤ S) (less : S ≤ T) :
    relativeDiffusivity T ≤ relativeDiffusivity S := by
  unfold relativeDiffusivity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The factor is a share, as long as no more than all of the space is filled. -/
theorem relativeDiffusivity_mem_Icc {S : ℝ} (S_nonneg : 0 ≤ S) (S_le : S ≤ 1 / 2) :
    relativeDiffusivity S ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  have := relativeDiffusivity_anti le_rfl S_nonneg
  rwa [relativeDiffusivity_zero] at this

/-- **Cells leave a site a share of its diffusivity**, however many there are. -/
theorem crowdedDiffusivity_mem_Icc {κ : Type*} (cells : Finset κ) {d φ : κ → ℝ}
    (d_mem : ∀ k ∈ cells, d k ∈ Set.Icc 0 1) (φ_nonneg : ∀ k ∈ cells, 0 ≤ φ k) :
    crowdedDiffusivity (∑ k ∈ cells, hindrance (d k) * φ k) (∑ k ∈ cells, φ k) ∈ Set.Icc 0 1 := by
  have bounds : ∀ k ∈ cells, 0 ≤ hindrance (d k) ∧ hindrance (d k) ≤ 1 / 2 := fun k hk => by
    obtain ⟨low, high⟩ := d_mem k hk
    unfold hindrance
    exact ⟨div_nonneg (by linarith) (by linarith), by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩
  have whole : (0 : ℝ) < max (∑ k ∈ cells, φ k) 1 := lt_max_of_lt_right one_pos
  refine relativeDiffusivity_mem_Icc
    (div_nonneg (Finset.sum_nonneg fun k hk => mul_nonneg (bounds k hk).1 (φ_nonneg k hk))
      whole.le) ((div_le_iff₀ whole).mpr ?_)
  calc ∑ k ∈ cells, hindrance (d k) * φ k
      ≤ ∑ k ∈ cells, 1 / 2 * φ k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (bounds k hk).2 (φ_nonneg k hk)
    _ = 1 / 2 * ∑ k ∈ cells, φ k := by rw [Finset.mul_sum]
    _ ≤ 1 / 2 * max (∑ k ∈ cells, φ k) 1 := by gcongr; exact le_max_left _ _

section Faces

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- A face keeps the same share from either side. -/
theorem faceShare_comm (a b : K) : faceShare a b = faceShare b a := by
  unfold faceShare
  rw [add_comm a b, mul_right_comm]

/-- A face keeps no less than nothing. -/
theorem faceShare_nonneg {a b : K} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) : 0 ≤ faceShare a b := by
  unfold faceShare
  split_ifs <;> positivity

/-- A face between two sites alike keeps what they do. -/
theorem faceShare_self {a : K} (a_nonneg : 0 ≤ a) : faceShare a a = a := by
  unfold faceShare
  split_ifs with positive
  · have : a ≠ 0 := fun zero => by simp [zero] at positive
    field_simp
    ring
  · linarith

end Faces

/-- **Two half spacings in series.** Let `c` be the concentration at the face, where what comes
through the half at `a` goes on through the half at `b`. The flux is that of the whole spacing `h`
at the share of the face. -/
theorem faceShare_series {D a b h c cₐ c_b : ℝ} (a_pos : 0 < a) (b_pos : 0 < b) (h_pos : 0 < h)
    (through : a * (c - cₐ) = b * (c_b - c)) :
    D * a * (c - cₐ) / (h / 2) = D * faceShare a b * (c_b - cₐ) / h := by
  have both : 0 < a + b := by positivity
  rw [faceShare, ite_eq_left both]
  field_simp
  linear_combination D * through

/-- **The worked examples of a crowded site.** Each names the cells in it by how fast a solute
diffuses inside them and by the share of the site that they fill. -/
def crowdingExamples : List Example :=
  let site (name : String) (cells : List (ℚ × ℚ)) : Example :=
    let S := (cells.map fun c => hindrance (c.1 : Rounded) * (c.2 : Rounded)).sum
    let φ := (cells.map fun c => (c.2 : Rounded)).sum
    { name := name, shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
      inputs := [("diffusivity inside", .list (cells.map Prod.fst)),
        ("volume fraction", .list (cells.map Prod.snd))]
      answers := [("share", .ofNumber (crowdedDiffusivity S φ))] }
  [site "a site with one cell that nothing enters" [(0, 3 / 8)],
    site "cells in their matrix" [(0, 1 / 4), (1 / 4, 1 / 2), (1, 1 / 8)],
    site "a site full of matrix" [(1 / 4, 1 / 2), (1 / 4, 3 / 4)],
    site "more cells than the site holds" [(0, 3 / 4), (1 / 2, 5 / 8), (1, 1 / 4)]]

end MicroSimulator
