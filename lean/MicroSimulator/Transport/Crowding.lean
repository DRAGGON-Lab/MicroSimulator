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
fraction (`crowdedDiffusivity`). So the factor is always a share, between that of the cells which
hinder most and one (`crowdedDiffusivity_mem_Icc`), and it changes little where what fills the site
does (`abs_crowdedDiffusivity_sub_le`).

## Across a face

The factor belongs to a site, and a face lies between two. From the center of one site to the face
the solute crosses half a spacing at `g_a`, and from there half a spacing at `g_b`. What leaves the
one half enters the other, and that sets the concentration at the face between them. The flux is
then that of a whole spacing at the harmonic mean `2 g_a g_b / (g_a + g_b)` (`faceShare_series`). It
is the same from either side, so diffusion still conserves the solute, and a site that nothing
passes closes its faces. The mean lies between the two shares, so it is as near to the share of the
model at the face as those of the sites are, `abs_faceShare_sub_le`.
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

/-- A particle that a solute enters more easily hinders it less. -/
theorem hindrance_anti {d d' : ℝ} (d_nonneg : 0 ≤ d) (le : d ≤ d') :
    hindrance d' ≤ hindrance d := by
  unfold hindrance
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- A particle in which a solute is no faster than in the medium does not speed it up. -/
theorem hindrance_nonneg {d : ℝ} (d_mem : d ∈ Set.Icc 0 1) : 0 ≤ hindrance d :=
  div_nonneg (by linarith [d_mem.2]) (by linarith [d_mem.1])

/-- **Cells leave a site at least the share of its diffusivity that the least of them has**, and at
most all of it, however many there are. -/
theorem crowdedDiffusivity_mem_Icc {κ : Type*} (cells : Finset κ) {d φ : κ → ℝ} {least : ℝ}
    (least_mem : least ∈ Set.Icc 0 1) (d_mem : ∀ k ∈ cells, d k ∈ Set.Icc least 1)
    (φ_nonneg : ∀ k ∈ cells, 0 ≤ φ k) :
    crowdedDiffusivity (∑ k ∈ cells, hindrance (d k) * φ k) (∑ k ∈ cells, φ k) ∈
      Set.Icc least 1 := by
  have whole : (0 : ℝ) < max (∑ k ∈ cells, φ k) 1 := lt_max_of_lt_right one_pos
  have hinders : 0 ≤ hindrance least := hindrance_nonneg least_mem
  have filled_nonneg : 0 ≤ (∑ k ∈ cells, hindrance (d k) * φ k) / max (∑ k ∈ cells, φ k) 1 :=
    div_nonneg (Finset.sum_nonneg fun k hk => mul_nonneg
      (hindrance_nonneg ⟨least_mem.1.trans (d_mem k hk).1, (d_mem k hk).2⟩) (φ_nonneg k hk))
        whole.le
  have filled_le :
      (∑ k ∈ cells, hindrance (d k) * φ k) / max (∑ k ∈ cells, φ k) 1 ≤ hindrance least := by
    refine (div_le_iff₀ whole).mpr ?_
    calc ∑ k ∈ cells, hindrance (d k) * φ k
        ≤ ∑ k ∈ cells, hindrance least * φ k := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hindrance_anti least_mem.1 (d_mem k hk).1) (φ_nonneg k hk)
      _ = hindrance least * ∑ k ∈ cells, φ k := by rw [Finset.mul_sum]
      _ ≤ hindrance least * max (∑ k ∈ cells, φ k) 1 := by gcongr; exact le_max_left _ _
  exact ⟨(relativeDiffusivity_full least_mem.1).symm.trans_le
      (relativeDiffusivity_anti filled_nonneg filled_le),
    (relativeDiffusivity_anti le_rfl filled_nonneg).trans_eq relativeDiffusivity_zero⟩

/-- A little more crowding slows diffusion a little. -/
theorem abs_relativeDiffusivity_sub_le {S T : ℝ} (S_nonneg : 0 ≤ S) (T_nonneg : 0 ≤ T) :
    |relativeDiffusivity S - relativeDiffusivity T| ≤ 3 * |S - T| := by
  have split : relativeDiffusivity S - relativeDiffusivity T =
      3 * (T - S) / ((1 + S) * (1 + T)) := by
    unfold relativeDiffusivity
    have : 1 + S ≠ 0 := by positivity
    have : 1 + T ≠ 0 := by positivity
    field_simp
    ring
  have one_le : 1 ≤ (1 + S) * (1 + T) := by nlinarith [mul_nonneg S_nonneg T_nonneg]
  rw [split, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (one_pos.trans_le one_le), abs_sub_comm]
  exact div_le_self (by positivity) one_le

/-- **The share that a site keeps changes little where what fills it does.** -/
theorem abs_crowdedDiffusivity_sub_le {S S' φ φ' : ℝ} (S_nonneg : 0 ≤ S) (S'_nonneg : 0 ≤ S')
    (S'_le : S' ≤ φ') :
    |crowdedDiffusivity S φ - crowdedDiffusivity S' φ'| ≤ 3 * (|S - S'| + |φ - φ'|) := by
  unfold crowdedDiffusivity
  have one_le : 1 ≤ max φ 1 := le_max_right _ _
  have one_le' : 1 ≤ max φ' 1 := le_max_right _ _
  have pos := one_pos.trans_le one_le
  have pos' := one_pos.trans_le one_le'
  refine (abs_relativeDiffusivity_sub_le (div_nonneg S_nonneg pos.le)
    (div_nonneg S'_nonneg pos'.le)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have split : S / max φ 1 - S' / max φ' 1 =
      (S - S') / max φ 1 + S' / max φ' 1 * ((max φ' 1 - max φ 1) / max φ 1) := by
    field_simp
    ring
  have share : |S' / max φ' 1| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg S'_nonneg pos'.le)]
    exact (div_le_one pos').mpr (S'_le.trans (le_max_left _ _))
  have less (a : ℝ) : |a / max φ 1| ≤ |a| := by
    rw [abs_div, abs_of_pos pos]
    exact div_le_self (abs_nonneg _) one_le
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add (less _) ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) share).trans ((less _).trans ?_)
  rw [abs_sub_comm φ φ']
  exact abs_max_sub_max_le_abs _ _ _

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

/-- **A face keeps a share between two bounds** if its sites do. -/
theorem faceShare_mem_Icc {least a b : ℝ} (least_nonneg : 0 ≤ least) (a_mem : a ∈ Set.Icc least 1)
    (b_mem : b ∈ Set.Icc least 1) : faceShare a b ∈ Set.Icc least 1 := by
  obtain ⟨a_ge, a_le⟩ := a_mem
  obtain ⟨b_ge, b_le⟩ := b_mem
  unfold faceShare
  split_ifs with positive
  · refine ⟨(le_div_iff₀ positive).mpr ?_, (div_le_one positive).mpr ?_⟩ <;> nlinarith
  · exact ⟨by linarith, zero_le_one⟩

/-- A face between two sites alike keeps what they do. -/
theorem faceShare_self {a : K} (a_nonneg : 0 ≤ a) : faceShare a a = a := by
  unfold faceShare
  split_ifs with positive
  · have : a ≠ 0 := fun zero => by simp [zero] at positive
    field_simp
    ring
  · linarith

/-- **The share of a face is as near** to any other as those of its two sites are. -/
theorem abs_faceShare_sub_le {a b s δ : K} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b)
    (a_near : |a - s| ≤ δ) (b_near : |b - s| ≤ δ) : |faceShare a b - s| ≤ δ := by
  rw [abs_le] at a_near b_near ⊢
  unfold faceShare
  split_ifs with positive
  · constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ positive]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : -δ + s ≤ b) a_nonneg,
        mul_le_mul_of_nonneg_right (by linarith : -δ + s ≤ a) b_nonneg]
    · rw [sub_le_iff_le_add, div_le_iff₀ positive]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : b ≤ δ + s) a_nonneg,
        mul_le_mul_of_nonneg_right (by linarith : a ≤ δ + s) b_nonneg]
  · constructor <;> linarith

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
