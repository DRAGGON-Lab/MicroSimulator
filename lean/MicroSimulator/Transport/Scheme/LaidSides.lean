module

public import MicroSimulator.Transport.Scheme.Laid /- IsLaid, sideLoss -/

/-!
# The grid of given sides

`Laid` says when a transport grid is that of a region, by what lies behind the sides of its sites.
This module goes the other way. From what lies behind the sides, the diffusivity and the outward
velocity of each, and the loss of each site it makes the grid, `TransportGrid.exists_isLaid`. What
two sites exchange is a sum over the sides that they share. It is the same from both, if each side
is seen from both with one diffusivity and with opposite velocities.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.TransportGrid

variable {ι σ : Type*} [Fintype ι]

open Classical in
/-- **There is a transport grid with given sides**, if the sites on both sides of each agree on it
and nothing flows through a wall. -/
theorem exists_isLaid {behind : ι → Direction → Behind ι σ} {D w : ι → Direction → ℝ}
    {h : Fin 3 → ℝ} {lam : ι → ℝ} (D_nonneg : ∀ i d, 0 ≤ D i d) (h_pos : ∀ a, 0 < h a)
    (once : ∀ i j d d', behind i d = .site j → behind i d' = .site j → d = d')
    (back : ∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i)
    (same : ∀ i j d, behind i d = .site j → D j (d.1, !d.2) = D i d)
    (opposite : ∀ i j d, behind i d = .site j → w j (d.1, !d.2) = -w i d)
    (still : ∀ i d, behind i d = .wall → w i d = 0) (lam_nonneg : ∀ i, 0 ≤ lam i) :
    ∃ grid : TransportGrid ι, IsLaid grid behind D h w lam := by
  let turn : Direction ≃ Direction :=
    ⟨fun d => (d.1, !d.2), fun d => (d.1, !d.2), fun d => by simp, fun d => by simp⟩
  -- a sum over the sides that two sites share, seen from the other
  have turned (f : ι → Direction → ℝ) (i j : ι) :
      ∑ d, (if behind j d = .site i then f j d else 0) =
        ∑ d, if behind i d = .site j then f j (d.1, !d.2) else 0 := by
    refine (Fintype.sum_equiv turn _ _ fun d => ?_).symm
    have both : behind i d = .site j ↔ behind j (d.1, !d.2) = .site i :=
      ⟨back i j d, fun there => by simpa using back j i _ there⟩
    simp only [turn, Equiv.coe_fn_mk, both]
  refine ⟨{
    k := fun i j => ∑ d, if behind i d = .site j then D i d / h d.1 ^ 2 else 0
    u := fun i j => ∑ d, if behind i d = .site j then w i d / h d.1 else 0
    lam := fun i => lam i + ∑ d, sideLoss (D i) h (w i) (behind i) d
    k_symm := fun i j => ?_
    k_nonneg := fun i j => Finset.sum_nonneg fun d _ => ?_
    u_antisymm := fun i j => ?_
    lam_nonneg := fun i => add_nonneg (lam_nonneg i) (Finset.sum_nonneg fun d _ => ?_) },
    { D_nonneg := D_nonneg
      h_pos := h_pos
      once := once
      back := back
      k_eq := fun i j => rfl
      u_eq := fun i j => rfl
      lam_eq := fun i => rfl
      still := still }⟩
  · refine Eq.trans ?_ (turned (fun i d => D i d / h d.1 ^ 2) i j).symm
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with there
    exacts [by rw [same i j d there], rfl]
  · split_ifs
    exacts [div_nonneg (D_nonneg i d) (sq_nonneg _), le_rfl]
  · refine Eq.trans ?_ (congrArg Neg.neg (turned (fun i d => w i d / h d.1) i j)).symm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with there
    · rw [opposite i j d there]
      ring
    · rw [neg_zero]
  · have := h_pos d.1
    unfold sideLoss
    split
    · exact add_nonneg (div_nonneg (D_nonneg i d) (sq_nonneg _))
        (div_nonneg (le_max_right _ _) this.le)
    · exact le_rfl

end MicroSimulator.TransportGrid
