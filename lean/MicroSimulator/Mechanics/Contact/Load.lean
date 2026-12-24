module

public import MicroSimulator.Growth.YieldingLength /- yieldRate, yieldDelay -/
public import MicroSimulator.Mechanics.Contact.PairForce /- the force between rods -/
public import MicroSimulator.Mechanics.Contact.Rows /- contactLever -/
public import MicroSimulator.Mechanics.Contact.WallForce /- the force of walls -/

/-!
# The load along a cell

A contact presses on a cell along its axis with its force times its *lever*, the share of the
cell's elongation that closes the contact (`Rows`). The sum over the contacts is the axial load,
which slows the cell's growth and shortens it. This module proves that the load of contacts that
push has no jump, for cells of any length down to that of a sphere.

The lever is proportional to how far the contact's normal lies along the axis. A contact of force
`N` therefore gives the load that the lever gives for the part of the force along the axis
(`mul_contactLever`), and that part needs no direction where the force is zero. The load of a
contact is `contactLoad`, for the force `F` it exerts on the cell at the place `s`.

What remains is a formula in steady quantities. The length divides only as `max l short`, which is
never below `short`, and the lever of a sphere enters with a weight that is one at the length zero.
So the load is steady wherever the force and its place are: between two cells
(`PairLaw.isSteady_load`), at a wall (`isSteady_endsLoad`), and at an obstacle
(`Obstacle.isSteady_load`).

The load says how fast the compression of a cell changes, and that rate has no jump either
(`IsSteady.yieldRate`). It divides by the delay, which is never below that of the width of the cell.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The load of a contact** on a cell of axis `p` and length `l`, whose force on the cell at the
place `s` of its centerline is `F`. -/
noncomputable def contactLoad (short : ℝ) (p F : E) (s l : ℝ) : ℝ :=
  contactLever (-⟪p, F⟫) s l short

/-- **A lever is proportional to the part of the normal along the axis.** -/
theorem mul_contactLever {N a s l short : ℝ} (N_nonneg : 0 ≤ N) :
    N * contactLever a s l short = contactLever (N * a) s l short := by
  unfold contactLever
  have press : N * max 0 (s * a) = max 0 (s * (N * a)) := by
    rw [mul_max_of_nonneg _ _ N_nonneg, mul_zero]
    ring_nf
  have half : N * max (a / 2) (-(a / 2)) = max (N * a / 2) (-(N * a / 2)) := by
    rw [mul_max_of_nonneg _ _ N_nonneg]
    ring_nf
  rw [← press, ← half]
  ring

/-- **The load of a contact is its force times its lever**, for a force of size `N` against the
normal `m` out of the cell. -/
theorem contactLoad_eq {short N s l : ℝ} (p m : E) (N_nonneg : 0 ≤ N) :
    contactLoad short p (-(N • m)) s l = N * contactLever ⟪p, m⟫ s l short := by
  rw [mul_contactLever N_nonneg, contactLoad, inner_neg_right, neg_neg, inner_smul_right]

/-- **The load of a steady force at a steady place is steady**, down to the length zero. -/
theorem IsSteady.contactLoad {X : Type*} [PseudoMetricSpace X] {S : Set X} {p F : X → E}
    {s l : X → ℝ} {short : ℝ} (short_pos : 0 < short) (steady_p : IsSteady S p)
    (steady_F : IsSteady S F) (steady_s : IsSteady S s) (steady_l : IsSteady S l) :
    IsSteady S fun x => MicroSimulator.contactLoad short (p x) (F x) (s x) (l x) := by
  have along := (steady_p.inner steady_F).neg
  have half := along.mul (IsSteady.const (2 : ℝ)⁻¹)
  unfold MicroSimulator.contactLoad contactLever
  simp only [div_eq_mul_inv]
  exact (((IsSteady.const 0).max (steady_s.mul along)).mul
    ((steady_l.max (.const short)).inv short_pos fun _ _ => le_max_right _ _)).add
      (((IsSteady.const 1).sub ((IsSteady.const 1).min (steady_l.mul (.const _)))).mul
        (half.max half.neg))

/-! ## Between two cells -/

namespace PairLaw

variable (law : PairLaw) (short : ℝ) (q : RodPlace E × RodPlace E)

/-- The load that a contact with the second cell puts on the first. -/
noncomputable def firstLoad : ℝ :=
  contactLoad short q.1.2.1 (-law.contactForce q (-1)) (law.firstPlace q (-1)) q.1.2.2 +
    contactLoad short q.1.2.1 (-law.contactForce q 1) (law.firstPlace q 1) q.1.2.2

/-- The load that a contact with the first cell puts on the second. -/
noncomputable def secondLoad : ℝ :=
  contactLoad short q.2.2.1 (law.contactForce q (-1)) (law.secondPlace q (-1)) q.2.2.2 +
    contactLoad short q.2.2.1 (law.contactForce q 1) (law.secondPlace q 1) q.2.2.2

variable {short} in
/-- **The loads that two cells put on each other have no jump.** -/
theorem isSteady_load (short_pos : 0 < short) (R : ℝ) :
    IsSteady (pairsWithin E R) (fun q => law.firstLoad short q) ∧
      IsSteady (pairsWithin E R) fun q => law.secondLoad short q := by
  have whole {l : RodPlace E × RodPlace E → ℝ}
      (half : IsSteady (pairsWithin E R) fun q => l q / 2) : IsSteady (pairsWithin E R) l := by
    simpa only [div_mul_cancel₀ _ (two_ne_zero' ℝ)] using half.mul (.const 2)
  have first (side : ℝ) := IsSteady.contactLoad short_pos (isSteady_firstAxis E R)
    (law.isSteady_contactForce E R side).neg (law.isSteady_firstPlace E R side)
    (whole (isSteady_firstHalf E R))
  have second (side : ℝ) := IsSteady.contactLoad short_pos (isSteady_secondAxis E R)
    (law.isSteady_contactForce E R side) (law.isSteady_secondPlace E R side)
    (whole (isSteady_secondHalf E R))
  exact ⟨(first _).add (first _), (second _).add (second _)⟩

end PairLaw

/-! ## The rate of compression -/

/-- **The rate at which a load shortens a cell has no jump**, where the load `F`, the drag `ζ` along
the axis, the length `l`, and the compression `C` have none, and the drag is never below a positive
number. The full length of the cell is `l + 2r`. -/
theorem IsSteady.yieldRate {X : Type*} [PseudoMetricSpace X] {S : Set X} {l C F ζ : X → ℝ}
    {K r least : ℝ} (K_pos : 0 < K) (r_pos : 0 < r) (least_pos : 0 < least)
    (steady_l : IsSteady S l) (steady_C : IsSteady S C) (steady_F : IsSteady S F)
    (steady_ζ : IsSteady S ζ) (l_nonneg : ∀ x ∈ S, 0 ≤ l x) (least_le : ∀ x ∈ S, least ≤ ζ x) :
    IsSteady S fun x =>
      MicroSimulator.yieldRate (l x) (C x) (F x) K (yieldDelay (ζ x) (l x + 2 * r) K) := by
  have delay : IsSteady S fun x => ζ x * (l x + 2 * r) * (12 * K)⁻¹ :=
    (steady_ζ.mul (steady_l.add (.const _))).mul (.const _)
  have above : ∀ x ∈ S, least * (2 * r) * (12 * K)⁻¹ ≤ ζ x * (l x + 2 * r) * (12 * K)⁻¹ := by
    intro x x_mem
    have := l_nonneg x x_mem
    have := least_le x x_mem
    have : 0 < ζ x := by linarith
    gcongr
    linarith
  have pressed : IsSteady S fun x => l x * F x * K⁻¹ - C x :=
    ((steady_l.mul steady_F).mul (.const _)).sub steady_C
  exact pressed.mul (delay.inv (by positivity) above)

/-! ## At walls and obstacles -/

omit [InnerProductSpace ℝ E] in
/-- A rod's length is steady. -/
theorem isSteady_length (R : ℝ) : IsSteady (rodsWithin E R) fun x => x.2.2 := by
  simpa only [div_mul_cancel₀ _ (two_ne_zero' ℝ)] using (isSteady_half E R).mul (.const 2)

/-- The load on a rod that a wall pushes at both ends. -/
noncomputable def endsLoad (short : ℝ) (push : E → E) (x : RodPlace E) : ℝ :=
  contactLoad short x.2.1 (push (rodPoint x (-(x.2.2 / 2)))) (-(x.2.2 / 2)) x.2.2 +
    contactLoad short x.2.1 (push (rodPoint x (x.2.2 / 2))) (x.2.2 / 2) x.2.2

/-- **The load of a wall has no jump**, where its push on a point has none. -/
theorem isSteady_endsLoad {short : ℝ} (short_pos : 0 < short) {push : E → E}
    (steady_push : ∀ B, IsSteady {p : E | ‖p‖ ≤ B} push) (R : ℝ) :
    IsSteady (rodsWithin E R) (endsLoad short push) := by
  have half := isSteady_half E R
  exact (IsSteady.contactLoad short_pos (isSteady_axis E R)
    (IsSteady.comp steady_push half.neg.rodPoint) half.neg (isSteady_length R)).add
      (IsSteady.contactLoad short_pos (isSteady_axis E R)
        (IsSteady.comp steady_push half.rodPoint) half (isSteady_length R))

/-- The load that an obstacle puts on a rod. -/
noncomputable def Obstacle.load [CompleteSpace E] (wall : Obstacle E) (short : ℝ)
    (x : RodPlace E) : ℝ :=
  endsLoad short wall.push x +
    contactLoad short x.2.1 (wall.betweenPush x) (wall.between x) x.2.2

/-- **The load of an obstacle has no jump.** -/
theorem Obstacle.isSteady_load [CompleteSpace E] (wall : Obstacle E) {short : ℝ}
    (short_pos : 0 < short) (R : ℝ) : IsSteady (rodsWithin E R) (wall.load short) :=
  (isSteady_endsLoad short_pos wall.isSteady_push R).add
    (IsSteady.contactLoad short_pos (isSteady_axis E R) (wall.isSteady_betweenPush R)
      (wall.isSteady_between R) (isSteady_length R))

end MicroSimulator
