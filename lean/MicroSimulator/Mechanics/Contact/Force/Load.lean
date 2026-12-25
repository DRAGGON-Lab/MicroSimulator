module

public import MicroSimulator.Growth.YieldingLength /- yieldRate, yieldDelay -/
public import MicroSimulator.Mechanics.Contact.Force.PairForce /- the force between rods -/
public import MicroSimulator.Mechanics.Contact.Problem.Rows /- contactLever -/
public import MicroSimulator.Mechanics.Contact.Force.WallForce /- the force of walls -/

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

A contact that pulls takes the same share of its force off the load that a push would add, so the
load of a pair counts what its contacts push with less what they pull with. What is left on a cell
after all its contacts is never below zero: a pull relieves a cell that is pressed and stretches
none (`Contacts.on`).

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
    {s l short : X → ℝ} {least : ℝ} (least_pos : 0 < least) (steady_short : IsSteady S short)
    (least_le : ∀ x ∈ S, least ≤ short x) (steady_p : IsSteady S p) (steady_F : IsSteady S F)
    (steady_s : IsSteady S s) (steady_l : IsSteady S l) :
    IsSteady S fun x => MicroSimulator.contactLoad (short x) (p x) (F x) (s x) (l x) := by
  have along := (steady_p.inner steady_F).neg
  have half := along.mul (IsSteady.const (2 : ℝ)⁻¹)
  unfold MicroSimulator.contactLoad contactLever
  simp only [div_eq_mul_inv]
  exact (((IsSteady.const 0).max (steady_s.mul along)).mul
    ((steady_l.max steady_short).inv least_pos
      fun x x_mem => (least_le x x_mem).trans (le_max_right _ _))).add
      (((IsSteady.const 1).sub ((IsSteady.const 1).min (steady_l.mul
        (steady_short.inv least_pos least_le)))).mul (half.max half.neg))

/-- **The length below which a cell bears load as a sphere does**, a tenth of its radius. -/
noncomputable def shortLength (r : ℝ) : ℝ := r / 10

omit [InnerProductSpace ℝ E] in
/-- That length is steady, and at least a tenth of the thinnest radius. -/
theorem isSteady_shortLength {thin : ℝ} (thin_pos : 0 < thin) {thick R : ℝ} :
    IsSteady (rodsWithin E thin thick R) (fun x => shortLength x.2.2.2) ∧
      ∀ x ∈ rodsWithin E thin thick R, thin / 10 ≤ shortLength x.2.2.2 := by
  refine ⟨?_, fun x within => div_le_div_of_nonneg_right within.2.2.2.1 (by norm_num)⟩
  simpa only [shortLength, div_eq_mul_inv] using (isSteady_radius thin_pos).mul (.const _)

/-! ## Between two cells -/

namespace PairLaw

variable (law : PairLaw) (q : RodPlace E × RodPlace E)

/-- The load that a contact with the second cell puts on the first: that of its push, less that of a
push as hard as its pull. -/
noncomputable def firstContactLoad (side : ℝ) : ℝ :=
  contactLoad (shortLength q.1.2.2.2) q.1.2.1 (-law.pushForce q side)
      (law.firstPlace q side) q.1.2.2.1 -
    contactLoad (shortLength q.1.2.2.2) q.1.2.1 (-law.pullForce q side)
      (law.firstPlace q side) q.1.2.2.1

/-- The load that a contact with the first cell puts on the second. -/
noncomputable def secondContactLoad (side : ℝ) : ℝ :=
  contactLoad (shortLength q.2.2.2.2) q.2.2.1 (law.pushForce q side)
      (law.secondPlace q side) q.2.2.2.1 -
    contactLoad (shortLength q.2.2.2.2) q.2.2.1 (law.pullForce q side)
      (law.secondPlace q side) q.2.2.2.1

/-- The load that the second cell puts on the first. -/
noncomputable def firstLoad : ℝ :=
  law.firstContactLoad q (-1) + law.firstContactLoad q 1

/-- The load that the first cell puts on the second. -/
noncomputable def secondLoad : ℝ :=
  law.secondContactLoad q (-1) + law.secondContactLoad q 1

/-- **The loads that two cells put on each other have no jump.** -/
theorem isSteady_load {thin : ℝ} (thin_pos : 0 < thin) {thick R : ℝ} :
    IsSteady (pairsWithin E thin thick R) (fun q => law.firstLoad q) ∧
      IsSteady (pairsWithin E thin thick R) fun q => law.secondLoad q := by
  have ⟨short, short_le⟩ :=
    isSteady_shortLength (E := E) (thick := thick) (R := R) thin_pos
  have tenth_pos : 0 < thin / 10 := by positivity
  have first (side : ℝ) :
      IsSteady (pairsWithin E thin thick R) fun q => law.firstContactLoad q side := by
    have part {F : RodPlace E × RodPlace E → E}
        (steady : IsSteady (pairsWithin E thin thick R) F) :=
      IsSteady.contactLoad tenth_pos short.first (fun q within => short_le _ within.1)
        isSteady_axis.first steady.neg (law.isSteady_firstPlace side) isSteady_length.first
    have parts := law.isSteady_parts (E := E) (thick := thick) (R := R) thin_pos side
    exact (part parts.1).sub (part parts.2)
  have second (side : ℝ) :
      IsSteady (pairsWithin E thin thick R) fun q => law.secondContactLoad q side := by
    have part {F : RodPlace E × RodPlace E → E}
        (steady : IsSteady (pairsWithin E thin thick R) F) :=
      IsSteady.contactLoad tenth_pos short.second (fun q within => short_le _ within.2)
        isSteady_axis.second steady (law.isSteady_secondPlace side) isSteady_length.second
    have parts := law.isSteady_parts (E := E) (thick := thick) (R := R) thin_pos side
    exact (part parts.1).sub (part parts.2)
  exact ⟨(first _).add (first _), (second _).add (second _)⟩

end PairLaw

/-! ## The rate of compression -/

/-- **The rate at which a load shortens a cell has no jump**, where the load `F`, the drag `ζ` along
the axis, the length `l`, the radius `r`, and the compression `C` have none, and the drag and the
radius are never below positive numbers. The full length of the cell is `l + 2r`. -/
theorem IsSteady.yieldRate {X : Type*} [PseudoMetricSpace X] {S : Set X} {l r C F ζ : X → ℝ}
    {K thin least : ℝ} (K_pos : 0 < K) (thin_pos : 0 < thin) (least_pos : 0 < least)
    (steady_l : IsSteady S l) (steady_r : IsSteady S r) (steady_C : IsSteady S C)
    (steady_F : IsSteady S F) (steady_ζ : IsSteady S ζ) (l_nonneg : ∀ x ∈ S, 0 ≤ l x)
    (thin_le : ∀ x ∈ S, thin ≤ r x) (least_le : ∀ x ∈ S, least ≤ ζ x) :
    IsSteady S fun x =>
      MicroSimulator.yieldRate (l x) (C x) (F x) K (yieldDelay (ζ x) (l x + 2 * r x) K) := by
  have delay : IsSteady S fun x => ζ x * (l x + 2 * r x) * (12 * K)⁻¹ :=
    (steady_ζ.mul (steady_l.add ((IsSteady.const 2).mul steady_r))).mul (.const _)
  have above : ∀ x ∈ S,
      least * (2 * thin) * (12 * K)⁻¹ ≤ ζ x * (l x + 2 * r x) * (12 * K)⁻¹ := by
    intro x x_mem
    have := l_nonneg x x_mem
    have := thin_le x x_mem
    have := least_le x x_mem
    have : 0 < ζ x := by linarith
    gcongr
    linarith
  have pressed : IsSteady S fun x => l x * F x * K⁻¹ - C x :=
    ((steady_l.mul steady_F).mul (.const _)).sub steady_C
  exact pressed.mul (delay.inv (by positivity) above)

/-! ## At walls and obstacles -/

/-- The load on a rod that a wall pushes at both ends. -/
noncomputable def endsLoad (push : ℝ → E → E) (x : RodPlace E) : ℝ :=
  contactLoad (shortLength x.2.2.2) x.2.1 (push x.2.2.2 (rodPoint x (-(x.2.2.1 / 2))))
      (-(x.2.2.1 / 2)) x.2.2.1 +
    contactLoad (shortLength x.2.2.2) x.2.1 (push x.2.2.2 (rodPoint x (x.2.2.1 / 2)))
      (x.2.2.1 / 2) x.2.2.1

section Walls

variable {thin thick : ℝ} (thin_pos : 0 < thin)
include thin_pos

/-- The load of a steady push at a steady place of a rod is steady. -/
private theorem isSteady_rodLoad {R : ℝ} {F : RodPlace E → E} {s : RodPlace E → ℝ}
    (steady_F : IsSteady (rodsWithin E thin thick R) F)
    (steady_s : IsSteady (rodsWithin E thin thick R) s) :
    IsSteady (rodsWithin E thin thick R) fun x =>
      contactLoad (shortLength x.2.2.2) x.2.1 (F x) (s x) x.2.2.1 :=
  have ⟨short, short_le⟩ :=
    isSteady_shortLength (E := E) (thick := thick) (R := R) thin_pos
  IsSteady.contactLoad (by positivity) short short_le (isSteady_axis) steady_F
    steady_s (isSteady_length)

/-- **The load of a wall has no jump**, where its push on a point has none. -/
theorem isSteady_endsLoad {push : ℝ → E → E} (steady_push : IsSteadyPush thin thick push)
    (R : ℝ) : IsSteady (rodsWithin E thin thick R) (endsLoad push) := by
  have half : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.1 / 2 := isSteady_half
  exact (isSteady_rodLoad thin_pos (steady_push R _ half.neg) half.neg).add
    (isSteady_rodLoad thin_pos (steady_push R _ half) half)

end Walls

/-- The load that an obstacle puts on a rod. -/
noncomputable def Obstacle.load (wall : Obstacle E) (x : RodPlace E) : ℝ :=
  endsLoad wall.push x +
    contactLoad (shortLength x.2.2.2) x.2.1 (wall.betweenPush x) (wall.between x) x.2.2.1

/-- **The load of an obstacle has no jump.** -/
theorem Obstacle.isSteady_load (wall : Obstacle E) {thin : ℝ} (thin_pos : 0 < thin)
    (thick R : ℝ) : IsSteady (rodsWithin E thin thick R) wall.load :=
  (isSteady_endsLoad thin_pos (wall.isSteady_push thin_pos) R).add
    (isSteady_rodLoad thin_pos (wall.isSteady_betweenPush thin_pos)
      (wall.isSteady_between thin_pos))

end MicroSimulator
