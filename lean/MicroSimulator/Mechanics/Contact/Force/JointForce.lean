module

public import MicroSimulator.Cells.Cell /- Name -/
public import MicroSimulator.Foundations.Nearest /- heldInBall -/
public import MicroSimulator.Mechanics.Contact.Geometry.RodPlace /- RodPlace, pairsWithin -/

/-!
# The force of a joint

A joint holds the upper tip of one cell to the lower tip of the next, as `Chains` describes. It is a
spring of stiffness `k` between the two points: where the gap between them is the vector `v`, it
pulls the first cell with the force `k v` and the second with `-k v`. A joint lets go when its
tension `k ‖v‖` reaches its strength, so it never carries more, and the force here is held to that.
Its tension is not, so that a joint can be seen to be past its strength.

A pull at the end of a cell takes load off it: half of what it pulls outwards along the axis, as the
pull of a link there does.

The force, its moments, and the tension have no jump (`isSteady_force`, `isSteady_moment`,
`isSteady_tension`).

## The names of joints

A joint is made by a division, and it is named for the cell that divided. Each cell knows the names
of the joints at its two tips, `Tips`, and a joint holds two cells while both know its name. So a
cell that dies leaves nothing behind, and a cell lets go of a joint by forgetting it.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ### Who is joined -/

/-- **The joints that a cell has at its two tips**, each by the name of the cell that divided. -/
@[ext]
structure Tips where
  /-- the joint at the upper tip -/
  upper : Option Name
  /-- the joint at the lower tip -/
  lower : Option Name
  deriving DecidableEq

/-- A cell with no joint. -/
def Tips.free : Tips := ⟨none, none⟩

/-- **A cell lets go of the joint at its upper tip.** -/
def Tips.letGo (tips : Tips) : Tips := { tips with upper := none }

/-- **A joint holds the upper tip of one cell to the lower tip of another.** -/
def Tips.Joins (tips next : Tips) : Prop :=
  tips.upper.isSome ∧ tips.upper = next.lower

instance (tips next : Tips) : Decidable (tips.Joins next) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The joints of a daughter** of the cell `name`. The first keeps the joint at the lower tip and
the second that at the upper one, and where the strain forms chains a new joint holds the two. -/
def Tips.daughter (tips : Tips) (name : Name) (chains second : Bool) : Tips :=
  let between := if chains then some name else none
  if second then ⟨tips.upper, between⟩ else ⟨between, tips.lower⟩

/-! ### What a joint does -/

/-- **What a law of joints states**: the stiffness, and the most that a joint carries. -/
structure JointLaw where
  /-- `k`, the force per unit of the gap between the tips -/
  k : ℝ
  /-- the most that the joint carries -/
  strength : ℝ
  /-- a joint pulls and does not push -/
  k_nonneg : 0 ≤ k
  /-- it carries no less than nothing -/
  strength_nonneg : 0 ≤ strength

namespace JointLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **How far a tip lies from the center of a rod**, along its axis. -/
noncomputable def tipReach (x : RodPlace E) : ℝ := x.2.2.1 / 2 + x.2.2.2

/-- **The gap of a joint**, from the upper tip of the first rod to the lower tip of the second. -/
noncomputable def gap (q : RodPlace E × RodPlace E) : E :=
  rodPoint q.2 (-tipReach q.2) - rodPoint q.1 (tipReach q.1)

variable (law : JointLaw)

/-- **The tension of a joint.** -/
noncomputable def tension (q : RodPlace E × RodPlace E) : ℝ := law.k * ‖gap q‖

/-- **The force on the first cell of a joint**, towards the second. -/
noncomputable def force (q : RodPlace E × RodPlace E) : E := heldInBall law.strength (law.k • gap q)

/-- The moment of a joint on its first cell. -/
noncomputable def firstMoment (q : RodPlace E × RodPlace E) : E := tipReach q.1 • law.force q

/-- The moment of a joint on its second cell. -/
noncomputable def secondMoment (q : RodPlace E × RodPlace E) : E := tipReach q.2 • law.force q

/-- What a joint adds to the load of its first cell. -/
noncomputable def firstLoad (q : RodPlace E × RodPlace E) : ℝ := -(1 / 2 * ⟪law.force q, q.1.2.1⟫)

/-- What a joint adds to the load of its second cell. -/
noncomputable def secondLoad (q : RodPlace E × RodPlace E) : ℝ :=
  -(1 / 2 * ⟪law.force q, q.2.2.1⟫)

/-- **A joint pulls no harder than it is strong.** -/
theorem norm_force_le (q : RodPlace E × RodPlace E) : ‖law.force q‖ ≤ law.strength :=
  norm_heldInBall_le law.strength_nonneg _

/-- **Below its strength a joint is a spring.** -/
theorem force_eq {q : RodPlace E × RodPlace E} (holds : law.tension q ≤ law.strength) :
    law.force q = law.k • gap q :=
  heldInBall_eq (by rwa [norm_smul, Real.norm_of_nonneg law.k_nonneg])

section Steady

variable {thin thick R : ℝ} (thin_pos : 0 < thin)
include thin_pos

omit [InnerProductSpace ℝ E] in
/-- The place of a tip has no jump. -/
theorem isSteady_tipReach : IsSteady (rodsWithin E thin thick R) tipReach :=
  isSteady_half.add (isSteady_radius thin_pos)

/-- Neither has the gap of a joint. -/
theorem isSteady_gap : IsSteady (pairsWithin E thin thick R) gap :=
  ((isSteady_tipReach thin_pos).neg.rodPoint.second).sub
    ((isSteady_tipReach thin_pos).rodPoint.first)

/-- **The tension of a joint has no jump.** -/
theorem isSteady_tension : IsSteady (pairsWithin E thin thick R) law.tension :=
  (IsSteady.const law.k).mul (isSteady_gap thin_pos).norm

/-- **The force of a joint has no jump.** -/
theorem isSteady_force : IsSteady (pairsWithin E thin thick R) law.force := by
  refine .of_le ⟨law.strength, fun q _ => law.norm_force_le q⟩
    ((IsSteady.const law.k).smul (isSteady_gap thin_pos)) zero_le_one fun q _ q' _ => ?_
  have near := (lipschitzWith_heldInBall law.strength_nonneg).dist_le_mul
    (law.k • gap q) (law.k • gap q')
  rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one] at near

/-- **Neither have its moments.** -/
theorem isSteady_moment : IsSteady (pairsWithin E thin thick R) law.firstMoment ∧
    IsSteady (pairsWithin E thin thick R) law.secondMoment :=
  ⟨(isSteady_tipReach thin_pos).first.smul (law.isSteady_force thin_pos),
    (isSteady_tipReach thin_pos).second.smul (law.isSteady_force thin_pos)⟩

/-- **Nor what it adds to the loads.** -/
theorem isSteady_load : IsSteady (pairsWithin E thin thick R) law.firstLoad ∧
    IsSteady (pairsWithin E thin thick R) law.secondLoad :=
  ⟨((IsSteady.const (1 / 2)).mul ((law.isSteady_force thin_pos).inner isSteady_axis.first)).neg,
    ((IsSteady.const (1 / 2)).mul ((law.isSteady_force thin_pos).inner isSteady_axis.second)).neg⟩

end Steady

end JointLaw

end MicroSimulator
