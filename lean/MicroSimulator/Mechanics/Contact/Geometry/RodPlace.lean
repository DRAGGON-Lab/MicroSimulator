module

public import MicroSimulator.Mechanics.Contact.Geometry.ClosestPoints /- held -/
public import MicroSimulator.Foundations.Steady /- IsSteady -/
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions /- distance in a product -/

/-!
# The place of a rod

What a contact depends on of a cell is its *place*: its center, its axis, the length of its
centerline, and its radius. A force has no jump if it is steady among the rods *within a region*
(`rodsWithin`), whose centers and lengths are bounded and whose radii lie between two positive
numbers. The axis there is any vector no longer than one. A force is thereby defined, and steady,
around the unit vectors too, which is where the coordinates of an axis vary. This module says that
the four parts of a place are steady there, and so is any point of the centerline at a steady place.

The radius of a cell does not change in time. It is part of the place because two starts of a model
may differ in the radius of a cell, and what follows from near starts should be near.
-/

@[expose] public section

namespace MicroSimulator

/-- **The place of a rod**: its center, its axis, the length of its centerline, and its radius. -/
abbrev RodPlace (E : Type*) := E × E × ℝ × ℝ

/-- **Rods within a region** of size `R`, with radii from `thin` to `thick`. -/
def rodsWithin (E : Type*) [NormedAddCommGroup E] (thin thick R : ℝ) : Set (RodPlace E) :=
  {x | ‖x.1‖ ≤ R ∧ ‖x.2.1‖ ≤ 1 ∧ (0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ R) ∧
    thin ≤ x.2.2.2 ∧ x.2.2.2 ≤ thick}

/-- **Pairs of rods within a region.** -/
def pairsWithin (E : Type*) [NormedAddCommGroup E] (thin thick R : ℝ) :
    Set (RodPlace E × RodPlace E) :=
  {q | q.1 ∈ rodsWithin E thin thick R ∧ q.2 ∈ rodsWithin E thin thick R}

variable {E : Type*} [NormedAddCommGroup E]

/-- The point of a rod's centerline at the place `s` along its axis. -/
def rodPoint [NormedSpace ℝ E] (x : RodPlace E) (s : ℝ) : E := x.1 + s • x.2.1

/-- Which way along the axis a pole lies, the upper one or the lower. -/
def poleSide (up : Bool) : ℝ := if up then 1 else -1

/-- **The end of a rod's centerline** at its upper pole or at its lower one. -/
noncomputable def poleAt [NormedSpace ℝ E] (x : RodPlace E) (up : Bool) : E :=
  rodPoint x (poleSide up * (x.2.2.1 / 2))

/-- A coordinate that is bounded and moves no farther than its argument is steady. -/
theorem IsSteady.of_coordinate {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    {S : Set X} {f : X → F} {B : ℝ} (bounded : ∀ x ∈ S, ‖f x‖ ≤ B)
    (le : ∀ x y, dist (f x) (f y) ≤ dist x y) : IsSteady S f :=
  ⟨⟨B, bounded⟩, 1, fun x _ y _ => by rw [one_mul, ← dist_eq_norm]; exact le x y⟩

/-- A steady number held to a steady interval is steady. -/
theorem IsSteady.held {X : Type*} [PseudoMetricSpace X] {S : Set X} {h x : X → ℝ}
    (steady_h : IsSteady S h) (steady_x : IsSteady S x) :
    IsSteady S fun q => MicroSimulator.held (h q) (x q) :=
  steady_h.neg.max (steady_h.min steady_x)

section Parts

variable {thin thick R : ℝ}

/-- The center of a rod is steady. -/
theorem isSteady_center : IsSteady (rodsWithin E thin thick R) fun x => x.1 :=
  .of_coordinate (fun _ within => within.1) fun _ _ => le_max_left _ _

/-- The axis of a rod is steady. -/
theorem isSteady_axis : IsSteady (rodsWithin E thin thick R) fun x => x.2.1 :=
  .of_coordinate (fun _ within => within.2.1) fun _ _ =>
    (le_max_left _ _).trans (le_max_right _ _)

/-- The length of a rod is steady. -/
theorem isSteady_length : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.1 :=
  .of_coordinate (fun _ within => (Real.norm_of_nonneg within.2.2.1.1).trans_le within.2.2.1.2)
    fun _ _ => (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The half-length of a rod is steady. -/
theorem isSteady_half : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.1 / 2 := by
  simpa only [div_eq_mul_inv] using (isSteady_length).mul (.const _)

/-- The radius of a rod is steady. -/
theorem isSteady_radius {thin : ℝ} (thin_pos : 0 < thin) {thick R : ℝ} :
    IsSteady (rodsWithin E thin thick R) fun x => x.2.2.2 :=
  .of_coordinate (fun _ within => (Real.norm_of_nonneg
      (thin_pos.le.trans within.2.2.2.1)).trans_le within.2.2.2.2)
    fun _ _ => (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- What is steady for rods is steady for the first of a pair. -/
theorem IsSteady.first {F : Type*} [NormedAddCommGroup F] {f : RodPlace E → F}
    (steady : IsSteady (rodsWithin E thin thick R) f) :
    IsSteady (pairsWithin E thin thick R) fun q => f q.1 :=
  steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _

/-- What is steady for rods is steady for the second of a pair. -/
theorem IsSteady.second {F : Type*} [NormedAddCommGroup F] {f : RodPlace E → F}
    (steady : IsSteady (rodsWithin E thin thick R) f) :
    IsSteady (pairsWithin E thin thick R) fun q => f q.2 :=
  steady.along (fun _ within => within.2) fun _ _ => le_max_right _ _

/-- The point at a steady place along a rod is steady. -/
theorem IsSteady.rodPoint [NormedSpace ℝ E] {s : RodPlace E → ℝ}
    (steady : IsSteady (rodsWithin E thin thick R) s) :
    IsSteady (rodsWithin E thin thick R) fun x => MicroSimulator.rodPoint x (s x) :=
  (isSteady_center).add (steady.smul (isSteady_axis))

end Parts

end MicroSimulator
