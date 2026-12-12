module

public import MicroSimulator.Flow.Resolved.Momentum /- holdToward -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_id, integral_pow -/

/-!
# Walls between the sites of the grid

The momentum operator of `Momentum` places every wall on the grid: half a spacing from a face that
runs along it. A real wall stands wherever the device has one. Where the grid is given the distance
from each site to the nearest wall, negative inside a solid, the solver corrects for it in two
places. Distances here are in spacings, from the center of a face.

*Where the velocity vanishes.* Let a wall stand at `θ` in some direction from a face. The second
difference toward it is against zero at that distance, and adds `1 / (θ h²)` to the face's
coefficient in place of what `holdToward` adds. The difference of the two is the *wall drag*, which
the solver adds to the drag of the face. It is negative for a wall farther than the grid places it,
but the whole coefficient never is, `hold_add_wallDrag_nonneg`.

`θ` is read from the distances along the line through the centers of the faces. The wall stands
where they fall to zero between the face and the next, or else where they would between the next and
the one beyond. It is held between `1/10` and `3/2`, so that no coefficient grows without limit.

*How much the face carries.* The velocity of a face beside a wall is that at its center, but the
fluid slows toward the wall, so what the face carries is the velocity times a *share*. Beside one
wall the velocity is taken to fall linearly to zero, and the share is what that profile carries from
the wall to halfway toward the next face, `wallWeight`. Between two walls it is a parabola, which
carries `gapWeight`.

*The drag of a face* is then the mean drag of the fluid sites beside it, of porous material and of
cells, with the inertia of a time step and the wall drag.
-/

@[expose] public section

namespace MicroSimulator

section Definitions

variable {K : Type*} [Zero K] [One K] [Add K] [Sub K] [Mul K] [Div K] [OfNat K 2] [OfNat K 3]
  [OfNat K 6] [OfNat K 10] [LE K] [DecidableLE K] [LT K] [DecidableLT K] [Max K] [Min K]

/-- **The share of a face beside one wall** at distance `θ`, `(θ + ½)² / (2θ)`. -/
def wallWeight (θ : K) : K :=
  (θ + 1 / 2) * (θ + 1 / 2) / (2 * θ)

/-- **The share of a face between two walls** at distances `a` and `b`, `(a + b)³ / (6 a b)`. -/
def gapWeight (a b : K) : K :=
  (a + b) * (a + b) * (a + b) / (6 * a * b)

/-- **Where a wall stands**, in spacings from a face, from the distances to the nearest wall read at
the face, one spacing on, and two. -/
def wallAt (here next beyond : K) : K :=
  if here ≤ 0 then 1 / 10
  else if next ≤ 0 then max (1 / 10) (here / (here - next))
  else if beyond < 0 then min (3 / 2) (1 + next / (next - beyond))
  else 3 / 2

namespace FluidGrid

variable (g : FluidGrid K) (distance : g.shape.Sites → K)

/-- **The distance to the nearest wall from the center of a face**, between those of the sites
beside it. -/
def distanceAt (x : g.shape.Face) : K :=
  match g.shape.lowerSite x.1 x.2, g.shape.upperSite x.1 x.2 with
  | some below, some above => (distance below + distance above) / 2
  | some t, none | none, some t => distance t
  | none, none => 0

/-- **How far a wall stands from a face** in a direction, where the next face has solid beside it.
Beyond the edge of the grid the distances stay as they are at the edge. -/
def reach (x : g.shape.Face) (d : Lattice.Direction) : Option K :=
  if g.shape.dim d.1 = 1 then none
  else match Shape.step x d with
    | some y =>
      if g.isClear y then none
      else some (wallAt (g.distanceAt distance x) (g.distanceAt distance y)
        (g.distanceAt distance ((Shape.step y d).getD y)))
    | none => none

/-- **What places the wall in one direction** where the distances say it stands. -/
def wallDragToward (x : g.shape.Face) (d : Lattice.Direction) : K :=
  match g.reach distance x d with
  | some θ => (1 / θ - g.holdToward x d) / (g.h d.1 * g.h d.1)
  | none => 0

/-- **The wall drag** of a face. -/
def wallDrag (x : g.shape.Face) : K :=
  Lattice.sumDirections (g.wallDragToward distance x)

/-- **The drag of a face** that carries flow: the mean of `drag` over the fluid sites beside it, the
inertia of a time step, and, where the grid is given the distance to its walls, the wall drag. -/
def faceDrag (drag : g.shape.Sites → K) (inertia : K) (distance : Option (g.shape.Sites → K))
    (x : g.shape.Face) : K :=
  if g.carries x then
    g.meanBeside drag x + inertia + (distance.elim 0 fun r => g.wallDrag r x)
  else 0

/-- **The distance to a wall across a face.** The edge of the grid is a wall half a spacing away. -/
def across (x : g.shape.Face) (d : Lattice.Direction) : Option K :=
  if (Shape.step x d).isNone then some (1 / 2) else g.reach distance x d

/-- **The share of a face** that the walls on either side along an axis across it leave. -/
def shareAlong (x : g.shape.Face) (axis : Fin 3) : K :=
  if axis = x.1 ∨ g.shape.dim axis = 1 then 1
  else match g.across distance x (axis, false), g.across distance x (axis, true) with
    | some a, some b => gapWeight a b
    | some θ, none | none, some θ => wallWeight θ
    | none, none => 1

/-- **The share `W` of a face**: what it carries, over its velocity and area. -/
def share (distance : Option (g.shape.Sites → K)) (x : g.shape.Face) : K :=
  match distance with
  | some r =>
    if g.carries x then g.shareAlong r x 0 * g.shareAlong r x 1 * g.shareAlong r x 2 else 1
  | none => 1

end FluidGrid

end Definitions

section Shares

variable {θ a b v : ℝ}

/-- **The share is what a linear profile carries.** The profile `u(y) = v y / θ`, integrated
from the wall to halfway toward the next face, carries `wallWeight θ · v`. -/
theorem integral_linear_profile (θ_pos : 0 < θ) :
    ∫ y in (0 : ℝ)..(θ + 1 / 2), v / θ * y = wallWeight θ * v := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  unfold wallWeight
  field_simp
  ring

/-- **A wall half a spacing away changes nothing.** -/
theorem wallWeight_half : wallWeight (1 / 2 : ℝ) = 1 := by
  norm_num [wallWeight]

/-- **The share is least for a wall half a spacing away**, `1 ≤ (θ + ½)² / (2θ)`. -/
theorem one_le_wallWeight (θ_pos : 0 < θ) : 1 ≤ wallWeight θ := by
  unfold wallWeight
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (θ - 1 / 2)]

/-- **The share is what a parabola carries.** The profile `u(y) = v y (s - y) / (a b)` with
`s = a + b`, integrated across the gap, carries `gapWeight a b · v`. -/
theorem integral_parabolic_profile (a_pos : 0 < a) (b_pos : 0 < b) :
    ∫ y in (0 : ℝ)..(a + b), v / (a * b) * ((a + b) * y - y ^ 2) = gapWeight a b * v := by
  have linear : IntervalIntegrable (fun y : ℝ => (a + b) * y) MeasureTheory.volume 0 (a + b) :=
    (by fun_prop : Continuous fun y : ℝ => (a + b) * y).intervalIntegrable _ _
  have square : IntervalIntegrable (fun y : ℝ => y ^ 2) MeasureTheory.volume 0 (a + b) :=
    (by fun_prop : Continuous fun y : ℝ => y ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub linear square,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  unfold gapWeight
  field_simp
  ring

/-- **The peak of a parabola is one and a half times its mean.** A gap one spacing wide with the
face in its middle carries two thirds of the face's velocity. -/
theorem gapWeight_half : gapWeight (1 / 2) (1 / 2 : ℝ) = 2 / 3 := by
  norm_num [gapWeight]

end Shares

/-- **The wall stands where the distance falls to zero** between a face and the next, on the line
through the two distances, unless that is nearer than `1/10`. -/
theorem wallAt_of_next_nonpos {here next beyond : ℝ} (here_pos : 0 < here) (next_nonpos : next ≤ 0)
    (far : 1 / 10 ≤ here / (here - next)) :
    here + wallAt here next beyond * (next - here) = 0 := by
  have gap : here - next ≠ 0 := by linarith
  rw [wallAt, ite_eq_right here_pos.not_ge, ite_eq_left next_nonpos, max_eq_right far]
  field_simp
  ring

/-- **A wall is held between `1/10` and `3/2`.** -/
theorem wallAt_mem (here next beyond : ℝ) : wallAt here next beyond ∈ Set.Icc (1 / 10) (3 / 2) := by
  unfold wallAt
  split_ifs with here_le next_le beyond_lt
  · norm_num
  · refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    exact ((div_le_one (by linarith)).mpr (by linarith)).trans (by norm_num)
  · refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
    have : 0 ≤ next / (next - beyond) := div_nonneg (by linarith) (by linarith)
    linarith
  · norm_num

namespace FluidGrid

variable {g : FluidGrid ℝ}

/-- **The walls hold a face where they stand.** What the grid's own walls add to its coefficient and
the wall drag make `1 / (θ h²)` for a wall at a known distance `θ`, and what the grid adds for any
other. -/
theorem hold_add_wallDrag (distance : g.shape.Sites → ℝ) {x : g.shape.Face}
    (carries : g.carries x) :
    g.hold x + g.wallDrag distance x = ∑ d, match g.reach distance x d with
      | some θ => 1 / (θ * g.h d.1 ^ 2)
      | none => g.holdToward x d / g.h d.1 ^ 2 := by
  rw [hold, ite_eq_left carries, wallDrag, Lattice.sumDirections_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold wallDragToward
  cases g.reach distance x d with
  | some θ => rw [← sq, ← add_div, add_sub_cancel, div_div]
  | none => exact add_zero _

/-- **Walls never push a face**, wherever they stand. -/
theorem hold_add_wallDrag_nonneg (distance : g.shape.Sites → ℝ) {x : g.shape.Face}
    (carries : g.carries x) : 0 ≤ g.hold x + g.wallDrag distance x := by
  rw [hold_add_wallDrag distance carries]
  refine Finset.sum_nonneg fun d _ => ?_
  split
  · rename_i θ stands
    have : 0 ≤ θ := by
      unfold reach at stands
      split at stands
      · simp at stands
      · split at stands
        · split_ifs at stands
          rw [← Option.some.inj stands]
          exact le_trans (by norm_num) (wallAt_mem _ _ _).1
        · simp at stands
    positivity
  · refine div_nonneg ?_ (sq_nonneg _)
    unfold holdToward
    cases Shape.step x d <;> dsimp only <;> split_ifs <;> norm_num

/-- **The coefficients of the solver's momentum operator are not negative**, so that `posDef_A`
applies to it. -/
theorem hold_add_faceDrag_nonneg {drag : g.shape.Sites → ℝ} {inertia : ℝ}
    (drag_nonneg : ∀ t, 0 ≤ drag t) (inertia_nonneg : 0 ≤ inertia)
    (distance : Option (g.shape.Sites → ℝ)) (x : g.shape.Face) :
    0 ≤ g.hold x + g.dragOn (g.faceDrag drag inertia distance) x := by
  by_cases carries : g.carries x
  · have mean_nonneg : 0 ≤ g.meanBeside drag x := by
      unfold meanBeside
      split <;> simp [add_nonneg, div_nonneg, drag_nonneg]
    rw [dragOn, ite_eq_left carries, faceDrag, ite_eq_left carries]
    cases distance with
    | none =>
      exact add_nonneg (hold_nonneg x) (by simpa using add_nonneg mean_nonneg inertia_nonneg)
    | some r =>
      have walls := hold_add_wallDrag_nonneg r carries
      simp only [Option.elim]
      linarith
  · simp [dragOn, hold, carries]

section Examples

/-- A channel whose floor, ceiling, and a step in the floor stand between sites, with the distance
from each site to the nearest wall. The walls fall before the next face, on it, and beyond it, and
so near and so far that they are held at `1/10` and `3/2`. -/
def channelBetweenWalls (shape : Shape) (h : Fin 3 → ℚ) :
    (g : FluidGrid ℚ) × (g.shape.Sites → ℚ) :=
  let top := shape.ny - 1
  let solid (t : shape.Sites) : Bool :=
    t.2.1.val == 0 || t.2.1.val == top || ((t.1.val == 3 || t.1.val == 4) && t.2.1.val == 1)
  let opened (x : shape.Face) : Bool := x.1 == 0 || (x.1 == 2 && x.2.2.2.val == 0 &&
    (x.2.2.1.val == 2 || x.2.2.1.val == 0))
  let distance (t : shape.Sites) : ℚ :=
    let (x, y, z) := (t.1.val, t.2.1.val, t.2.2.val)
    if solid t then
      if y == 0 then -(1 / 4 + ((x + 1) % 3 : ℕ) * 3 / 4) - z / 8
      else if y == top then -((x % 2 : ℕ) * 27 / 16)
      else -(3 / 16 + (x % 2 : ℕ) / 4)
    else if y == 1 then 1 / 16 + (x % 4 : ℕ) / 8 + z / 4
    else if y + 1 == top then 3 / 8 + (x % 3 : ℕ) / 8
    else 5 / 8 + z / 8
  ⟨around shape h solid opened, distance⟩

/-- **The assembly of the solver's grid**, worked out: the masks, the drag and the share of each
face, from the solid sites, the drags of porous material and of cells, and the inertia. -/
def assemblyOf (name : String) (g : FluidGrid ℚ) (opened : g.shape.Face → Bool)
    (distance : Option (g.shape.Sites → ℚ)) : Example where
  name := name
  shape := g.shape
  h := g.h
  inputs :=
    let drag (seed : ℕ) (t : g.shape.Sites) := scatter 23 seed t / 8
    [("solid", .sites (indicator (!g.fluid ·))), ("opened", .faces (indicator opened)),
      ("knows its walls", .number (if distance.isSome then 1 else 0)),
      ("distance to a wall", .sites (distance.getD fun t => scatter 11 4 t / 4)),
      ("porous drag", .sites (drag 1)), ("drag of cells", .sites (drag 2)),
      ("inertia", .number (3 / 4))]
  answers :=
    let drag (t : g.shape.Sites) : Rounded := (scatter 23 1 t / 8 : ℚ) + (scatter 23 2 t / 8 : ℚ)
    let distance := distance.map fun r t => (r t : Rounded)
    [("fluid", .known (.sites (indicator g.fluid))),
      ("carries flow", .known (.faces (indicator g.carries))),
      ("touches fluid", .known (.faces (indicator g.touchesFluid))),
      ("drag", .ofFaces (g.rounded.faceDrag drag (3 / 4 : ℚ) distance)),
      ("share", .ofFaces (g.rounded.share distance))]

/-- **The worked examples of the assembly**: the example grids, which do not know their walls, and
two channels between walls. -/
def assemblyExamples : List Example :=
  [("a channel with posts", channelWithPosts), ("a channel one site deep", oneSiteDeep),
      ("an open cube", openCube)].map (fun (name, g) => assemblyOf name g (·.1 == 0) none) ++
    [("walls between sites", channelBetweenWalls ⟨7, 6, 3⟩ ![1 / 2, 1, 3 / 4]),
      ("walls between sites, one site deep", channelBetweenWalls ⟨6, 4, 1⟩ ![1, 1 / 2, 2])].map
      fun (name, ⟨g, distance⟩) => assemblyOf name g
        (fun x => x.1 == 0 || (x.1 == 2 && x.2.2.2.val == 0 &&
          (x.2.2.1.val == 2 || x.2.2.1.val == 0))) (some distance)

end Examples

end FluidGrid

end MicroSimulator
