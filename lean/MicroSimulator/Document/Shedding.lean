module

public import MicroSimulator.Cells.Shedding /- shedHeight, shedReach, beyond -/
public import MicroSimulator.Cells.Tumbling /- tumbleDirection -/
public import MicroSimulator.Document.Contact /- pointOf, axisVector -/
public import MicroSimulator.Mechanics.Contact.SurfaceDistance /- boxClearance, boxNearest -/

/-!
# Where a particle of matrix starts

A cell sheds a particle at a place that is drawn evenly from its surface, `shedPlace`. The
particle is a sphere of radius `ρ` that touches the cell.

Near a wall there may be no room for it. The *depth* of a point is how far it lies on the cells'
side of a wall, `Wall.depth`, and is not positive beyond the surface. A particle whose center has
the depth `d` finds the room

  `d / ρ`, held between zero and one,

so there is all the room where the particle does not overlap the wall, and none where its center has
reached it. `Model.room` is the least over all walls. A place is kept with a chance equal to its
room, and where it is not, another is drawn, up to eight in all, `Model.keptPlace`. If none is kept,
the cell sheds nothing.

A place counted as free up to the point where the center crosses the wall would make what a cell
sheds at a wall depend on the least change of its own place. The room has no such jump,
`Model.continuous_room`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

open Document

/-! ### Room beside walls -/

/-- **How deep a point lies on the cells' side of a wall.** It is not positive beyond the
surface. -/
noncomputable def Document.Wall.depth (x : ℝ³) : Wall → ℝ
  | .plane point normal => ⟪x - pointOf point, ‖pointOf normal‖⁻¹ • pointOf normal⟫
  | .sphere center radius true => (radius : ℚ) - ‖x - pointOf center‖
  | .sphere center radius false => ‖x - pointOf center‖ - (radius : ℚ)
  | .box center half true =>
    boxClearance (WithLp.toLp 2 fun i => ((half i : ℚ) : ℝ)) (x - pointOf center)
  | .box center half false =>
    ‖x - pointOf center - boxNearest (WithLp.toLp 2 fun i => ((half i : ℚ) : ℝ))
      (x - pointOf center)‖
  | .cylinder center radius halfHeight true =>
    min ((radius : ℚ) - ‖planar (x - pointOf center)‖)
      ((halfHeight : ℚ) - |(x - pointOf center) 2|)
  | .cylinder center radius halfHeight false =>
    ‖x - pointOf center - atHeight (heldInBall (radius : ℚ) (planar (x - pointOf center)))
      (held (halfHeight : ℚ) ((x - pointOf center) 2))‖

/-- The depth of a point has no jump. -/
theorem Document.Wall.continuous_depth (wall : Wall) : Continuous wall.depth := by
  have offset (o : Fin 3 → ℚ) : Continuous fun x : ℝ³ => x - pointOf o :=
    continuous_id.sub continuous_const
  have coordinate (i : Fin 3) : Continuous fun x : ℝ³ => x i := PiLp.continuous_apply 2 _ i
  rcases wall with ⟨o, _⟩ | ⟨o, _, _ | _⟩ | ⟨o, half, _ | _⟩ | ⟨o, R, a, _ | _⟩ <;>
    simp only [depth]
  · exact (offset o).inner continuous_const
  · exact (offset o).norm.sub continuous_const
  · exact continuous_const.sub (offset o).norm
  · refine ((offset o).sub ?_).norm
    refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
    exact continuous_const.max (continuous_const.min ((coordinate i).comp (offset o)))
  · have part (i : Fin 3) : Continuous fun x : ℝ³ =>
        ((half i : ℚ) : ℝ) - |(x - pointOf o) i| :=
      continuous_const.sub ((coordinate i).comp (offset o)).abs
    exact (part 0).min ((part 1).min (part 2))
  · refine ((offset o).sub ?_).norm
    have side := ((lipschitzWith_heldInBall (Rat.cast_pos.mpr R.2).le).continuous.comp
      continuous_planar).comp (offset o)
    have height : Continuous fun x : ℝ³ => held ((a : ℚ) : ℝ) ((x - pointOf o) 2) :=
      continuous_const.max (continuous_const.min ((coordinate 2).comp (offset o)))
    refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp side
    · exact (PiLp.continuous_apply 2 _ 1).comp side
    · exact height
  · exact (continuous_const.sub (continuous_planar.comp (offset o)).norm).min
      (continuous_const.sub ((coordinate 2).comp (offset o)).abs)

/-- **The walls that keep cells in**: those that a device lists, or a floor. -/
def Document.Shape.bounds {names : Vocabulary} : Shape names → List Wall
  | .substrate => [.plane ![0, 0, 0] ![0, 0, 1]]
  | device => device.walls

namespace Model

variable (model : Model)

/-- **The room for a particle** of radius `ρ` with its center at `x`: one where it overlaps no wall,
and zero where its center has reached one. -/
noncomputable def room (ρ : ℝ) (x : ℝ³) : ℝ :=
  model.environment.device.bounds.foldr (fun wall least => min (max (wall.depth x / ρ) 0) least) 1

/-- The room for a particle has no jump. -/
theorem continuous_room (ρ : ℝ) : Continuous (model.room ρ) := by
  unfold room
  induction model.environment.device.bounds with
  | nil => exact continuous_const
  | cons wall walls step =>
    exact ((wall.continuous_depth.div_const ρ).max continuous_const).min step

end Model

/-! ### A place on a cell -/

/-- The part of a drawn direction that lies across an axis. -/
noncomputable def shedAcross (inPlane : Bool) (u : ℕ → unitInterval) (p : ℝ³) : ℝ³ :=
  tumbleDirection inPlane u - ⟪tumbleDirection inPlane u, p⟫ • p

/-- **The place of a particle** of radius `ρ` that a rod sheds: at a height along the axis drawn by
`height`, and out from the axis along the direction drawn by `u`. -/
noncomputable def shedPlace (rod : Rod) (ρ : ℝ) (inPlane : Bool) (height : unitInterval)
    (u : ℕ → unitInterval) : ℝ³ :=
  let h := shedHeight rod.l (rod.r + ρ) (height : ℝ)
  rod.x + h • rod.p + shedReach Real.sqrt (rod.r + ρ) (beyond rod.l h) •
    ‖shedAcross inPlane u rod.p‖⁻¹ • shedAcross inPlane u rod.p

/-- **A particle starts near its cell.** -/
theorem norm_shedPlace_le (rod : Rod) {ρ : ℝ} (ρ_pos : 0 < ρ) (inPlane : Bool)
    (height : unitInterval) (u : ℕ → unitInterval) :
    ‖shedPlace rod ρ inPlane height u‖ ≤ ‖rod.x‖ + rod.L + 2 * ρ := by
  have R_pos : 0 < rod.r + ρ := add_pos rod.r_pos ρ_pos
  have l_nonneg := rod.l_nonneg
  have along : |shedHeight rod.l (rod.r + ρ) (height : ℝ)| ≤ rod.l / 2 + (rod.r + ρ) := by
    unfold shedHeight
    rw [abs_mul, abs_of_nonneg (show 0 ≤ rod.l / 2 + (rod.r + ρ) by positivity)]
    refine mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨?_, ?_⟩) <;>
      linarith [height.2.1, height.2.2]
  have out (e : ℝ) : |shedReach Real.sqrt (rod.r + ρ) e| ≤ rod.r + ρ := by
    unfold shedReach
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨R_pos.le, by nlinarith [mul_self_nonneg e]⟩
  have unit (v : ℝ³) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  unfold shedPlace Rod.L
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, rod.unit_p, mul_one, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
  have last := mul_le_mul (out (beyond rod.l (shedHeight rod.l (rod.r + ρ) (height : ℝ))))
    (unit (shedAcross inPlane u rod.p)) (norm_nonneg _) R_pos.le
  linarith

/-! ### The place that is kept -/

namespace Model

variable (model : Model)

/-- The place that is drawn at a try. Each takes four numbers, of which the last decides whether the
place is kept. -/
noncomputable def triedPlace (rod : Rod) (ρ : ℝ) (inPlane : Bool) (u : ℕ → unitInterval) (n : ℕ) :
    ℝ³ :=
  shedPlace rod ρ inPlane (u (4 * n)) fun k => u (4 * n + 1 + k)

open Classical in
/-- **The place at which a particle starts**: the first of the places from the try `n` on that is
kept, if one is in `tries` of them. -/
noncomputable def keptFrom (rod : Rod) (ρ : ℝ) (inPlane : Bool) (u : ℕ → unitInterval) :
    ℕ → ℕ → Option ℝ³
  | 0, _ => none
  | tries + 1, n =>
    if (u (4 * n + 3) : ℝ) < model.room ρ (triedPlace rod ρ inPlane u n) then
      some (triedPlace rod ρ inPlane u n)
    else keptFrom rod ρ inPlane u tries (n + 1)

/-- **The place at which a particle starts**, if one of eight is kept. -/
noncomputable def keptPlace (rod : Rod) (ρ : ℝ) (inPlane : Bool) (u : ℕ → unitInterval) :
    Option ℝ³ :=
  model.keptFrom rod ρ inPlane u 8 0

/-- A place that is kept is one that was drawn. -/
theorem exists_of_keptPlace {rod : Rod} {ρ : ℝ} {inPlane : Bool} {u : ℕ → unitInterval} {x : ℝ³}
    (kept : model.keptPlace rod ρ inPlane u = some x) :
    ∃ n, x = triedPlace rod ρ inPlane u n := by
  unfold keptPlace at kept
  generalize (8 : ℕ) = tries at kept
  generalize (0 : ℕ) = n at kept
  induction tries generalizing n with
  | zero => simp [keptFrom] at kept
  | succ tries step =>
    unfold keptFrom at kept
    split_ifs at kept
    · exact ⟨n, (Option.some.inj kept).symm⟩
    · exact step _ kept

/-- **A place is on an edge** where the direction drawn for it is the axis of the cell, or the
number that decides whether it is kept is just its room. -/
def IsShedOnEdge (rod : Rod) (ρ : ℝ) (inPlane : Bool) (u : ℕ → unitInterval) : Prop :=
  ∃ n < 8, shedAcross inPlane (fun k => u (4 * n + 1 + k)) rod.p = 0 ∨
    (u (4 * n + 3) : ℝ) = model.room ρ (triedPlace rod ρ inPlane u n)

end Model

end MicroSimulator
