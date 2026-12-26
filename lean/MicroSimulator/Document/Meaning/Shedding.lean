module

public import MicroSimulator.Cells.Shedding /- shedHeight, shedReach, beyond -/
public import MicroSimulator.Cells.Tumbling /- tumbleDirection -/
public import MicroSimulator.Document.Meaning.Contact /- pointOf, axisVector -/
public import MicroSimulator.Mechanics.Contact.Geometry.SurfaceDistance /- boxClearance, boxNearest -/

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

Over a floor any cell starts clear of it, `Model.raised`, a founder as well as a particle.
-/

@[expose] public section

open Filter Topology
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

/-- **Rods that are near shed near them** for the same numbers, unless the direction drawn is
that of the axis. -/
theorem tendsto_shedPlace {B : Type*} {l : Filter B} {f : B → Rod} {rod : Rod}
    (x : Tendsto (fun b => (f b).x) l (𝓝 rod.x)) (p : Tendsto (fun b => (f b).p) l (𝓝 rod.p))
    (len : Tendsto (fun b => (f b).l) l (𝓝 rod.l)) (r : Tendsto (fun b => (f b).r) l (𝓝 rod.r))
    (ρ : ℝ) (inPlane : Bool) (height : unitInterval) {u : ℕ → unitInterval}
    (some : shedAcross inPlane u rod.p ≠ 0) :
    Tendsto (fun b => shedPlace (f b) ρ inPlane height u) l
      (𝓝 (shedPlace rod ρ inPlane height u)) := by
  have R := r.add_const ρ
  have heights : Tendsto (fun b => shedHeight (f b).l ((f b).r + ρ) (height : ℝ)) l
      (𝓝 (shedHeight rod.l (rod.r + ρ) (height : ℝ))) :=
    ((len.div_const 2).add R).const_mul _
  have ends : Tendsto (fun b => beyond (f b).l (shedHeight (f b).l ((f b).r + ρ) (height : ℝ))) l
      (𝓝 (beyond rod.l (shedHeight rod.l (rod.r + ρ) (height : ℝ)))) :=
    (heights.abs.sub (len.div_const 2)).max tendsto_const_nhds
  have across : Tendsto (fun b => shedAcross inPlane u (f b).p) l
      (𝓝 (shedAcross inPlane u rod.p)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.inner p).smul p)
  have out := (Real.continuous_sqrt.tendsto _).comp ((R.mul R).sub (ends.mul ends))
  exact (x.add (heights.smul p)).add
    (out.smul ((across.norm.inv₀ (norm_ne_zero_iff.mpr some)).smul across))

/-! ### Clear of the floor -/

/-- **A rod that starts over a floor** is raised until it clears the floor. In any other device it
stays where it is. -/
noncomputable def Model.raised (model : Model) (rod : Rod) : Rod :=
  match model.environment.device with
  | .substrate => { rod with
      x := WithLp.toLp 2 ![rod.x 0, rod.x 1, max (rod.x 2) (rod.r + rod.l * |rod.p 2| / 2)] }
  | _ => rod

/-- A rod that is raised is as thick as before. -/
@[simp]
theorem Model.r_raised (model : Model) (rod : Rod) : (model.raised rod).r = rod.r := by
  unfold raised
  split <;> rfl

/-- **A particle of the strain `m`** is a sphere, as thick as a cell of that strain. -/
noncomputable def Model.particleRod (model : Model) (m : Fin model.names.strains) (x : ℝ³) : Rod :=
  model.raised
    { x := x
      p := EuclideanSpace.single 0 1
      l := 0
      r := ((model.strain m).radius : ℚ)
      unit_p := by simp
      l_nonneg := le_rfl
      r_pos := Rat.cast_pos.mpr (model.strain m).radius.2 }

/-- It is as thick as one. -/
@[simp]
theorem Model.r_particleRod (model : Model) (m : Fin model.names.strains) (x : ℝ³) :
    (model.particleRod m x).r = ((model.strain m).radius : ℚ) :=
  model.r_raised _

/-- It has no length but that of its caps. -/
@[simp]
theorem Model.l_particleRod (model : Model) (m : Fin model.names.strains) (x : ℝ³) :
    (model.particleRod m x).l = 0 := by
  unfold particleRod raised
  split <;> rfl

/-- It points along the first axis. -/
theorem Model.p_particleRod (model : Model) (m : Fin model.names.strains) (x : ℝ³) :
    (model.particleRod m x).p = EuclideanSpace.single 0 1 := by
  unfold particleRod raised
  split <;> rfl

/-- The place of a particle varies continuously with the one that is drawn. -/
theorem Model.continuous_x_particleRod (model : Model) (m : Fin model.names.strains) :
    Continuous fun x => (model.particleRod m x).x := by
  have coordinate (i : Fin 3) : Continuous fun x : ℝ³ => x i := PiLp.continuous_apply 2 _ i
  unfold particleRod raised
  split
  · refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact coordinate 0
    · exact coordinate 1
    · change Continuous fun x : ℝ³ => max (x 2) ((((model.strain m).radius : ℚ) : ℝ) +
        0 * |(EuclideanSpace.single 0 (1 : ℝ) : ℝ³) 2| / 2)
      exact (coordinate 2).max continuous_const
  · exact continuous_id

/-- **It is raised by at most its radius.** -/
theorem Model.norm_x_particleRod_le (model : Model) (m : Fin model.names.strains) (x : ℝ³) :
    ‖(model.particleRod m x).x‖ ≤ ‖x‖ + ((model.strain m).radius : ℚ) := by
  have r_pos : (0 : ℝ) < ((model.strain m).radius : ℚ) :=
    Rat.cast_pos.mpr (model.strain m).radius.2
  unfold particleRod raised
  split
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have norm := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at norm
    have height : max (x 2) (((model.strain m).radius : ℚ) : ℝ) ^ 2 ≤
        x 2 ^ 2 + (((model.strain m).radius : ℚ) : ℝ) ^ 2 := by
      rcases max_choice (x 2) (((model.strain m).radius : ℚ) : ℝ) with eq | eq <;> rw [eq] <;>
        nlinarith [sq_nonneg (x 2), sq_nonneg (((model.strain m).radius : ℚ) : ℝ)]
    simp only [zero_mul, zero_div, add_zero]
    change x 0 ^ 2 + x 1 ^ 2 + max (x 2) (((model.strain m).radius : ℚ) : ℝ) ^ 2 ≤ _
    nlinarith [mul_nonneg (norm_nonneg x) r_pos.le]
  · linarith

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

variable {model} {B : Type*} {l : Filter B} {f : B → Rod} {rod : Rod}

/-- **Rods that are near keep the same try**, unless one is on an edge, and near places. -/
theorem tendsto_keptPlace (x : Tendsto (fun b => (f b).x) l (𝓝 rod.x))
    (p : Tendsto (fun b => (f b).p) l (𝓝 rod.p)) (len : Tendsto (fun b => (f b).l) l (𝓝 rod.l))
    (r : Tendsto (fun b => (f b).r) l (𝓝 rod.r)) {ρ : ℝ} {inPlane : Bool}
    {u : ℕ → unitInterval} (decided : ¬ model.IsShedOnEdge rod ρ inPlane u) :
    (model.keptPlace rod ρ inPlane u = none ∧
        ∀ᶠ b in l, model.keptPlace (f b) ρ inPlane u = none) ∨
      ∃ place, model.keptPlace rod ρ inPlane u = some place ∧ ∃ g : B → ℝ³,
        Tendsto g l (𝓝 place) ∧ ∀ᶠ b in l, model.keptPlace (f b) ρ inPlane u = some (g b) := by
  unfold keptPlace
  suffices all : ∀ tries n, tries + n ≤ 8 →
      (model.keptFrom rod ρ inPlane u tries n = none ∧
        ∀ᶠ b in l, model.keptFrom (f b) ρ inPlane u tries n = none) ∨
      ∃ place, model.keptFrom rod ρ inPlane u tries n = some place ∧ ∃ g : B → ℝ³,
        Tendsto g l (𝓝 place) ∧ ∀ᶠ b in l, model.keptFrom (f b) ρ inPlane u tries n = some (g b) by
    exact all 8 0 le_rfl
  intro tries
  induction tries with
  | zero => exact fun _ _ => .inl ⟨rfl, .of_forall fun _ => rfl⟩
  | succ tries step =>
    intro n n_le
    have here := fun edge => decided ⟨n, by omega, edge⟩
    obtain ⟨across, apart⟩ := not_or.mp here
    have near : Tendsto (fun b => triedPlace (f b) ρ inPlane u n) l
        (𝓝 (triedPlace rod ρ inPlane u n)) := tendsto_shedPlace x p len r ρ inPlane _ across
    have rooms := ((model.continuous_room ρ).tendsto _).comp near
    unfold keptFrom
    rcases lt_or_gt_of_ne apart with kept | not_kept
    · refine .inr ⟨_, ite_eq_left kept, _, near, ?_⟩
      filter_upwards [rooms.eventually_const_lt kept] with b kept
      exact ite_eq_left kept
    · have later : ∀ᶠ b in l, ¬ (u (4 * n + 3) : ℝ) <
          model.room ρ (triedPlace (f b) ρ inPlane u n) :=
        (rooms.eventually_lt_const not_kept).mono fun _ less => less.not_gt
      rw [ite_eq_right not_kept.not_gt]
      rcases step (n + 1) (by omega) with ⟨none, nones⟩ | ⟨place, eq, g, g_near, somes⟩
      · refine .inl ⟨none, ?_⟩
        filter_upwards [later, nones] with b later none
        rwa [ite_eq_right later]
      · refine .inr ⟨place, eq, g, g_near, ?_⟩
        filter_upwards [later, somes] with b later some
        rwa [ite_eq_right later]

end Model

end MicroSimulator
