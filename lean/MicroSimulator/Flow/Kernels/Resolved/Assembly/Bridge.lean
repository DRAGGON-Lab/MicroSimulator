module

public import MicroSimulator.Flow.Kernels.Resolved.Assembly.Spec /-
Flow.Kernels.Resolved.Assembly.Spec -/
public import MicroSimulator.Flow.Scheme.Resolved.WallWeight /- wallWeight, gapWeight -/
public import MicroSimulator.Flow.Scheme.Resolved.WeightedContinuity /- isWeightedFlow_one_iff -/
public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Bridge /- IsMomentumInput -/

/-!
# The assembly of the specification meets what the kernels' theorems assume

`Flow.Kernels.Resolved.Assembly.Spec` specifies over any arithmetic the masks, drag, and weights the
host assembles for the kernels of the resolved solver. The theorems about those kernels assume
things of them: `Flow.Kernels.Resolved.Momentum.Bridge` that a face that carries flow exists and
that its coefficient, its drag and what the operator's own arithmetic holds, is not negative, the
conditions `IsMomentumInput`; and `WallWeight` and `WeightedContinuity` that the weights of
continuity are the volumes of a linear or parabolic profile beside walls at positive distances, and
one where the grid states none.

This module proves, over `ℝ`, that the assembly gives the kernels exactly such inputs.

*Masks.* A face that carries flow exists; a face between two sites carries flow exactly where
both are fluid; and an exterior face carries flow exactly where the boundary opens it beside a
fluid site.

*Reach.* Every distance from a face to a wall lies between `1/10` and `3/2` of a spacing, and the
distance to a wall across a face, the end of the grid included, does too.

*Drag.* The drag of a face before its walls, the mean drag and the inertia, is not negative for a
drag, a drag of cells, and an inertia that are not negative, which the engine's constructor
checks. The wall drag is `wallDrag` of `MomentumKernel`, for the distances the reach states
toward the faces that carry no flow, so `coefficient_nonneg_of_wallDrag` applies: the assembled
masks and drag are inputs `IsMomentumInput` of the momentum operator, and the theorems of
`Stencil`, `StaggeredGrid`, and `Solvability` hold of the operator the kernels apply to them.

*Weights.* The factor of an axis in a face's weight is `gapWeight a b` between walls at `a` and
`b`, and `wallWeight θ` beside one wall at `θ`, the volumes `WallWeight` proves a parabolic and a
linear profile carry. Since the distances lie in `[1/10, 3/2]`, each factor lies in
`[2/15, 1024/225]`, the weight of a face in `[(2/15)², (1024/225)²]`, and every weight is
positive. Where the grid states no distance, every weight is one, and the weighted system of
`WeightedContinuity` is the system of `StaggeredGrid`, by `isWeightedFlow_one_iff`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine _root_.MicroSimulator.Lattice

/-! ## Masks -/

section Masks

variable {K : Type*} {s : Shape} (a : Assembly K s)

/-- **A face that carries flow exists.** -/
theorem present_of_active {component : Fin 3} {i : s.Faces component}
    (carries : a.active component i = true) : a.present component i = true := by
  unfold Assembly.active at carries
  unfold Assembly.present
  split_ifs at carries
  · exact (Bool.and_eq_true _ _ ▸ carries).2
  · rw [Bool.and_eq_true] at carries
    simp [carries.1]

/-- **An exterior face has no fluid site on one side**, so it lies between two fluid sites on
neither. -/
theorem lowerFluid_and_upperFluid_of_exterior {component : Fin 3} {i : s.Faces component}
    (outside : exterior s component i = true) :
    (a.lowerFluid component i && a.upperFluid component i) = false := by
  unfold exterior at outside
  unfold Assembly.lowerFluid Assembly.upperFluid
  rcases Bool.or_eq_true _ _ ▸ outside with below | above
  · rw [Option.isNone_iff_eq_none] at below
    simp [below, Assembly.fluidBeside]
  · rw [Option.isNone_iff_eq_none] at above
    simp [above, Assembly.fluidBeside]

/-- **Which faces carry flow**: those between two fluid sites, and the exterior faces the
boundary opens beside a fluid site. -/
theorem active_eq (component : Fin 3) (i : s.Faces component) :
    a.active component i =
      ((a.lowerFluid component i && a.upperFluid component i) ||
        (exterior s component i && a.opened component i && a.present component i)) := by
  unfold Assembly.active
  by_cases outside : exterior s component i = true
  · simp only [outside, ↓reduceIte, lowerFluid_and_upperFluid_of_exterior a outside,
      Bool.true_and, Bool.false_or]
  · simp only [outside, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false]

/-- **A face between two sites carries flow exactly where both are fluid.** -/
theorem active_of_not_exterior {component : Fin 3} {i : s.Faces component}
    (inside : exterior s component i = false) :
    a.active component i = (a.lowerFluid component i && a.upperFluid component i) := by
  simp [Assembly.active, inside]

end Masks

/-! ## Reach -/

section Reach

/-- The nearest a wall stands is `1/10`. -/
theorem reachFloor_eq : (Assembly.reachFloor : ℝ) = 1 / 10 := by
  norm_num [Assembly.reachFloor]

/-- The farthest a face reaches is `3/2`. -/
theorem reachLimit_eq : (Assembly.reachLimit : ℝ) = 3 / 2 := by
  norm_num [Assembly.reachLimit]

/-- **A wall stands between `1/10` and `3/2` of a spacing** from a face's center, whatever the
interpolated distances. -/
theorem wallReach_mem (here next beyond : ℝ) :
    1 / 10 ≤ Assembly.wallReach here next beyond ∧
      Assembly.wallReach here next beyond ≤ 3 / 2 := by
  unfold Assembly.wallReach
  dsimp only
  rw [reachFloor_eq, reachLimit_eq]
  by_cases here_pos : 0 < here
  · rw [ite_eq_right (not_not.mpr here_pos)]
    by_cases next_nonpos : next ≤ 0
    · rw [ite_eq_left next_nonpos]
      have gap_pos : 0 < here - next := by linarith
      have within : here / (here - next) ≤ 1 := (div_le_one gap_pos).mpr (by linarith)
      split_ifs with below
      · norm_num
      · exact ⟨not_lt.mp below, by linarith⟩
    · rw [ite_eq_right next_nonpos]
      by_cases beyond_neg : beyond < 0
      · rw [ite_eq_left beyond_neg]
        have gap_pos : 0 < next - beyond := by linarith
        have part_nonneg : 0 ≤ next / (next - beyond) :=
          div_nonneg (le_of_lt (not_le.mp next_nonpos)) gap_pos.le
        split_ifs with above
        · norm_num
        · exact ⟨by linarith, not_lt.mp above⟩
      · rw [ite_eq_right beyond_neg]
        norm_num
  · rw [ite_eq_left here_pos]
    norm_num

variable {s : Shape} (a : Assembly ℝ s) (wd : SiteField s ℝ)

/-- **Every stated reach lies between `1/10` and `3/2`.** -/
theorem reach_mem {component : Fin 3} {i : s.Faces component} {d : Direction} {θ : ℝ}
    (stated : a.reach wd component i d = some θ) : 1 / 10 ≤ θ ∧ θ ≤ 3 / 2 := by
  unfold Assembly.reach at stated
  split_ifs at stated
  cases shift_eq : shift i d.1 d.2 with
  | none => simp [shift_eq] at stated
  | some j =>
    simp only [shift_eq] at stated
    split_ifs at stated
    cases stated
    exact wallReach_mem _ _ _

/-- **Every distance to a wall across a face**, the end of the grid included, lies between
`1/10` and `3/2`. -/
theorem across_mem {component : Fin 3} {i : s.Faces component} {d : Direction} {θ : ℝ}
    (stated : a.across wd component i d = some θ) : 1 / 10 ≤ θ ∧ θ ≤ 3 / 2 := by
  unfold Assembly.across at stated
  cases shift_eq : shift i d.1 d.2 with
  | none =>
    simp only [shift_eq, Option.some.injEq] at stated
    subst stated
    norm_num [Engine.half]
  | some j =>
    simp only [shift_eq] at stated
    exact reach_mem a wd stated

end Reach

/-! ## Drag -/

section Drag

variable {grid : Grid ℝ} (a : Assembly ℝ grid.shape)

/-- A sum stays not negative when the drag of a site beside a face is added to it. -/
theorem addDrag_nonneg (drag_nonneg : ∀ t, 0 ≤ a.drag t) (cell_nonneg : ∀ t, 0 ≤ a.cellDrag t)
    {sum : ℝ} (sum_nonneg : 0 ≤ sum) (site : Option grid.shape.Sites) :
    0 ≤ Assembly.addDrag grid a sum site := by
  unfold Assembly.addDrag
  cases site with
  | none => exact sum_nonneg
  | some t =>
    dsimp only
    split_ifs
    · exact add_nonneg sum_nonneg (add_nonneg (drag_nonneg t) (cell_nonneg t))
    · exact sum_nonneg

/-- A count stays not negative when a fluid site beside a face is counted. -/
theorem addCount_nonneg {count : ℝ} (count_nonneg : 0 ≤ count) (site : Option grid.shape.Sites) :
    0 ≤ Assembly.addCount grid a count site := by
  unfold Assembly.addCount
  split_ifs
  · linarith
  · exact count_nonneg

/-- **The drag of a face before its walls is not negative**, for a drag, a drag of cells, and an
inertia that are not negative. -/
theorem meanDrag_nonneg (drag_nonneg : ∀ t, 0 ≤ a.drag t) (cell_nonneg : ∀ t, 0 ≤ a.cellDrag t)
    (inertia_nonneg : 0 ≤ a.inertia) (component : Fin 3) (i : grid.shape.Faces component) :
    0 ≤ Assembly.meanDrag grid a component i := by
  unfold Assembly.meanDrag
  refine add_nonneg (div_nonneg ?_ ?_) inertia_nonneg
  · exact addDrag_nonneg a drag_nonneg cell_nonneg
      (addDrag_nonneg a drag_nonneg cell_nonneg le_rfl _) _
  · exact addCount_nonneg a (addCount_nonneg a le_rfl _) _

/-- **The distances a face's walls are stated at**, as `wallDrag` of `MomentumKernel` takes them:
the reach in each direction along an axis more than one site deep in which the face does not
meet a face that carries flow. -/
noncomputable def statedReach (wd : SiteField grid.shape ℝ) (component : Fin 3)
    (i : grid.shape.Faces component) (d : Direction) : Option ℝ :=
  if grid.shape.dim d.1 = 1 then none
  else
    match shift i d.1 d.2 with
    | some j => if a.active component j then none else a.reach wd component i d
    | none => none

/-- **Every stated distance is positive.** -/
theorem statedReach_pos {wd : SiteField grid.shape ℝ} {component : Fin 3}
    {i : grid.shape.Faces component} {d : Direction} {θ : ℝ}
    (stated : statedReach a wd component i d = some θ) : 0 < θ := by
  unfold statedReach at stated
  split_ifs at stated
  cases shift_eq : shift i d.1 d.2 with
  | none => simp [shift_eq] at stated
  | some j =>
    simp only [shift_eq] at stated
    split_ifs at stated
    linarith [(reach_mem a wd stated).1]

/-- **Where the operator does not read a face that carries flow, its hold is `face_hold`.** -/
theorem faceHold_eq_hold {component : Fin 3} {i : grid.shape.Faces component} {d : Direction}
    (deep : grid.shape.dim d.1 ≠ 1)
    (not_read : ∀ j, shift i d.1 d.2 = some j → a.active component j = false) :
    a.faceHold component i d =
      hold component (fun j => a.active component j = true)
        (fun j => a.present component j = true) i d := by
  unfold Assembly.faceHold hold
  rw [Shape.siteCount_faceDim, ite_eq_right deep]
  cases shift_eq : shift i d.1 d.2 with
  | none =>
    simp only
    split_ifs <;> norm_num
  | some j =>
    have inactive := not_read j shift_eq
    simp only [inactive, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

/-- **The term of a direction** in `wallDrag` of `MomentumKernel`, for the stated distances:
`(1 / θ - hold) / h²` where a distance `θ` is stated, and zero otherwise. -/
noncomputable def statedTerm (wd : SiteField grid.shape ℝ) (component : Fin 3)
    (i : grid.shape.Faces component) (d : Direction) : ℝ :=
  match statedReach a wd component i d with
  | some θ => (1 / θ - hold component (fun j => a.active component j = true)
      (fun j => a.present component j = true) i d) / grid.spacing d.1 ^ 2
  | none => 0

/-- **A term of the wall drag** is the term of `wallDrag` of `MomentumKernel`, in a direction
along an axis more than one site deep in which the face does not meet a face that carries flow. -/
theorem wallTerm_eq {wd : SiteField grid.shape ℝ} {component : Fin 3}
    {i : grid.shape.Faces component} {d : Direction} (deep : grid.shape.dim d.1 ≠ 1)
    (not_read : ∀ j, shift i d.1 d.2 = some j → a.active component j = false) :
    Assembly.wallTerm grid a wd component i d =
      match a.reach wd component i d with
      | some θ => (1 / θ - hold component (fun j => a.active component j = true)
          (fun j => a.present component j = true) i d) / grid.spacing d.1 ^ 2
      | none => 0 := by
  unfold Assembly.wallTerm Grid.inverseSpacingSquared
  rw [← faceHold_eq_hold a deep not_read]
  cases a.reach wd component i d with
  | none => simp
  | some θ =>
    dsimp only
    rw [pow_two]
    ring

/-- **What one direction adds to the wall drag** is the term of `wallDrag` of `MomentumKernel`. -/
theorem wallDragStep_eq (wd : SiteField grid.shape ℝ) (component : Fin 3)
    (i : grid.shape.Faces component) (total : ℝ) (d : Direction) :
    Assembly.wallDragStep grid a wd component i total d =
      total + statedTerm a wd component i d := by
  unfold Assembly.wallDragStep statedTerm statedReach
  by_cases flat : grid.shape.dim d.1 = 1
  · simp only [flat, ↓reduceIte, add_zero]
  · simp only [flat, ↓reduceIte]
    cases shift_eq : shift i d.1 d.2 with
    | none =>
      have unread : a.reach wd component i d = none := by
        simp [Assembly.reach, flat, shift_eq]
      dsimp only
      rw [wallTerm_eq a flat (by simp [shift_eq]), unread]
    | some j =>
      dsimp only
      by_cases carries : a.active component j = true
      · simp only [carries, ↓reduceIte, add_zero]
      · have inactive : a.active component j = false := by simpa using carries
        simp only [inactive, Bool.false_eq_true, ↓reduceIte]
        rw [wallTerm_eq a flat fun k found => by
          rw [shift_eq, Option.some.injEq] at found
          exact found ▸ inactive]

/-- **The wall drag of the specification is `wallDrag` of `MomentumKernel`**, for the distances
the reach states toward the faces that carry no flow. -/
theorem wallDrag_eq (wd : SiteField grid.shape ℝ) (component : Fin 3)
    (i : grid.shape.Faces component) :
    Assembly.wallDrag grid a wd component i =
      Lattice.wallDrag grid.spacing component (fun j => a.active component j = true)
        (fun j => a.present component j = true) (statedReach a wd component) i := by
  calc Assembly.wallDrag grid a wd component i
      = ∑ d : Direction, statedTerm a wd component i d := by
        unfold Assembly.wallDrag
        simp only [directions, List.foldl_cons, List.foldl_nil, wallDragStep_eq a wd component i,
          Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
        ring
    _ = _ := by
        unfold Lattice.wallDrag
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold statedTerm
        cases statedReach a wd component i d <;> rfl

/-- **The assembled masks and drag are inputs of the momentum operator**: for positive spacings
and a drag, a drag of cells, and an inertia that are not negative, a face that carries flow
exists, and its coefficient, its drag and what the operator's own arithmetic holds, is not
negative. So `Flow.Kernels.Resolved.Momentum.Bridge` applies to the momentum operator of the
assembled system. -/
theorem isMomentumInput (spacing_pos : ∀ axis, 0 < grid.spacing axis)
    (drag_nonneg : ∀ t, 0 ≤ a.drag t) (cell_nonneg : ∀ t, 0 ≤ a.cellDrag t)
    (inertia_nonneg : 0 ≤ a.inertia) :
    IsMomentumInput grid a.active a.present (Assembly.faceDrag grid a) where
  spacing_pos := spacing_pos
  present_of_active _ _ carries := present_of_active a carries
  coefficient_nonneg component i carries := by
    have base := meanDrag_nonneg a drag_nonneg cell_nonneg inertia_nonneg component i
    unfold Assembly.faceDrag
    rw [ite_eq_left carries]
    cases a.wallDistance with
    | none =>
      refine add_nonneg base (Finset.sum_nonneg fun d _ => ?_)
      exact div_nonneg (hold_nonneg i d) (pow_pos (spacing_pos d.1) 2).le
    | some wd =>
      dsimp only
      rw [wallDrag_eq a wd component i]
      exact coefficient_nonneg_of_wallDrag base spacing_pos _ i
        fun d θ stated => statedReach_pos a stated

end Drag

/-! ## Weights -/

section Weights

/-- One half of the specification is `1/2`. -/
theorem half_eq : (Engine.half : ℝ) = 1 / 2 := by
  norm_num [Engine.half]

/-- **Between two walls the factor is `gapWeight`**, the volume of a parabolic profile. -/
theorem weightFactor_some_some (below above : ℝ) :
    Assembly.weightFactor (some below) (some above) = some (gapWeight below above) := by
  simp only [Assembly.weightFactor, gapWeight, Option.some.injEq]
  push_cast
  ring

/-- **Beside a wall below the factor is `wallWeight`**, the volume of a linear profile. -/
theorem weightFactor_some_none (wall : ℝ) :
    Assembly.weightFactor (some wall) none = some (wallWeight wall) := by
  simp only [Assembly.weightFactor, wallWeight, half_eq, Option.some.injEq]
  push_cast
  ring

/-- **Beside a wall above the factor is `wallWeight`**, the volume of a linear profile. -/
theorem weightFactor_none_some (wall : ℝ) :
    Assembly.weightFactor none (some wall) = some (wallWeight wall) := by
  simp only [Assembly.weightFactor, wallWeight, half_eq, Option.some.injEq]
  push_cast
  ring

/-- **Beside no wall there is no factor.** -/
theorem weightFactor_none_none : Assembly.weightFactor (none : Option ℝ) none = none :=
  rfl

/-- **The weight of a face beside one wall within reach** lies in `[1, 9/5]`. -/
theorem wallWeight_mem {θ : ℝ} (near : 1 / 10 ≤ θ) (far : θ ≤ 3 / 2) :
    1 ≤ wallWeight θ ∧ wallWeight θ ≤ 9 / 5 := by
  have θ_pos : 0 < θ := by linarith
  refine ⟨one_le_wallWeight θ_pos, ?_⟩
  unfold wallWeight
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr near) (by linarith : (0 : ℝ) ≤ 5 / 2 - θ)]

/-- **The weight of a face between two walls within reach** lies in `[2/15, 1024/225]`: least
for two walls at `1/10`, greatest for walls at `1/10` and `3/2`. -/
theorem gapWeight_mem {below above : ℝ} (below_near : 1 / 10 ≤ below) (below_far : below ≤ 3 / 2)
    (above_near : 1 / 10 ≤ above) (above_far : above ≤ 3 / 2) :
    2 / 15 ≤ gapWeight below above ∧ gapWeight below above ≤ 1024 / 225 := by
  have below_pos : 0 < below := by linarith
  have above_pos : 0 < above := by linarith
  have product_pos : 0 < 6 * below * above := by positivity
  unfold gapWeight
  constructor
  · rw [le_div_iff₀ product_pos]
    have square : 4 * (below * above) ≤ (below + above) ^ 2 := by
      nlinarith [sq_nonneg (below - above)]
    have span : 1 / 5 ≤ below + above := by linarith
    nlinarith [mul_le_mul_of_nonneg_left span (by positivity : (0 : ℝ) ≤ below * above),
      mul_le_mul square span (by positivity) (by positivity)]
  · rw [div_le_iff₀ product_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr below_near) (sub_nonneg.mpr above_near),
      mul_nonneg (sub_nonneg.mpr below_far) (sub_nonneg.mpr above_far),
      mul_nonneg (sub_nonneg.mpr below_near) (sub_nonneg.mpr above_far),
      mul_nonneg (sub_nonneg.mpr below_far) (sub_nonneg.mpr above_near),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr below_near) (sub_nonneg.mpr above_near))
        (sub_nonneg.mpr below_far),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr below_near) (sub_nonneg.mpr above_near))
        (sub_nonneg.mpr above_far),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr below_far) (sub_nonneg.mpr above_far))
        (sub_nonneg.mpr below_near),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr below_far) (sub_nonneg.mpr above_far))
        (sub_nonneg.mpr above_near)]

/-- **The factor of an axis lies in `[2/15, 1024/225]`** for distances within reach. -/
theorem weightFactor_mem {lower upper : Option ℝ} {factor : ℝ}
    (lower_mem : ∀ θ, lower = some θ → 1 / 10 ≤ θ ∧ θ ≤ 3 / 2)
    (upper_mem : ∀ θ, upper = some θ → 1 / 10 ≤ θ ∧ θ ≤ 3 / 2)
    (made : Assembly.weightFactor lower upper = some factor) :
    2 / 15 ≤ factor ∧ factor ≤ 1024 / 225 := by
  cases lower with
  | none =>
    cases upper with
    | none => simp [weightFactor_none_none] at made
    | some above =>
      rw [weightFactor_none_some, Option.some.injEq] at made
      subst made
      obtain ⟨near, far⟩ := upper_mem above rfl
      have := wallWeight_mem near far
      constructor <;> linarith
  | some below =>
    cases upper with
    | none =>
      rw [weightFactor_some_none, Option.some.injEq] at made
      subst made
      obtain ⟨near, far⟩ := lower_mem below rfl
      have := wallWeight_mem near far
      constructor <;> linarith
    | some above =>
      rw [weightFactor_some_some, Option.some.injEq] at made
      subst made
      obtain ⟨below_near, below_far⟩ := lower_mem below rfl
      obtain ⟨above_near, above_far⟩ := upper_mem above rfl
      exact gapWeight_mem below_near below_far above_near above_far

variable {s : Shape} (a : Assembly ℝ s)

/-- **What one axis makes of a weight** is the weight times a number in `[2/15, 1024/225]`, and
the weight itself along the face's own axis. -/
theorem weightStep_eq (wd : SiteField s ℝ) (component : Fin 3) (i : s.Faces component)
    (weight : ℝ) (axis : Fin 3) :
    ∃ x, a.weightStep wd component i weight axis = weight * x ∧ 2 / 15 ≤ x ∧ x ≤ 1024 / 225 ∧
      (axis = component → x = 1) := by
  unfold Assembly.weightStep
  split_ifs with skipped
  · exact ⟨1, (mul_one _).symm, by norm_num, by norm_num, fun _ => rfl⟩
  · have not_own : axis ≠ component := fun own => skipped (Or.inl own)
    cases made : Assembly.weightFactor (a.across wd component i (axis, false))
        (a.across wd component i (axis, true)) with
    | none => exact ⟨1, (mul_one _).symm, by norm_num, by norm_num, fun _ => rfl⟩
    | some factor =>
      obtain ⟨least, most⟩ := weightFactor_mem (fun θ => across_mem a wd)
        (fun θ => across_mem a wd) made
      exact ⟨factor, rfl, least, most, fun own => absurd own not_own⟩

/-- **Every weight lies in `[(2/15)², (1024/225)²]`**, and so is positive: a face has two axes
across it, and each multiplies its weight by a number in `[2/15, 1024/225]`. -/
theorem fluxWeight_mem (component : Fin 3) (i : s.Faces component) :
    (2 / 15) ^ 2 ≤ a.fluxWeight component i ∧ a.fluxWeight component i ≤ (1024 / 225) ^ 2 := by
  unfold Assembly.fluxWeight
  cases a.wallDistance with
  | none => norm_num
  | some wd =>
    simp only
    split_ifs
    · simp only [axes, List.foldl_cons, List.foldl_nil]
      obtain ⟨x, step_x, x_least, x_most, x_own⟩ := weightStep_eq a wd component i 1 0
      obtain ⟨y, step_y, y_least, y_most, y_own⟩ :=
        weightStep_eq a wd component i (a.weightStep wd component i 1 0) 1
      obtain ⟨z, step_z, z_least, z_most, z_own⟩ := weightStep_eq a wd component i
        (a.weightStep wd component i (a.weightStep wd component i 1 0) 1) 2
      rw [step_z, step_y, step_x, one_mul]
      have x_pos : 0 < x := by linarith
      have y_pos : 0 < y := by linarith
      fin_cases component
      · rw [x_own rfl]
        constructor <;> nlinarith [mul_le_mul y_least z_least (by norm_num) y_pos.le,
          mul_le_mul y_most z_most (by linarith) (by norm_num)]
      · rw [y_own rfl]
        constructor <;> nlinarith [mul_le_mul x_least z_least (by norm_num) x_pos.le,
          mul_le_mul x_most z_most (by linarith) (by norm_num)]
      · rw [z_own rfl]
        constructor <;> nlinarith [mul_le_mul x_least y_least (by norm_num) x_pos.le,
          mul_le_mul x_most y_most (by linarith) (by norm_num)]
    · norm_num

/-- **Every weight is positive.** -/
theorem fluxWeight_pos (component : Fin 3) (i : s.Faces component) :
    0 < a.fluxWeight component i :=
  lt_of_lt_of_le (by norm_num) (fluxWeight_mem a component i).1

/-- **Where the grid states no distance, every weight is one.** -/
theorem fluxWeight_of_wallDistance_eq_none (unstated : a.wallDistance = none)
    (component : Fin 3) (i : s.Faces component) : a.fluxWeight component i = 1 := by
  simp [Assembly.fluxWeight, unstated]

/-- **Where the grid states no distance, the weighted system is that of `StaggeredGrid`**: a
flow with weighted continuity, for the weights the assembly gives every face, is a flow. -/
theorem isWeightedFlow_iff_isFlow {φ ι : Type*} [Fintype φ] [Fintype ι]
    (staggered : StaggeredGrid φ ι) (face : φ → (component : Fin 3) × s.Faces component)
    (unstated : a.wallDistance = none) {f u : φ → ℝ} {p : ι → ℝ} :
    staggered.IsWeightedFlow (fun k => a.fluxWeight (face k).1 (face k).2) f u p ↔
      staggered.IsFlow f u p := by
  have one : (fun k => a.fluxWeight (face k).1 (face k).2) = 1 := by
    funext k
    exact fluxWeight_of_wallDistance_eq_none a unstated _ _
  rw [one]
  exact StaggeredGrid.isWeightedFlow_one_iff

end Weights

end Flow.Kernels

end MicroSimulator
