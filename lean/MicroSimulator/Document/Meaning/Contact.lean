module

public import MicroSimulator.Document.Check.Valid /- Model.fits -/
public import MicroSimulator.Growth.LoadResponse /- LoadResponse -/
public import MicroSimulator.Mechanics.Contact.Force.Bodies /- ballObstacle, boxObstacle -/
public import MicroSimulator.Mechanics.Contact.Force.ColonyForce /- Contacts -/

/-!
# What pushes in a document

A document lists the walls of its device and states how stiff cells and walls are. This module makes
them the `Contacts` of the coupled model. A floor and a plane are one flat wall. A box that holds
cells is six, and a cylinder that holds cells is a round barrel and two flat ends. A sphere that
holds cells is a round wall. A box, a cylinder, or a ball with the cells outside is an obstacle.

They are regular, as `Contacts.IsRegular` says, for every document that the check accepts
(`Model.isRegular_contacts`). The one condition is on round walls that hold cells: each must be
wider than the thickest cell. A cell as wide as its chamber would be pushed at its center from
every side at once, and which way it then goes would depend on nothing that the document states.

Cells of two strains that hold on to each other pull across a gap, up to a tenth of the unit of
length, `Model.pairLaw`. The force that they hold on with is stated by one of the two strains, and
is less than the spring of a contact pulls with at that gap.

The two daughters of a division stay joined where their strain grows in chains, `Model.jointLaw`.
The joint is a spring a tenth as stiff as a contact, and it carries the lesser of what the strains
of its two cells state.

The poles of cells stick to the surfaces through links, `Model.linkLaw`, each a spring of the
stiffness that the document states, which carries no more than its strength.

Where mechanics is off, nothing pushes or pulls. The check refuses a document that states a pull
all the same.
-/

@[expose] public section

namespace MicroSimulator

open Document

/-! ### Walls -/

/-- The part of a vector across the vertical axis. -/
noncomputable def acrossVertical : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 0, v 1, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

/-- A point that a document states. -/
noncomputable def pointOf (x : Fin 3 → ℚ) : ℝ³ := WithLp.toLp 2 fun i => (x i : ℝ)

/-- **A round wall** of stiffness `k` and radius `W` about `o` with the cells inside, for the part
of a vector that reaches `across` it. -/
noncomputable def Surface.round (k W : ℝ) (o : ℝ³) (across : ℝ³ →L[ℝ] ℝ³) : Surface :=
  .ofEnds (roundPush k W o across) (roundTouch k W o across)

/-- **A flat wall** of stiffness `k` through `o`, whose normal points to the cells. -/
noncomputable def Surface.flat (k : ℝ) (o normal : ℝ³) : Surface :=
  .ofEnds (planePush k o (‖normal‖⁻¹ • normal)) (planeTouch k o (‖normal‖⁻¹ • normal))

/-- The unit vector along an axis, or against it. -/
noncomputable def axisVector (i : Fin 3) (sign : ℝ) : ℝ³ := EuclideanSpace.single i sign

/-- `κ`, how strongly an obstacle prefers the middle of a cell among points equally near. -/
noncomputable def middlePreference : ℝ := 1 / 1000

namespace Document.Wall

/-- **The surfaces of a wall** of stiffness `k`. -/
noncomputable def surfaces (k : Positive) : Wall → List Surface
  | .plane point normal => [.flat (k : ℚ) (pointOf point) (pointOf normal)]
  | .sphere center radius true =>
    [.round (k : ℚ) (radius : ℚ) (pointOf center) (.id ℝ ℝ³)]
  | .sphere center radius false =>
    [.ofObstacle (ballObstacle (pointOf center) (k := (k : ℚ)) (κ := middlePreference)
      (Rat.cast_pos.mpr k.2).le (by norm_num [middlePreference]) (Rat.cast_pos.mpr radius.2))]
  | .box center half true =>
    (List.finRange 3).flatMap fun i =>
      [.flat (k : ℚ) (pointOf center + axisVector i (-(half i : ℚ))) (axisVector i 1),
        .flat (k : ℚ) (pointOf center + axisVector i (half i : ℚ)) (axisVector i (-1))]
  | .box center half false =>
    [.ofObstacle (boxObstacle (pointOf center) (k := (k : ℚ)) (κ := middlePreference)
      (half := fun i => ((half i : ℚ) : ℝ)) (Rat.cast_pos.mpr k.2).le
      (by norm_num [middlePreference]) fun i => Rat.cast_pos.mpr (half i).2)]
  | .cylinder center radius halfHeight true =>
    [.round (k : ℚ) (radius : ℚ) (pointOf center) acrossVertical,
      .flat (k : ℚ) (pointOf center + axisVector 2 (-(halfHeight : ℚ))) (axisVector 2 1),
      .flat (k : ℚ) (pointOf center + axisVector 2 (halfHeight : ℚ)) (axisVector 2 (-1))]
  | .cylinder center radius halfHeight false =>
    [.ofObstacle (cylinderObstacle (pointOf center) (k := (k : ℚ)) (κ := middlePreference)
      (Rat.cast_pos.mpr k.2).le (by norm_num [middlePreference]) (Rat.cast_pos.mpr radius.2)
      (Rat.cast_pos.mpr halfHeight.2))]

variable {k : Positive}

/-- **The surfaces of a wall press.** -/
theorem presses_surfaces (wall : Wall) : ∀ surface ∈ wall.surfaces k, surface.Presses := by
  intro surface mem
  rcases wall with _ | ⟨_, _, _ | _⟩ | ⟨_, _, _ | _⟩ | ⟨_, _, _, _ | _⟩ <;>
    simp only [surfaces, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at mem
  · exact mem ▸ Surface.presses_ofEnds _ _
  · exact mem ▸ Surface.presses_ofObstacle _
  · exact mem ▸ Surface.presses_ofEnds _ _
  · exact mem ▸ Surface.presses_ofObstacle _
  · obtain ⟨_, _, rfl | rfl⟩ := mem <;> exact Surface.presses_ofEnds _ _
  · exact mem ▸ Surface.presses_ofObstacle _
  · rcases mem with rfl | rfl | rfl <;> exact Surface.presses_ofEnds _ _

/-- **The surfaces of a wall are regular**, where every round wall that holds cells is wider than
they are. -/
theorem isRegular_surfaces {thin thick : ℝ} (thin_pos : 0 < thin) (wall : Wall)
    (fits : ∀ W ∈ wall.bore, thick < ((W : ℚ) : ℝ)) :
    ∀ surface ∈ wall.surfaces k, surface.IsRegular thin thick := by
  have k_nonneg : (0 : ℝ) ≤ (k : ℚ) := (Rat.cast_pos.mpr k.2).le
  have flat (o normal : ℝ³) : (Surface.flat (k : ℚ) o normal).IsRegular thin thick :=
    Surface.isRegular_ofEnds thin_pos (isSteady_planePush thin_pos _ _ _)
      (Surface.isLinearPush_plane k_nonneg _ _) (isSteady_planeGap thin_pos _ _)
  have round (o : ℝ³) (across : ℝ³ →L[ℝ] ℝ³) {W : ℝ} (W_fits : thick < W) :
      (Surface.round (k : ℚ) W o across).IsRegular thin thick :=
    Surface.isRegular_ofEnds thin_pos (isSteady_roundPush thin_pos _ _ _ W_fits)
      (Surface.isLinearPush_round k_nonneg _ _ W_fits) (isSteady_roundGap thin_pos _ _ _)
  intro surface mem
  rcases wall with _ | ⟨_, _, _ | _⟩ | ⟨_, _, _ | _⟩ | ⟨_, _, _, _ | _⟩ <;>
    simp only [surfaces, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at mem
  · exact mem ▸ flat _ _
  · exact mem ▸ Surface.isRegular_ofObstacle thin_pos _
  · exact mem ▸ round _ _ (fits _ rfl)
  · exact mem ▸ Surface.isRegular_ofObstacle thin_pos _
  · obtain ⟨_, _, rfl | rfl⟩ := mem <;> exact flat _ _
  · exact mem ▸ Surface.isRegular_ofObstacle thin_pos _
  · rcases mem with rfl | rfl | rfl
    · exact round _ _ (fits _ rfl)
    · exact flat _ _
    · exact flat _ _

/-- **A flat wall is made of its contacts** with a cell, for a normal of any length. -/
theorem isMadeOfTouches_flat {thin thick : ℝ} (thin_pos : 0 < thin) {k : ℝ} (k_pos : 0 < k)
    (o normal : ℝ³) : (Surface.flat k o normal).IsMadeOfTouches thin thick := by
  have direction : ‖‖normal‖⁻¹ • normal‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  exact Surface.isMadeOfTouches_ofEnds (fun _ _ => rfl)
    (fun _ _ _ => force_planeTouch k_pos.le) (fun _ _ => rfl)
      (fun _ _ _ => isSound_planeTouch k_pos direction) (isSteady_planeGap thin_pos _ _)

/-- **The surfaces of a wall are made of their contacts** with a cell. -/
theorem isMadeOfTouches_surfaces {thin thick : ℝ} (thin_pos : 0 < thin) (wall : Wall) :
    ∀ surface ∈ wall.surfaces k, surface.IsMadeOfTouches thin thick := by
  have k_pos : (0 : ℝ) < (k : ℚ) := Rat.cast_pos.mpr k.2
  have flat := isMadeOfTouches_flat (thick := thick) thin_pos k_pos
  have round (o : ℝ³) (across : ℝ³ →L[ℝ] ℝ³) (W : ℝ) :
      (Surface.round (k : ℚ) W o across).IsMadeOfTouches thin thick :=
    Surface.isMadeOfTouches_ofEnds (fun _ _ => rfl)
      (fun _ _ _ => force_roundTouch k_pos.le) (fun _ _ => rfl)
      (fun _ _ _ => isSound_roundTouch k_pos) (isSteady_roundGap thin_pos _ _ _)
  intro surface mem
  rcases wall with _ | ⟨_, _, _ | _⟩ | ⟨_, _, _ | _⟩ | ⟨_, _, _, _ | _⟩ <;>
    simp only [surfaces, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at mem
  · exact mem ▸ flat _ _
  · exact mem ▸ Surface.isMadeOfTouches_ofObstacle thin_pos k_pos
  · exact mem ▸ round _ _ _
  · exact mem ▸ Surface.isMadeOfTouches_ofObstacle thin_pos k_pos
  · obtain ⟨_, _, rfl | rfl⟩ := mem <;> exact flat _ _
  · exact mem ▸ Surface.isMadeOfTouches_ofObstacle thin_pos k_pos
  · rcases mem with rfl | rfl | rfl
    · exact round _ _ _
    · exact flat _ _
    · exact flat _ _

end Document.Wall

/-! ### The contacts of a model -/

namespace Model

variable (model : Model)

/-- **The force between two cells**, by their strains. The sine from which two rods touch at one
place is a tenth, and so is the gap at which two cells that hold on to each other no longer
pull. -/
noncomputable def pairLaw (s other : Fin model.names.strains) : PairLaw where
  k := (model.mechanics.contactStiffness : ℚ)
  σ₀ := 1 / 10
  hold := min ((model.clinging s other : ℚ) : ℝ) ((model.mechanics.contactStiffness : ℚ) * (1 / 10))
  reach := 1 / 10
  k_nonneg := (Rat.cast_pos.mpr model.mechanics.contactStiffness.2).le
  hold_nonneg := le_min (by exact_mod_cast (model.clinging s other).2) (mul_nonneg
    (Rat.cast_pos.mpr model.mechanics.contactStiffness.2).le (by norm_num))
  hold_le := min_le_right _ _
  σ₀_pos := by norm_num

variable {model} in
/-- In a sound model two cells hold on to each other with the force that is stated. -/
theorem hold_pairLaw (sound : model.isSound) (s other : Fin model.names.strains) :
    (model.pairLaw s other).hold = ((model.clinging s other : ℚ) : ℝ) := by
  refine min_eq_left ?_
  have k_pos := model.mechanics.contactStiffness.2
  have stated (a b : Fin model.names.strains) (force : Positive)
      (states : (model.strain a).cohesion b = some force) :
      (force : ℚ) ≤ model.mechanics.contactStiffness * (1 / 10 : ℚ) := by
    have fact := (Option.all_eq_true _ _).mp ((facts sound).clings a b) force states
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fact
    linarith [fact.1.2]
  have whole : (model.clinging s other : ℚ) ≤
      model.mechanics.contactStiffness * (1 / 10 : ℚ) := by
    unfold clinging
    cases first : (model.strain s).cohesion other with
    | some force => exact stated s other force first
    | none =>
      cases second : (model.strain other).cohesion s with
      | some force => exact stated other s force second
      | none => exact mul_nonneg k_pos.le (by norm_num)
  have cast : ((model.clinging s other : ℚ) : ℝ) ≤
      ((model.mechanics.contactStiffness * (1 / 10 : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr whole
  refine cast.trans_eq ?_
  push_cast
  rfl

/-- **The joint between two cells**, by their strains. -/
noncomputable def jointLaw (s other : Fin model.names.strains) : JointLaw where
  k := (model.mechanics.contactStiffness : ℚ) / 10
  strength := min ((model.strain s).jointStrength : ℚ) ((model.strain other).jointStrength : ℚ)
  k_nonneg := div_nonneg (Rat.cast_pos.mpr model.mechanics.contactStiffness.2).le (by norm_num)
  strength_nonneg := le_min (by exact_mod_cast (model.strain s).jointStrength.2)
    (by exact_mod_cast (model.strain other).jointStrength.2)

/-- **How a link pulls** in a model. Where mechanics is off it carries nothing. -/
noncomputable def linkLaw : LinkLaw where
  k := (model.environment.adhesion.stiffness : ℚ)
  strength := if model.mechanics.enabled then ((model.environment.adhesion.strength : ℚ) : ℝ) else 0
  k_nonneg := (Rat.cast_pos.mpr model.environment.adhesion.stiffness.2).le
  strength_nonneg := by
    split_ifs
    exacts [by exact_mod_cast model.environment.adhesion.strength.2, le_rfl]

/-- **What pushes and pulls in a model.** -/
noncomputable def contacts : Contacts (Fin model.names.strains) :=
  if model.mechanics.enabled then
    { surfaces := match model.environment.device with
        | .substrate => [.flat (model.mechanics.wallStiffness : ℚ) 0 (axisVector 2 1)]
        | device => device.walls.flatMap (·.surfaces model.mechanics.wallStiffness)
      pair := model.pairLaw
      joint := model.jointLaw }
  else .none

/-- **How a load slows growth** in a model. -/
noncomputable def loadResponse : LoadResponse :=
  if model.mechanics.enabled then
    match model.mechanics.load with
    | .none => .none
    | .exponential sensitivity => .exponential (sensitivity : ℚ) (by exact_mod_cast sensitivity.2)
    | .linear free stall ordered => .linear free stall (Rat.cast_lt.mpr ordered)
  else .none

/-- No surface of a model pulls. -/
theorem presses_contacts : model.contacts.Presses := by
  intro surface mem
  unfold contacts at mem
  split_ifs at mem
  · dsimp only at mem
    split at mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      exact mem ▸ Surface.presses_ofEnds _ _
    · obtain ⟨wall, _, mem⟩ := List.mem_flatMap.mp mem
      exact wall.presses_surfaces surface mem
  · simp [Contacts.none] at mem

variable {model}

/-- **What pushes in a model is regular** among cells that fit its round walls. -/
theorem isRegular_contacts {thin thick : ℝ} (thin_pos : 0 < thin)
    (fits : ∀ wall ∈ model.environment.device.walls, ∀ W ∈ wall.bore, thick < ((W : ℚ) : ℝ)) :
    model.contacts.IsRegular thin thick := by
  intro surface mem
  unfold contacts at mem
  split_ifs at mem
  · dsimp only at mem
    split at mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      exact mem ▸ Surface.isRegular_ofEnds thin_pos (isSteady_planePush thin_pos _ _ _)
        (Surface.isLinearPush_plane (Rat.cast_pos.mpr model.mechanics.wallStiffness.2).le _ _)
        (isSteady_planeGap thin_pos _ _)
    · obtain ⟨wall, wall_mem, mem⟩ := List.mem_flatMap.mp mem
      exact wall.isRegular_surfaces thin_pos (fits wall wall_mem) surface mem
  · simp [Contacts.none] at mem

/-- **What pushes in a model is made of contacts.** -/
theorem isMadeOfTouches_contacts {thin thick : ℝ} (thin_pos : 0 < thin) :
    ∀ surface ∈ model.contacts.surfaces, surface.IsMadeOfTouches thin thick := by
  intro surface mem
  unfold contacts at mem
  split_ifs at mem
  · dsimp only at mem
    split at mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      exact mem ▸ Wall.isMadeOfTouches_flat thin_pos
        (Rat.cast_pos.mpr model.mechanics.wallStiffness.2) _ _
    · obtain ⟨wall, _, mem⟩ := List.mem_flatMap.mp mem
      exact wall.isMadeOfTouches_surfaces thin_pos surface mem
  · simp [Contacts.none] at mem

/-- **The response to a load has no jump.** -/
theorem exists_loadResponse_sub_le (model : Model) : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' →
    |model.loadResponse F - model.loadResponse F'| ≤ K * |F - F'| := by
  have none : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' →
      |LoadResponse.none F - LoadResponse.none F'| ≤ K * |F - F'| :=
    ⟨0, le_rfl, fun F F' _ _ => by simp [LoadResponse.none]⟩
  unfold loadResponse
  split_ifs
  · cases model.mechanics.load with
    | none => exact none
    | exponential sensitivity =>
      have s_nonneg : (0 : ℝ) ≤ (sensitivity : ℚ) := by exact_mod_cast sensitivity.2
      refine ⟨(sensitivity : ℚ), s_nonneg, fun F F' F_nonneg F'_nonneg => ?_⟩
      change |Real.exp (-(((sensitivity : ℚ) : ℝ) * F)) -
        Real.exp (-(((sensitivity : ℚ) : ℝ) * F'))| ≤ _
      have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.exp) (C := 1)
        (s := Set.Iic 0) (x := -(((sensitivity : ℚ) : ℝ) * F'))
        (y := -(((sensitivity : ℚ) : ℝ) * F))
        (fun x _ => Real.differentiableAt_exp) (fun x x_mem => by
          rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos x).le]
          exact Real.exp_le_one_iff.mpr x_mem) (convex_Iic 0)
        (neg_nonpos.mpr (mul_nonneg s_nonneg F'_nonneg))
        (neg_nonpos.mpr (mul_nonneg s_nonneg F_nonneg))
      rw [one_mul, neg_sub_neg, ← mul_sub, norm_mul, Real.norm_of_nonneg s_nonneg] at key
      rw [abs_sub_comm F]
      exact key
    | linear free stall ordered =>
      have range_pos : (0 : ℝ) < stall - free := sub_pos.mpr (Rat.cast_lt.mpr ordered)
      refine ⟨((stall : ℝ) - free)⁻¹, by positivity, fun F F' _ _ => ?_⟩
      change |max 0 (min 1 (((stall : ℝ) - F) / (stall - free))) -
        max 0 (min 1 (((stall : ℝ) - F') / (stall - free)))| ≤ _
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div,
        abs_of_pos range_pos, sub_sub_sub_cancel_left, abs_sub_comm, div_eq_inv_mul]
  · exact none

end Model

end MicroSimulator
