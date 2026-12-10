module

public import MicroSimulator.Spec.Flow.WallShear /- Spec.Flow.wallShear -/
public import Mathlib.Analysis.Real.Sqrt /- Real.sqrt -/
public import Mathlib.Data.Rat.Cast.Order /- Rat.cast_max, Rat.cast_pos -/
public import Mathlib.Data.Rat.Sqrt /- Rat.sqrt -/

/-!
# The properties of the wall shear stress

No `Scheme` module states the wall shear stress: the engine reports it, and the solvers do not
read it. This module proves of `Spec.Flow.wallShear`, over `ℝ` with the root `Real.sqrt`, the
properties a reader of the report relies on:

* it is not negative, and it is zero on a solid site and on a site with no wall beside it;
* it is the largest stress of the walls beside a site: no wall's stress exceeds it, and it is
  the stress of one of them, or zero;
* it is zero where the fluid at a site's center is at rest;
* it scales with the velocity as `|c|`, for every `c ≠ 0`, so reversing the flow leaves it
  unchanged, and with the viscosity linearly.

The scaling by `c ≠ 0` keeps every wall in its place, since an exterior face carries no velocity
after the scaling exactly when it carried none before.

The oracle evaluates the specification over `ℚ`, with the root `Rat.sqrt`. `wallShear_ratCast`
proves that this is the value over `ℝ` at the same inputs, wherever each sum of squares whose
root a site may take is the square of a rational, `IsSquareSums`. The oracle refuses a case in
which a fluid site fails it, so the exact values of its fixture are those of the specification
over `ℝ`.
-/

@[expose] public section

namespace MicroSimulator

namespace Theory.Flow

open Spec.Flow _root_.MicroSimulator.Lattice

/-- Every direction is among the kernels' six. -/
theorem mem_directions (d : Direction) : d ∈ directions := by
  revert d
  decide

section Largest

variable {K : Type*} [LinearOrder K] {β : Type*} (p : β → Prop) [DecidablePred p] (g : β → K)

/-- A fold that keeps the largest of the values `g d` at which `p d` holds never falls below
where it starts. -/
private theorem le_foldl_max (l : List β) (x : K) :
    x ≤ l.foldl (fun y d => if p d then max y (g d) else y) x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons d l ih =>
    refine le_trans ?_ (ih _)
    dsimp only
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

/-- A fold that keeps the largest of the values `g d` at which `p d` holds reaches each of
them. -/
private theorem le_foldl_max_of_mem (l : List β) (x : K) {d : β} (mem : d ∈ l) (holds : p d) :
    g d ≤ l.foldl (fun y e => if p e then max y (g e) else y) x := by
  induction l generalizing x with
  | nil => cases mem
  | cons e l ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · refine le_trans ?_ (le_foldl_max p g l _)
      simp only [holds, ↓reduceIte]
      exact le_max_right _ _
    · exact ih _ mem

/-- A fold that keeps the largest of the values `g d` at which `p d` holds ends where it
starts, or at one of them. -/
private theorem foldl_max_cases (l : List β) (x : K) :
    l.foldl (fun y d => if p d then max y (g d) else y) x = x ∨
      ∃ d ∈ l, p d ∧ l.foldl (fun y e => if p e then max y (g e) else y) x = g d := by
  induction l generalizing x with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rcases ih (if p d then max x (g d) else x) with same | ⟨e, mem, holds, value⟩
    · rw [same]
      split_ifs with holds
      · rcases max_choice x (g d) with left | right
        · exact Or.inl left
        · exact Or.inr (Or.inl ⟨holds, right⟩)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨e, mem, holds, value⟩)

/-- A fold carried by a map: where each step commutes with `f`, the fold from `f x` is `f` of the
fold from `x`. -/
private theorem foldl_map {α γ : Type*} (f : α → γ) (F : γ → β → γ) (G : α → β → α) (l : List β)
    (x : α) (y : γ) (start : y = f x) (step : ∀ z d, F (f z) d = f (G z d)) :
    l.foldl F y = f (l.foldl G x) := by
  subst start
  exact List.foldl_hom f step

end Largest

section Real

variable (grid : Grid ℝ) (velocity : FaceField grid.shape ℝ) (fluid : SiteField grid.shape Bool)
  (periodic : Fin 3 → Bool) (viscosity : ℝ) (reach : SiteField grid.shape ℝ)
  (i : grid.shape.Sites)

/-- **A step of the wall shear** keeps the largest stress of the directions along an axis more
than one site deep at which a wall stands. -/
theorem shearStep_eq :
    shearStep grid Real.sqrt velocity fluid periodic viscosity reach i =
      fun largest d =>
        if grid.shape.dim d.1 ≠ 1 ∧ isWall grid velocity fluid periodic i d = true then
          max largest (wallStress grid Real.sqrt velocity viscosity reach i d)
        else largest := by
  funext largest d
  unfold shearStep
  by_cases deep : grid.shape.dim d.1 = 1
  · simp [deep]
  · by_cases wall : isWall grid velocity fluid periodic i d = true <;> simp [deep, wall]

/-- **The wall shear stress of a fluid site** is the fold of the largest stress of a wall. -/
theorem wallShear_of_fluid (is_fluid : fluid i = true) :
    wallShear grid Real.sqrt velocity fluid periodic viscosity reach i =
      directions.foldl (fun largest d =>
        if grid.shape.dim d.1 ≠ 1 ∧ isWall grid velocity fluid periodic i d = true then
          max largest (wallStress grid Real.sqrt velocity viscosity reach i d)
        else largest) 0 := by
  simp only [wallShear, is_fluid, ↓reduceIte, shearStep_eq]

/-- **The wall shear stress of a solid site is zero.** -/
theorem wallShear_of_solid (solid : fluid i = false) :
    wallShear grid Real.sqrt velocity fluid periodic viscosity reach i = 0 := by
  simp [wallShear, solid]

/-- **The wall shear stress is not negative.** -/
theorem wallShear_nonneg :
    0 ≤ wallShear grid Real.sqrt velocity fluid periodic viscosity reach i := by
  by_cases is_fluid : fluid i = true
  · rw [wallShear_of_fluid _ _ _ _ _ _ _ is_fluid]
    exact le_foldl_max
      (fun d => grid.shape.dim d.1 ≠ 1 ∧ isWall grid velocity fluid periodic i d = true)
      (wallStress grid Real.sqrt velocity viscosity reach i) directions 0
  · rw [wallShear_of_solid _ _ _ _ _ _ _ (by simpa using is_fluid)]

/-- **No wall's stress exceeds the wall shear stress** of a fluid site. -/
theorem wallStress_le_wallShear (is_fluid : fluid i = true) (d : Direction)
    (deep : grid.shape.dim d.1 ≠ 1) (wall : isWall grid velocity fluid periodic i d = true) :
    wallStress grid Real.sqrt velocity viscosity reach i d ≤
      wallShear grid Real.sqrt velocity fluid periodic viscosity reach i := by
  rw [wallShear_of_fluid _ _ _ _ _ _ _ is_fluid]
  exact le_foldl_max_of_mem
    (fun d => grid.shape.dim d.1 ≠ 1 ∧ isWall grid velocity fluid periodic i d = true)
    (wallStress grid Real.sqrt velocity viscosity reach i) directions 0 (mem_directions d)
    ⟨deep, wall⟩

/-- **The wall shear stress is the stress of a wall, or zero.** -/
theorem wallShear_eq_zero_or_wallStress :
    wallShear grid Real.sqrt velocity fluid periodic viscosity reach i = 0 ∨
      ∃ d, grid.shape.dim d.1 ≠ 1 ∧ isWall grid velocity fluid periodic i d = true ∧
        wallShear grid Real.sqrt velocity fluid periodic viscosity reach i =
          wallStress grid Real.sqrt velocity viscosity reach i d := by
  by_cases is_fluid : fluid i = true
  · rw [wallShear_of_fluid _ _ _ _ _ _ _ is_fluid]
    rcases foldl_max_cases
        (fun d => grid.shape.dim d.1 ≠ 1 ∧ isWall grid velocity fluid periodic i d = true)
        (wallStress grid Real.sqrt velocity viscosity reach i) directions 0 with
      zero | ⟨d, _, holds, value⟩
    · exact Or.inl zero
    · exact Or.inr ⟨d, holds.1, holds.2, value⟩
  · exact Or.inl (wallShear_of_solid _ _ _ _ _ _ _ (by simpa using is_fluid))

/-- **The wall shear stress is zero where no wall stands** beside a site, along any axis more
than one site deep. -/
theorem wallShear_eq_zero_of_no_wall
    (no_wall : ∀ d, grid.shape.dim d.1 ≠ 1 → isWall grid velocity fluid periodic i d = false) :
    wallShear grid Real.sqrt velocity fluid periodic viscosity reach i = 0 := by
  rcases wallShear_eq_zero_or_wallStress grid velocity fluid periodic viscosity reach i with
    zero | ⟨d, deep, wall, _⟩
  · exact zero
  · simp [no_wall d deep] at wall

/-- **The wall shear stress is zero where the fluid at a site's center is at rest.** -/
theorem wallShear_eq_zero_of_center
    (rest : ∀ component, center grid velocity i component = 0) :
    wallShear grid Real.sqrt velocity fluid periodic viscosity reach i = 0 := by
  rcases wallShear_eq_zero_or_wallStress grid velocity fluid periodic viscosity reach i with
    zero | ⟨d, _, _, value⟩
  · exact zero
  · rw [value]
    have tangential : tangentialSquare grid velocity i d.1 = 0 := by
      simp [tangentialSquare, rest]
    have whole : wholeSquare grid velocity i = 0 := by
      simp [wholeSquare, rest]
    unfold wallStress
    split_ifs <;> simp [tangential, whole]

/-- The velocity at a site's center scales with the velocities of the faces. -/
theorem center_mul (c : ℝ) (component : Fin 3) :
    center grid (fun k f => c * velocity k f) i component =
      c * center grid velocity i component := by
  simp only [center]
  ring

/-- The square of the tangential velocity scales as `c²`. -/
theorem tangentialSquare_mul (c : ℝ) (normal : Fin 3) :
    tangentialSquare grid (fun k f => c * velocity k f) i normal =
      (c * c) * tangentialSquare grid velocity i normal := by
  simp only [tangentialSquare, List.foldl_cons, List.foldl_nil, center_mul]
  split_ifs <;> ring

/-- The square of the whole velocity scales as `c²`. -/
theorem wholeSquare_mul (c : ℝ) :
    wholeSquare grid (fun k f => c * velocity k f) i = (c * c) * wholeSquare grid velocity i := by
  simp only [wholeSquare, center_mul]
  ring

/-- A wall stands where it stood after the velocities are scaled by `c ≠ 0`. -/
theorem isWall_mul {c : ℝ} (nonzero : c ≠ 0) (d : Direction) :
    isWall grid (fun k f => c * velocity k f) fluid periodic i d =
      isWall grid velocity fluid periodic i d := by
  unfold isWall
  cases shift i d.1 d.2 <;> simp [nonzero]

/-- The stress of a wall scales as `|c|`. -/
theorem wallStress_mul (c : ℝ) (d : Direction) :
    wallStress grid Real.sqrt (fun k f => c * velocity k f) viscosity reach i d =
      |c| * wallStress grid Real.sqrt velocity viscosity reach i d := by
  have root : ∀ s, Real.sqrt (c * c * s) = |c| * Real.sqrt s := fun s => by
    rw [Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]
  unfold wallStress
  split_ifs
  · rw [wholeSquare_mul, root]
    ring
  · rw [tangentialSquare_mul, root]
    ring

/-- **The wall shear stress scales with the velocity** as `|c|`, for every `c ≠ 0`. -/
theorem wallShear_mul {c : ℝ} (nonzero : c ≠ 0) :
    wallShear grid Real.sqrt (fun k f => c * velocity k f) fluid periodic viscosity reach i =
      |c| * wallShear grid Real.sqrt velocity fluid periodic viscosity reach i := by
  by_cases is_fluid : fluid i = true
  · rw [wallShear_of_fluid _ _ _ _ _ _ _ is_fluid, wallShear_of_fluid _ _ _ _ _ _ _ is_fluid]
    refine foldl_map (fun x => |c| * x) _ _ directions 0 0 (by simp) fun x d => ?_
    simp only [isWall_mul _ _ _ _ _ nonzero, wallStress_mul]
    split_ifs
    · exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm
    · rfl
  · simp [wallShear_of_solid _ _ _ _ _ _ _ (by simpa using is_fluid)]

/-- **Reversing the flow leaves the wall shear stress unchanged.** -/
theorem wallShear_neg :
    wallShear grid Real.sqrt (fun k f => -velocity k f) fluid periodic viscosity reach i =
      wallShear grid Real.sqrt velocity fluid periodic viscosity reach i := by
  have reversed := wallShear_mul grid velocity fluid periodic viscosity reach i
    (c := -1) (by norm_num)
  simpa using reversed

/-- The stress of a wall is linear in the viscosity. -/
theorem wallStress_viscosity (d : Direction) :
    wallStress grid Real.sqrt velocity viscosity reach i d =
      viscosity * wallStress grid Real.sqrt velocity 1 reach i d := by
  unfold wallStress
  split_ifs <;> ring

/-- **The wall shear stress is linear in the viscosity**, where the viscosity is not
negative. -/
theorem wallShear_viscosity (viscosity_nonneg : 0 ≤ viscosity) :
    wallShear grid Real.sqrt velocity fluid periodic viscosity reach i =
      viscosity * wallShear grid Real.sqrt velocity fluid periodic 1 reach i := by
  by_cases is_fluid : fluid i = true
  · rw [wallShear_of_fluid _ _ _ _ _ _ _ is_fluid, wallShear_of_fluid _ _ _ _ _ _ _ is_fluid]
    refine foldl_map (fun x => viscosity * x) _ _ directions 0 0 (by simp) fun x d => ?_
    rw [wallStress_viscosity grid velocity viscosity reach i d]
    split_ifs
    · exact (mul_max_of_nonneg _ _ viscosity_nonneg).symm
    · rfl
  · simp [wallShear_of_solid _ _ _ _ _ _ _ (by simpa using is_fluid)]

end Real

section Rational

/-- **The grid over `ℝ`** of a grid over `ℚ`: the same shape, and each spacing cast. -/
abbrev realGrid (grid : Grid ℚ) : Grid ℝ where
  shape := grid.shape
  spacing axis := grid.spacing axis

variable (grid : Grid ℚ) (velocity : FaceField grid.shape ℚ) (fluid : SiteField grid.shape Bool)
  (periodic : Fin 3 → Bool) (viscosity : ℚ) (reach : SiteField grid.shape ℚ)
  (i : grid.shape.Sites)

/-- **The sums of squares at a site are squares**: each sum of squares whose root the wall shear
stress of the site may take is the square of a rational. -/
structure IsSquareSums : Prop where
  /-- the square of the tangential velocity, for a wall along each axis, is a square -/
  tangential : ∀ normal, IsSquare (tangentialSquare grid velocity i normal)
  /-- the square of the whole velocity is a square -/
  whole : IsSquare (wholeSquare grid velocity i)

/-- **`Rat.sqrt` is the root over `ℝ`** of the square of a rational. -/
theorem sqrt_ratCast {s : ℚ} (square : IsSquare s) : Real.sqrt (s : ℝ) = (Rat.sqrt s : ℝ) := by
  obtain ⟨r, rfl⟩ := square
  rw [Rat.sqrt_eq, Rat.cast_mul, Real.sqrt_mul_self_eq_abs, Rat.cast_abs]

/-- The velocity at a site's center over `ℚ`, cast, is the one over `ℝ`. -/
theorem center_ratCast (component : Fin 3) :
    ((center grid velocity i component : ℚ) : ℝ) =
      center (realGrid grid) (fun k f => (velocity k f : ℝ)) i component := by
  simp only [center, half]
  push_cast
  rfl

/-- The square of the tangential velocity over `ℚ`, cast, is the one over `ℝ`. -/
theorem tangentialSquare_ratCast (normal : Fin 3) :
    ((tangentialSquare grid velocity i normal : ℚ) : ℝ) =
      tangentialSquare (realGrid grid) (fun k f => (velocity k f : ℝ)) i normal := by
  simp only [tangentialSquare, List.foldl_cons, List.foldl_nil, ← center_ratCast]
  split_ifs <;> push_cast <;> rfl

/-- The square of the whole velocity over `ℚ`, cast, is the one over `ℝ`. -/
theorem wholeSquare_ratCast :
    ((wholeSquare grid velocity i : ℚ) : ℝ) =
      wholeSquare (realGrid grid) (fun k f => (velocity k f : ℝ)) i := by
  simp only [wholeSquare, ← center_ratCast]
  push_cast
  rfl

/-- A wall stands over `ℝ` where it stands over `ℚ`. -/
theorem isWall_ratCast (d : Direction) :
    isWall (realGrid grid) (fun k f => (velocity k f : ℝ)) fluid periodic i d =
      isWall grid velocity fluid periodic i d := by
  unfold isWall
  cases shift i d.1 d.2 <;> simp

/-- The stress of a wall over `ℚ`, cast, is the one over `ℝ`, where the sums of squares are
squares. -/
theorem wallStress_ratCast (squares : IsSquareSums grid velocity i) (d : Direction) :
    ((wallStress grid Rat.sqrt velocity viscosity reach i d : ℚ) : ℝ) =
      wallStress (realGrid grid) Real.sqrt (fun k f => (velocity k f : ℝ)) viscosity
        (fun j => (reach j : ℝ)) i d := by
  unfold wallStress
  dsimp only
  have reach_pos : (0 : ℝ) < (reach i : ℝ) ↔ 0 < reach i := Rat.cast_pos
  by_cases positive : (shift i d.1 d.2).isSome = true ∧ 0 < reach i
  · have positive' : (shift i d.1 d.2).isSome = true ∧ (0 : ℝ) < (reach i : ℝ) :=
      ⟨positive.1, reach_pos.mpr positive.2⟩
    rw [ite_eq_left positive, ite_eq_left positive', ← wholeSquare_ratCast,
      sqrt_ratCast squares.whole]
    push_cast
    rfl
  · have positive' : ¬ ((shift i d.1 d.2).isSome = true ∧ (0 : ℝ) < (reach i : ℝ)) := by
      rwa [reach_pos]
    rw [ite_eq_right positive, ite_eq_right positive', ← tangentialSquare_ratCast,
      sqrt_ratCast (squares.tangential d.1)]
    push_cast
    rfl

/-- **The wall shear stress over `ℚ` is the one over `ℝ`**, at a site where the sums of squares
are squares or that is solid: the oracle's exact values are the specification's. -/
theorem wallShear_ratCast (squares : fluid i = true → IsSquareSums grid velocity i) :
    ((wallShear grid Rat.sqrt velocity fluid periodic viscosity reach i : ℚ) : ℝ) =
      wallShear (realGrid grid) Real.sqrt (fun k f => (velocity k f : ℝ)) fluid periodic viscosity
        (fun j => (reach j : ℝ)) i := by
  unfold wallShear
  by_cases is_fluid : fluid i = true
  · rw [ite_eq_left is_fluid, ite_eq_left is_fluid]
    refine (foldl_map (fun x : ℚ => (x : ℝ)) _ _ directions 0 0 (by simp) fun x d => ?_).symm
    unfold shearStep
    rw [isWall_ratCast]
    split_ifs
    · rfl
    · rw [Rat.cast_max, wallStress_ratCast _ _ _ _ _ (squares is_fluid)]
    · rfl
  · simp [is_fluid]

end Rational

end Theory.Flow

end MicroSimulator
