import MicroSimulator

/-!
# The hypotheses can be met

A theorem whose hypotheses no case satisfies is true and says nothing. Each example here builds a
case that satisfies those of a main theorem.
-/

open MicroSimulator Matrix

/-! ## Cells and transport -/

/-- A rod along the first axis, four radii long. -/
noncomputable def rod : Rod where
  x := 0
  p := EuclideanSpace.single 0 1
  l := 4
  r := 1
  unit_p := by simp
  l_nonneg := by norm_num
  r_pos := one_pos

/-- It has room to divide in the middle. -/
noncomputable example : Division rod where
  α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num
  long_enough := by norm_num [rod]

/-- Two sites that share a face, with no flow and no loss. -/
def twoSites : TransportGrid Bool where
  k i j := if i = j then 0 else 1
  u _ _ := 0
  lam _ := 0
  k_symm i j := by simp [eq_comm]
  k_nonneg i j := by split_ifs <;> norm_num
  u_antisymm _ _ := neg_zero.symm
  lam_nonneg _ := le_rfl

/-- A backward Euler step of it: a third of what one site holds crosses to the other. -/
example : twoSites.IsBackwardEuler 1 (fun i => if i then 1 else 0) 0
    (fun i => if i then 2 / 3 else 1 / 3) := by
  intro i
  cases i <;> norm_num [twoSites, TransportGrid.rate, TransportGrid.upwindFlux]

/-! ## Flow -/

/-- Any grid whose faces are dragged has one flow for every forcing, whatever its walls. -/
example (g : FluidGrid ℝ) (f : g.shape.Face → ℝ) :
    ∃! u, ∃ p, g.A 1 *ᵥ u + g.G *ᵥ p = f ∧ g.D *ᵥ u = 0 :=
  FluidGrid.existsUnique_flow
    (fun x => add_nonneg (FluidGrid.hold_nonneg x) (by unfold FluidGrid.dragOn; split_ifs <;> simp))
    (FluidGrid.isHeld_of_drag_pos fun _ => one_pos) f
