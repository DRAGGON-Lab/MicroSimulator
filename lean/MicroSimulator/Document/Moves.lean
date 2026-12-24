module

public import MicroSimulator.Document.Production /- isRegular_of_isSound, Bears -/
public import MicroSimulator.Mechanics.PushedColony /- Contacts.exists_norm_drift_le -/

/-!
# How the cells of a document move

The fluid of a covered document is at rest, and its cells do not swim, so a cell moves only where
its contacts push it. This module states its velocity, its turn, and how fast its load presses it
shorter as functions of the posture of the colony, `Model.drifting`, `Model.rotating`, and
`Model.shortening`, and shows that they are those of the coupled model.

A colony that pushes spreads. The force on a cell is at most a multiple of one more than how far out
the colony lies and how many cells it has, and both are at most a multiple of its reach. So the
reach grows no faster than a multiple of `1 + reach`, which is what `Model.production` counts for a
model with mechanics, and `Model.exists_drifting_le` proves.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator

open Document Monomial

/-- A kernel reads nothing where nothing is. -/
theorem Kernel.read_zero {σ : Type*} {device : Device σ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (kernel : Kernel device) (rod : Rod) :
    kernel.read rod ((0 : Lp F 2 device.volume) : ℝ³ → F) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero F 2 device.volume] with x zero
  change kernel.w rod x • (0 : Lp F 2 device.volume) x = 0
  rw [zero, Pi.zero_apply, smul_zero]

namespace Model

variable {model : Model} (now : model.Posture) (i : now.alive)

/-- **The velocity of a cell** that its contacts push, zero for one that is held in place. -/
noncomputable def drifting : ℝ³ :=
  if (now.cell i).mark.fixed then 0 else
  drift (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (now.rod i).place
    (now.g i)

/-- **How fast its axis turns.** -/
noncomputable def rotating : ℝ³ :=
  if (now.cell i).mark.fixed then 0 else
  turn (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (now.rod i).place
    (now.g i)

/-- **How fast its load presses it shorter.** -/
noncomputable def shortening : ℝ :=
  press (model.environment.viscosity : ℚ) (model.mechanics.axialStiffness : ℚ) (now.rod i).place
    (now.cell i).C (now.g i)

/-! ### They are those of the coupled model -/

section Instant

variable (now : Instant model.device (Fin model.names.signals) (Fin model.names.species)
  (Mark model.names)) (i : now.alive)

/-- The load presses a cell of the coupled model so. -/
theorem yielding_eq : model.coupled.yielding now i = shortening (model := model) now.toPosture i :=
  rfl

/-- A cell of the coupled model moves so in fluid at rest. -/
theorem velocity_eq (still : now.u = 0) :
    model.coupled.velocity now i = drifting (model := model) now.toPosture i := by
  unfold CoupledModel.velocity drifting
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  have rest : model.coupled.dragKernel.read (now.rod i) now.u.fst = 0 := by
    rw [still]
    exact Kernel.read_zero _ _
  unfold CoupledModel.balance
  rw [rest]
  have none : ((model.coupled.resistance now i).balance 0 (now.g i).F).swimming
      (model.coupled.rules.swimming (model.coupled.reading now i)) =
        (model.coupled.resistance now i).balance 0 (now.g i).F := by
    change DragBalance.swimming _ 0 = _
    unfold DragBalance.swimming
    rw [zero_smul, add_zero]
  rw [none, Resistance.v_balance, map_zero, map_zero, add_zero]
  rfl

/-- It turns so. -/
theorem turning_eq (still : now.u = 0) :
    model.coupled.turning now i = rotating (model := model) now.toPosture i := by
  unfold CoupledModel.turning rotating
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  have rest : model.coupled.dragKernel.read (now.rod i) now.u.snd = 0 := by
    rw [still]
    exact Kernel.read_zero _ _
  have none : jefferyRate (now.rod i).a (0 : VelocityGradient).toMap (now.rod i).p = 0 := by
    have none : (0 : VelocityGradient).toMap = 0 := by
      ext1 v
      simp [VelocityGradient.toMap]
    simp [jefferyRate, rotationRate, strainRate, none]
  rw [rest, none, smul_zero, zero_add]
  rfl

end Instant

/-! ### How fast a colony spreads -/

variable {now} {limits : model.Limits} {reach : ℝ}

/-- The places of a colony in range lie within its reach. -/
theorem InRange.places_mem (within : InRange limits reach now.toState) (bears : model.Bears now) :
    (fun i => (now.rod i).place) ∈
      coloniesWithin now.alive limits.thinnest limits.thickest reach := by
  intro i
  have far := within.place_le i
  have longest := limits.longest_nonneg
  have x_nonneg := norm_nonneg (now.cell i).rest.x
  have r_pos := (now.cell i).rest.r_pos
  have l_nonneg := (now.cell i).rest.l_nonneg
  have l_le := (within.orderly.pressed i).l_le
  unfold Rod.L at far
  change (now.rod i).place ∈ _
  rw [bears.rod_eq i]
  refine ⟨?_, (now.cell i).rest.unit_p.le, ⟨(now.cell i).pressed.l_nonneg, ?_⟩,
    within.orderly.thick i, (within.greatest_radius i).trans (limits.le_thickest _)⟩
  · change ‖(now.cell i).rest.x‖ ≤ reach
    linarith
  · change (now.cell i).pressed.l ≤ reach
    linarith

/-- A colony has at most as many cells as fit its biomass. -/
theorem InRange.card_le (within : InRange limits reach now.toState) :
    (now.alive.card : ℝ) ≤ reach / (2 * limits.thinnest) := by
  have thin := limits.thinnest_pos
  rw [le_div_iff₀ (by positivity)]
  have mass := (within.orderly.card_le thin).trans within.biomass_le
  have pos : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  linarith

/-- A cell stays where nothing pushes. -/
theorem drifting_eq_zero (none : model.mechanics.enabled = false) (bears : model.Bears now)
    (i : now.alive) : drifting now i = 0 := by
  unfold drifting
  rw [bears.forces_eq i, contacts_eq_none model none, Contacts.on_none, drift_zero, ite_self]

variable (limits) in
/-- **The cells of a colony spread** no faster than the check says. -/
theorem exists_drifting_le (sound : model.isSound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
        ‖fun i => drifting now i‖ ≤ C * total (model.production .colony)
          (census now.toState reach) := by
  cases pushes : model.mechanics.enabled with
  | false =>
    refine ⟨0, le_rfl, fun reach now range bears => ?_⟩
    rw [zero_mul, funext (drifting_eq_zero pushes bears)]
    exact norm_zero.le
  | true =>
    have thin := limits.thinnest_pos
    have friction_nonneg : (0 : ℝ) ≤ (model.environment.friction : ℚ) := by
      exact_mod_cast model.environment.friction.2
    obtain ⟨A, A_nonneg, drift_le⟩ := Contacts.exists_norm_drift_le
      (Rat.cast_pos.mpr model.environment.viscosity.2) friction_nonneg thin
        (isRegular_of_isSound sound limits)
    refine ⟨A * (1 + 1 / (2 * limits.thinnest)), by positivity, fun reach now range bears => ?_⟩
    have reach_nonneg := range.reach_nonneg
    have census_nonneg := range.census_nonneg
    have spreads : 1 + reach ≤ total (model.production .colony) (census now.toState reach) := by
      unfold production
      rw [ite_eq_left pushes]
      simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, value_zero, value_of, add_zero]
      exact le_add_of_nonneg_left (total_nonneg census_nonneg)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity)
      (total_nonneg census_nonneg))).mpr fun i => ?_
    have slow := drift_le reach _ (range.places_mem bears) i
    rw [← bears.forces_eq i, Fintype.card_coe] at slow
    have held : ‖drifting now i‖ ≤ ‖drift (model.environment.viscosity : ℚ)
        (model.environment.friction : ℚ) (now.rod i).place (now.g i)‖ := by
      unfold drifting
      split_ifs
      · exact norm_zero.trans_le (norm_nonneg _)
      · exact le_rfl
    refine held.trans (slow.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left spreads
      (by positivity))) A_nonneg
    have cells := range.card_le
    have split : (1 + 1 / (2 * limits.thinnest)) * (1 + reach) =
        1 + reach + (reach / (2 * limits.thinnest) + 1 / (2 * limits.thinnest)) := by ring
    have positive : 0 ≤ 1 / (2 * limits.thinnest) := by positivity
    linarith

end Model

end MicroSimulator
