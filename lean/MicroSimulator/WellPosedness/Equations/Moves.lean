module

public import MicroSimulator.WellPosedness.Boundedness.Production /- isRegular_of_isSound, Bears -/
public import MicroSimulator.Mechanics.PushedColony /- Contacts.exists_norm_drift_le -/

/-!
# How the cells of a document move

A cell moves where the fluid carries it, where its contacts push it, and along its axis where it
swims. The fluid moves alike everywhere, so it turns no cell. This module states the
velocity of a cell, its turn, and how fast its load presses it shorter as functions of the posture
of the colony, `Model.drifting`, `Model.rotating`, and `Model.shortening`, and shows that they are
those of the coupled model.

A colony that pushes spreads. The force on a cell is at most a multiple of one more than how far out
the colony lies and how many cells it has, and both are at most a multiple of its reach. The fluid
adds at most three times its own speed, which has a bound, and a cell that swims adds three times
the speed at which it does. So the reach grows no faster than a multiple of `1 + reach` and of the
speeds, which is what `Model.production` counts for a model with mechanics, and
`Model.exists_drifting_le` proves.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} (now : model.Posture) (i : now.alive)

/-- **The velocity that carries a cell**: that of the fluid, and its own along its axis. The thrust
of a cell that swims moves it as fluid of that velocity would. -/
noncomputable def carrying : ℝ³ :=
  model.current now.t + swimmingOf now i • (now.rod i).p

/-- **The velocity of a cell** that swims, that the fluid carries, and that its contacts push, zero
for one that is held in place. -/
noncomputable def drifting : ℝ³ :=
  if model.holds (now.cell i).mark then 0 else
  drift (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (now.rod i).place
    (carrying now i) (now.g i)

/-- **How fast its axis turns.** -/
noncomputable def rotating : ℝ³ :=
  if model.holds (now.cell i).mark then 0 else
  turn (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (now.rod i).place
    (now.g i)

/-- **How fast its load presses it shorter.** -/
noncomputable def shortening : ℝ :=
  press (model.environment.viscosity : ℚ) (model.mechanics.axialStiffness : ℚ) (now.rod i).place
    (now.cell i).C (now.g i)

/-! ### They are those of the coupled model -/

section Instant

variable (now : Instant model.device (Fin model.names.signals) (Fin model.names.species)
  model.names.Chance (Mark model.names)) (i : now.alive)

/-- The load presses a cell of the coupled model so. -/
theorem yielding_eq : model.coupled.yielding now i = shortening (model := model) now.toPosture i :=
  rfl

/-- **A cell reads the velocity of fluid that moves alike everywhere.** -/
theorem read_current (rod : Rod) (t : ℝ) : model.coupled.dragKernel.read rod
    (model.device.uniformVelocity (model.current t)).fst = model.current t := by
  have same : model.coupled.dragKernel.read rod
      (model.device.uniformVelocity (model.current t)).fst =
        ∫ x in model.device.Ω, model.coupled.dragKernel.w rod x • model.current t := by
    refine integral_congr_ae ?_
    filter_upwards [model.coeFn_uniformVelocity_current t] with x same
    rw [same]
  rw [same, integral_smul_const]
  refine (congrArg (· • model.current t) ?_).trans (one_smul ℝ _)
  exact Kernel.setIntegral_tent model.device model.environment.device.region.nearest
    model.environment.device.region.nearest_mem (fun _ => (model.flowFeedback.averagingRadius : ℚ))
      (fun _ => Rat.cast_pos.mpr model.flowFeedback.averagingRadius.2) rod

/-- A cell of the coupled model moves so. -/
theorem velocity_eq (flowing : now.u = model.device.uniformVelocity (model.current now.t)) :
    model.coupled.velocity now i = drifting (model := model) now.toPosture i := by
  unfold CoupledModel.velocity drifting
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  unfold CoupledModel.balance
  rw [flowing, read_current]
  have swims : ((model.coupled.resistance now i).balance (model.current now.t)
      (now.g i).F).swimming (model.coupled.rules.swimming (model.coupled.reading now i)) =
        (model.coupled.resistance now i).balance (carrying now.toPosture i) (now.g i).F := rfl
  rw [swims, Resistance.v_balance, ← map_add]
  rfl

/-- It turns so. -/
theorem turning_eq (flowing : now.u = model.device.uniformVelocity (model.current now.t)) :
    model.coupled.turning now i = rotating (model := model) now.toPosture i := by
  unfold CoupledModel.turning rotating
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  have rest : model.coupled.dragKernel.read (now.rod i) now.u.snd = 0 := by
    rw [flowing, Device.snd_uniformVelocity]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero VelocityGradient 2 model.device.volume] with x zero
    rw [zero, Pi.zero_apply, smul_zero]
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

/-- A cell stays where it is in a model without mechanics. -/
theorem drifting_eq_zero (none : model.mechanics.enabled = false) (i : now.alive) :
    drifting now i = 0 := by
  unfold drifting holds
  rw [none, Bool.not_false, Bool.or_true, ite_eq_left rfl]

variable (limits) in
/-- **The cells of a colony spread** no faster than the check says. -/
theorem exists_drifting_le (sound : model.isSound) (covered : model.coversDevice) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .colony) (census now.toState reach) K →
        ‖fun i => drifting now i‖ ≤ C * total (model.production .colony)
          (census now.toState reach) := by
  cases pushes : model.mechanics.enabled with
  | false =>
    refine ⟨0, le_rfl, fun reach now range bears _ => ?_⟩
    rw [zero_mul, funext (drifting_eq_zero pushes)]
    exact norm_zero.le
  | true =>
    have thin := limits.thinnest_pos
    have friction_nonneg : (0 : ℝ) ≤ (model.environment.friction : ℚ) := by
      exact_mod_cast model.environment.friction.2
    obtain ⟨A, A_nonneg, drift_le⟩ := Contacts.exists_norm_drift_le
      (Rat.cast_pos.mpr model.environment.viscosity.2) friction_nonneg thin
        (isRegular_of_isSound sound limits)
    obtain ⟨U, U_nonneg, current_le⟩ := model.exists_norm_current_le
    obtain ⟨S, S_nonneg, swimming_le⟩ := exists_swimming_le limits sound covered pushes K
    refine ⟨A * (1 + 1 / (2 * limits.thinnest)) + 3 * U + 3 * S, by positivity,
      fun reach now range bears within => ?_⟩
    have reach_nonneg := range.reach_nonneg
    have census_nonneg := range.census_nonneg
    have spreads : 1 + reach ≤ total (model.production .colony) (census now.toState reach) := by
      unfold production
      rw [ite_eq_left pushes]
      simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, value_zero, value_of, add_zero]
      have grown := total_nonneg (list := (List.finRange _).flatMap fun strain =>
        (model.rise strain (model.strain strain).growth).map (· + .of .colony)) census_nonneg
      have swum := total_nonneg (list := (List.finRange _).flatMap fun strain =>
        model.rise strain (model.strain strain).swimming ++
          model.fall strain (model.strain strain).swimming) census_nonneg
      have shed := total_nonneg (list := (List.finRange _).flatMap fun strain =>
        (List.finRange _).flatMap fun m =>
          (model.rise strain ((model.strain strain).shedding m)).map (· + .of .colony))
            census_nonneg
      simp only [total] at grown swum shed
      change 1 + reach ≤ _ + (1 + reach + _) + _
      linarith
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity)
      (total_nonneg census_nonneg))).mpr fun i => ?_
    have slow := drift_le (fun j => (now.cell j).mark.strain) reach _ (range.places_mem bears) i
    rw [← bears.forces_eq i, Fintype.card_coe] at slow
    have held : ‖drifting now i‖ ≤ ‖drift (model.environment.viscosity : ℚ)
        (model.environment.friction : ℚ) (now.rod i).place 0 (now.g i)‖ +
          (3 * U + 3 * (S * total (model.production .colony) (census now.toState reach))) := by
      unfold drifting
      split_ifs
      · rw [norm_zero]
        have := mul_nonneg S_nonneg (total_nonneg (list := model.production .colony) census_nonneg)
        positivity
      · have pulled := norm_drift_le_add (Rat.cast_pos.mpr model.environment.viscosity.2)
          friction_nonneg (x := (now.rod i).place) (now.rod i).unit_p (now.rod i).l_nonneg
            (now.rod i).r_pos (carrying now i) (now.g i)
        have carried : ‖carrying now i‖ ≤
            U + S * total (model.production .colony) (census now.toState reach) := by
          refine (norm_add_le _ _).trans (add_le_add (current_le now.t) ?_)
          rw [norm_smul, (now.rod i).unit_p, mul_one]
          exact swimming_le reach now range bears within i
        linarith
    rw [add_assoc, add_mul, add_mul, mul_assoc 3 S]
    refine held.trans (add_le_add (slow.trans ?_) (add_le_add
      (le_mul_of_one_le_right (by positivity) (by linarith)) le_rfl))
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
