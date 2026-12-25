module

public import MicroSimulator.Cells.TentBound /- Kernel.setIntegral_tent -/
public import MicroSimulator.WellPosedness.Equations.InRange /- InRange, Bears -/
public import MicroSimulator.Mechanics.PushedColony /- drift, turn, press -/

/-!
# How the cells of a document move

A cell moves where the fluid carries it, where its contacts push it, and along its axis where it
swims. The fluid moves alike everywhere, so it turns no cell. This module states the
velocity of a cell, its turn, and how fast its load presses it shorter as functions of the posture
of the colony, `Model.drifting`, `Model.rotating`, and `Model.shortening`, and shows that they are
those of the coupled model.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} (now : model.Posture) (i : now.alive)

/-- **The speed at which a cell swims**, backward where it is negative. -/
noncomputable def swimmingOf (now : model.Posture) (i : now.alive) : ℝ :=
  (model.strainOf now i).valueOf (model.reading now i) 0 (model.strainOf now i).swimming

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

/-- **A cell reads the velocity of fluid that moves alike everywhere**, through a tent about it or
beside it. -/
theorem read_current (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³)
    (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod) (rod : Rod) (t : ℝ) :
    (model.tentBeside R R_pos shift small).read rod
      (model.device.uniformVelocity (model.current t)).fst = model.current t := by
  by_cases still : model.current t = 0
  · rw [still]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [model.device.coeFn_uniformVelocity_zero] with x zero
    exact (congrArg _ zero).trans (smul_zero _)
  have seated := model.seat_mem_closure still rod.x
  have same : (model.tentBeside R R_pos shift small).read rod
      (model.device.uniformVelocity (model.current t)).fst =
        ∫ x in model.device.Ω,
          (model.tentBeside R R_pos shift small).w rod x • model.current t := by
    refine integral_congr_ae ?_
    filter_upwards [model.coeFn_uniformVelocity_current t] with x same
    rw [same]
  rw [same, integral_smul_const]
  refine (congrArg (· • model.current t) ?_).trans (one_smul ℝ _)
  exact (Kernel.setIntegral_tent model.device (closure_nonempty_iff.mp ⟨_, seated⟩)
    model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos shift
    small rod).trans (exposure_eq_one _ _ seated)

/-- **Fluid that moves alike everywhere has no gradient** for a cell to feel. -/
theorem shear_eq_zero (flowing : now.u = model.device.uniformVelocity (model.current now.t)) :
    model.coupled.shear now i = 0 := by
  have reads (axis : Fin 3) (up : Bool) :
      (model.coupled.besideKernel axis up).read (now.rod i) now.u.fst = model.current now.t := by
    change (model.besideKernel axis up).read _ _ = _
    unfold besideKernel
    rw [flowing, read_current]
  unfold CoupledModel.shear
  refine Finset.sum_eq_zero fun axis _ => ?_
  rw [reads, reads, sub_self, smul_zero, ContinuousLinearMap.smulRight_zero]

/-- A cell of the coupled model moves so. -/
theorem velocity_eq (flowing : now.u = model.device.uniformVelocity (model.current now.t)) :
    model.coupled.velocity now i = drifting (model := model) now.toPosture i := by
  unfold CoupledModel.velocity drifting
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  unfold CoupledModel.balance
  have reads : model.coupled.dragKernel.read (now.rod i) now.u.fst = model.current now.t := by
    change (model.tentOf model.flowReach model.flowReach_pos).read _ _ = _
    unfold tentOf
    rw [flowing, read_current]
  rw [reads]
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
  have none : jefferyRate (now.rod i).a 0 (now.rod i).p = 0 := by
    simp [jefferyRate, rotationRate, strainRate]
  rw [shear_eq_zero now i flowing, none, smul_zero, zero_add]
  rfl

end Instant

/-! ### Where the cells of a colony lie -/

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

/-- A cell stays where it is in a model without mechanics. -/
theorem drifting_eq_zero (none : model.mechanics.enabled = false) (i : now.alive) :
    drifting now i = 0 := by
  unfold drifting holds
  rw [none, Bool.not_false, Bool.or_true, ite_eq_left rfl]

end Model

end MicroSimulator
