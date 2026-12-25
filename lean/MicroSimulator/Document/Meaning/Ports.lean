module

public import MicroSimulator.Document.Meaning.Gap /- Shape.resistance -/
public import MicroSimulator.Document.Meaning.Passage /- exists_inner_ne_zero_of_isWay -/
public import MicroSimulator.Document.Meaning.Region /- Shape.region -/
public import MicroSimulator.Document.Meaning.Schedule /- Schedule.value -/
public import MicroSimulator.Document.Check.Valid /- isStraight -/
public import MicroSimulator.Flow.Shallow.Straight /- gain, IsShallow -/
public import MicroSimulator.Transport.Signals.Transported /- Carries -/

/-!
# The ports of a chamber

A port opens a whole side of a chamber. `Model.isStraight` asks that all ports lie across one axis,
so the chamber is a channel from one end to the other. The ports push the fluid along it. Where both
hold pressures, the pressure falls by `P_low - P_high` over the length `L` of the channel, and this
is a force `(P_low - P_high) / L` on the fluid, `Model.push`. Where one side is open and its
opposite is not, nothing pushes the fluid, since it has nowhere to go.

The floor and the ceiling of the channel resist the fluid, `Model.resistance`, by `12 μ / H²` where
its depth is `H`, and walls that block signals stand in its way. `Model.fluid` is the flow that the
push drives against this resistance, `Resistance.flow`. With no wall in its way it moves at one
velocity, `H² / (12 μ)` times the push, which is the flow between parallel plates,
`Model.flow_of_isClear`. Between ports at two pressures it is the steady shallow flow, whatever
walls stand there and however the depth steps, `Model.isShallow_fluid`. Where walls close the
channel it is at rest.

A port that states a speed carries that speed times its open area, whatever stands behind it,
`Model.inner_fluid_of_statesSpeed`. It pushes as hard as this takes, `Model.delivery`, which is
possible if fluid gets through at all, `Model.Connects`. The check finds a way for it,
`Model.connects_of_isGap`. Cells that hold the fluid back turn it aside, and it still carries that
speed: they add only flows that carry nothing along the channel, `Model.freeFlows`.

Outside a port through which fluid enters stands the inlet medium, and outside one through which it
leaves the outlet medium, unless the port states its own. Fluid enters only if it gets through.
`Model.level` is the concentration of a signal there. A schedule may change both the flow and the
inlet, and where a flow turns around the levels of its ports change places at once.

What the transport of a signal asks of ports holds of these, `Model.carries`: the flow makes nothing
of a uniform concentration, the levels move along lines but at finitely many times, and a
concentration stands at any of them. Two ports on sides that meet at an edge would not do. At
different pressures they would drive an infinite flux around the edge, and at different levels no
concentration of finite energy would stand at both.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

open Document

namespace Model

variable (model : Model)

/-- **The device of a document.** -/
noncomputable def device : Device Side :=
  model.environment.device.region.device

/-- The port of a side. -/
def portAt (side : Side) : Option (Port model.names) :=
  model.environment.device.portAt side

/-! ### The flow -/

/-- **What resists the fluid**: the floor and the ceiling of the device. -/
noncomputable def resistance : model.device.Resistance :=
  model.environment.device.resistance model.environment.viscosity

/-- **What the speed that a port states is multiplied by** to be the push that drives it. -/
noncomputable def delivery (side : Side) : ℝ :=
  Device.gain side.axis model.resistance (model.device.portArea side)
    (model.environment.device.length side.axis : ℚ)

/-- **How hard the ports push the fluid along an axis** at the time `t`, where both of the sides
across the axis are open: the fall of the pressure for each length of the channel. -/
noncomputable def drive (axis : Fin 3) (t : ℝ) : ℝ :=
  match model.portAt ⟨axis, false⟩, model.portAt ⟨axis, true⟩ with
  | some low, some high =>
    if low.statesSpeed then model.delivery ⟨axis, false⟩ * low.value.value t
    else if high.statesSpeed then -(model.delivery ⟨axis, true⟩ * high.value.value t)
    else ((model.environment.device.length axis : ℚ) : ℝ)⁻¹ *
      (low.value.value t - high.value.value t)
  | _, _ => 0

/-- **The push of the ports** on the fluid at the time `t`. -/
noncomputable def push (t : ℝ) : ℝ³ :=
  WithLp.toLp 2 fun axis => model.drive axis t

/-- The push along each axis moves along lines. -/
theorem isPiecewiseLine_drive (axis : Fin 3) : IsPiecewiseLine fun t => model.drive axis t := by
  unfold drive
  split
  · split_ifs
    · exact (Schedule.isPiecewiseLine_value _).const_mul _
    · exact ((Schedule.isPiecewiseLine_value _).const_mul _).neg
    · exact ((Schedule.isPiecewiseLine_value _).sub (Schedule.isPiecewiseLine_value _)).const_mul _
  · exact .const 0

/-- The push can be measured in time. -/
theorem stronglyMeasurable_push : StronglyMeasurable model.push := by
  refine Measurable.stronglyMeasurable ?_
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).measurable.comp
    (.of_eval fun axis => ?_)
  unfold drive
  split
  · split_ifs
    · exact (Schedule.measurable_value _).const_mul _
    · exact ((Schedule.measurable_value _).const_mul _).neg
    · exact ((Schedule.measurable_value _).sub (Schedule.measurable_value _)).const_mul _
  · exact measurable_const

/-- **The push is never greater than some bound.** -/
theorem exists_norm_push_le : ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.push t‖ ≤ U := by
  have each (axis : Fin 3) : ∃ B : ℝ, ∀ t, |model.drive axis t| ≤ B := by
    unfold drive
    split
    · rename_i low high _ _
      obtain ⟨B, low_le⟩ := low.value.exists_abs_value_le
      obtain ⟨B', high_le⟩ := high.value.exists_abs_value_le
      split_ifs
      · exact ⟨_, fun t => (abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (low_le t) (abs_nonneg _))⟩
      · exact ⟨_, fun t => ((abs_neg _).trans (abs_mul _ _)).trans_le
          (mul_le_mul_of_nonneg_left (high_le t) (abs_nonneg _))⟩
      · refine ⟨_, fun t => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (low_le t) (high_le t))) (abs_nonneg _))⟩
    · exact ⟨0, fun _ => abs_zero.le⟩
  choose B le using each
  have B_nonneg (axis : Fin 3) : 0 ≤ B axis := (abs_nonneg _).trans (le axis 0)
  refine ⟨Real.sqrt (∑ axis, B axis ^ 2), Real.sqrt_nonneg _, fun t => ?_⟩
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun axis _ =>
    pow_le_pow_left₀ (norm_nonneg _) (le axis t) 2)

/-- **The flow that a document states**, which its ports drive through the device. -/
noncomputable def fluid (t : ℝ) : model.device.Flow :=
  model.resistance.flow (model.device.uniformVelocity (model.push t))

/-- A port states the speed of the fluid along an axis. -/
def StatesSpeed (axis : Fin 3) : Prop :=
  ∃ upper port, model.portAt ⟨axis, upper⟩ = some port ∧ port.statesSpeed

/-- **The flows that cells may add** to the one that the ports drive: those that carry nothing along
an axis whose port states a speed. -/
noncomputable def freeFlows : Submodule ℝ (Lp ℝ³ 2 model.device.volume) :=
  model.device.boundedFlows.topologicalClosure ⊓
    (Submodule.span ℝ {e | ∃ axis, model.StatesSpeed axis ∧
      e = model.device.uniformVelocity (EuclideanSpace.single axis 1)})ᗮ

/-- They are flows. -/
theorem freeFlows_le : model.freeFlows ≤ model.device.boundedFlows.topologicalClosure :=
  inf_le_left

/-- Limits of free flows are free. -/
instance : CompleteSpace model.freeFlows :=
  ((Submodule.isClosed_topologicalClosure _).inter
    (Submodule.isClosed_orthogonal _)).completeSpace_coe

/-- **The device is bounded, or the fluid in it is still.** In a device without end no port
opens. -/
theorem isBounded_or_still :
    Bornology.IsBounded model.device.Ω ∨ ∀ t, model.fluid t = 0 := by
  suffices still : Bornology.IsBounded model.device.Ω ∨ ∀ t, model.push t = 0 from
    still.imp_right fun still t => by
      rw [fluid, still, Device.uniformVelocity_zero, map_zero]
  unfold device
  match shape : model.environment.device with
  | .chamber walls (some lattice) blocks ports =>
    exact .inl ((isBounded_boxRegion lattice.low lattice.high).subset (Wall.cutAll_subset _))
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    refine .inr fun t => ?_
    ext axis
    simp [push, drive, portAt, shape, Shape.portAt]

/-- **The flow can be measured in time**, in a bounded device. -/
theorem stronglyMeasurable_fluid (bounded : Bornology.IsBounded model.device.Ω) :
    StronglyMeasurable model.fluid := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  unfold fluid
  simp only [Device.uniformVelocity_eq]
  exact (model.resistance.flow.continuous.comp
    (Lp.constL 2 model.device.volume ℝ).continuous).comp_stronglyMeasurable
      model.stronglyMeasurable_push

/-- **It never has more than some energy.** -/
theorem exists_norm_fluid_le (bounded : Bornology.IsBounded model.device.Ω) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.fluid t‖ ≤ U := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  obtain ⟨U, U_nonneg, le⟩ := model.exists_norm_push_le
  have least_pos := model.resistance.least_pos
  refine ⟨‖Lp.constL (E := ℝ³) 2 model.device.volume ℝ‖ * U / model.resistance.least, by positivity,
    fun t => ?_⟩
  refine (Device.Resistance.norm_flow_le _).trans (div_le_div_of_nonneg_right ?_ least_pos.le)
  rw [Device.uniformVelocity_eq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (le t) (norm_nonneg _))

/-! ### The levels of the ports -/

/-- **Fluid gets through along an axis**, past the walls that stand in its way. -/
def Connects (axis : Fin 3) : Prop :=
  model.resistance.flow (model.device.uniformVelocity (EuclideanSpace.single axis 1)) ≠ 0

/-- **Fluid enters through a port** at the time `t`. The inlet medium also stands outside a port
that states the speed zero. -/
def Enters (port : Port model.names) (t : ℝ) : Prop :=
  if port.statesSpeed then 0 ≤ port.value.value t
  else model.Connects port.side.axis ∧
    0 < if port.side.upper then -model.drive port.side.axis t else model.drive port.side.axis t

open Classical in
/-- **The concentration of a signal outside a port**: what the port states or, where it states
nothing, that of what enters or leaves there. -/
noncomputable def outside (k : Fin model.names.signals) (port : Port model.names) (t : ℝ) : ℝ :=
  match port.media k with
  | some stated => (stated : ℚ)
  | none =>
    if model.Enters port t then max 0 ((model.environment.media k).inlet.value t)
    else ((model.environment.media k).outlet : ℚ)

/-- **The level of a signal** at each side, zero where the side is closed. -/
noncomputable def level (k : Fin model.names.signals) (t : ℝ) (side : Side) : ℝ :=
  (model.portAt side).elim 0 (model.outside k · t)

variable {model} (k : Fin model.names.signals)

/-- No level is negative. -/
theorem level_nonneg (t : ℝ) (side : Side) : 0 ≤ model.level k t side := by
  unfold level outside
  cases model.portAt side with
  | none => exact le_rfl
  | some port =>
    simp only [Option.elim_some]
    split
    · positivity
    · split_ifs
      · exact le_max_left _ _
      · positivity

/-- **The levels of the ports move along lines.** -/
theorem isPiecewiseLine_level (side : Side) : IsPiecewiseLine fun t => model.level k t side := by
  unfold level
  cases model.portAt side with
  | none => exact .const 0
  | some port =>
    simp only [Option.elim_some]
    unfold outside
    split
    · exact .const _
    · have inlet : IsPiecewiseLine fun t =>
          max 0 ((model.environment.media k).inlet.value t) := by
        have line := Schedule.isPiecewiseLine_value (model.environment.media k).inlet
        convert line.ite_pos line (.const 0) using 2 with t
        split_ifs with pos
        · exact max_eq_right pos.le
        · exact max_eq_left (not_lt.mp pos)
      unfold Enters
      by_cases connects : model.Connects port.side.axis <;>
        simp only [connects, true_and, false_and] <;> split_ifs
      · simpa using (Schedule.isPiecewiseLine_value port.value).ite_nonneg inlet (.const _)
      · simpa using (model.isPiecewiseLine_drive port.side.axis).neg.ite_pos inlet (.const _)
      · simpa using (model.isPiecewiseLine_drive port.side.axis).ite_pos inlet (.const _)
      · simpa using (Schedule.isPiecewiseLine_value port.value).ite_nonneg inlet (.const _)
      · exact inlet
      · exact .const _

/-- **No level is ever above some number.** -/
theorem bddAbove_level : BddAbove (range fun q : ℝ × Side => model.level k q.1 q.2) := by
  obtain ⟨B, inlet_le⟩ := (model.environment.media k).inlet.exists_abs_value_le
  have B_nonneg : 0 ≤ B := (abs_nonneg _).trans (inlet_le 0)
  have each (side : Side) : ∃ M : ℝ, ∀ t, model.level k t side ≤ M := by
    unfold level outside
    cases model.portAt side with
    | none => exact ⟨0, fun _ => le_rfl⟩
    | some port =>
      simp only [Option.elim_some]
      split
      · exact ⟨_, fun _ => le_rfl⟩
      · refine ⟨max B ((model.environment.media k).outlet : ℚ), fun t => ?_⟩
        split_ifs
        · exact (max_le B_nonneg ((le_abs_self _).trans (inlet_le t))).trans (le_max_left _ _)
        · exact le_max_right _ _
  choose M le using each
  refine ⟨∑ side, |M side|, ?_⟩
  rintro _ ⟨⟨t, side⟩, rfl⟩
  exact (le side t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun side => |M side|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ side)))

variable (model) in
/-- **The highest level** at which a signal ever stands in a port. -/
noncomputable def highest : ℝ := ⨆ q : ℝ × Side, model.level k q.1 q.2

/-- No level is above it. -/
theorem level_le_highest (t : ℝ) (side : Side) : model.level k t side ≤ model.highest k :=
  le_ciSup (bddAbove_level k) (t, side)

/-- It is not negative. -/
theorem highest_nonneg : 0 ≤ model.highest k :=
  (level_nonneg k 0 ⟨0, false⟩).trans (level_le_highest k 0 _)

/-! ### Signals are carried -/

section Chamber

variable {walls : List Wall} {lattice : Lattice} {blocks : Bool} {ports : List (Port model.names)}
  (device_eq : model.environment.device = .chamber walls (some lattice) blocks ports)
  {axis : Fin 3}
include device_eq

/-- The device of a chamber lies in the box of its lattice. -/
theorem device_subset : model.device.Ω ⊆ boxRegion lattice.low lattice.high := by
  unfold device
  rw [device_eq]
  exact Wall.cutAll_subset _

/-- Its ports lie at the two ends of the axis across which its open sides lie. -/
theorem port_at_ends (alike : ∀ side, (model.portAt side).isSome → side.axis = axis)
    (level : Side → ℝ) (side : Side) (x : ℝ³) (x_mem : x ∈ model.device.port side) :
    x axis = lattice.low axis ∧ level side = level ⟨axis, false⟩ ∨
      x axis = lattice.high axis ∧ level side = level ⟨axis, true⟩ := by
  have x_mem : x ∈ if (model.portAt side).isSome then lattice.face side else ∅ := by
    unfold device at x_mem
    rw [device_eq] at x_mem
    rw [portAt, device_eq]
    exact Wall.port_cutAll_subset _ side x_mem
  split_ifs at x_mem with isOpen
  · obtain ⟨on, upper⟩ := side
    obtain rfl : on = axis := alike _ isOpen
    have x_eq := x_mem.2
    cases upper
    exacts [.inl ⟨x_eq, rfl⟩, .inr ⟨x_eq, rfl⟩]
  · exact x_mem.elim

/-- How long the channel is. -/
private theorem length_eq : ((model.environment.device.length axis : ℚ) : ℝ) =
    lattice.high axis - lattice.low axis := by
  rw [device_eq, Lattice.high, add_sub_cancel_left]
  rfl

omit device_eq in
/-- With both sides across an axis open and no other, the ports drive the fluid along it. -/
theorem push_eq (alike : ∀ side, (model.portAt side).isSome → side.axis = axis) (t : ℝ) :
    model.push t = EuclideanSpace.single axis (model.drive axis t) := by
  ext other
  by_cases same : other = axis
  · subst same
    simp [push]
  · have closed : model.portAt ⟨other, false⟩ = none := by
      by_contra isOpen
      exact same (alike _ (Option.isSome_iff_ne_none.mpr isOpen))
    simp [push, drive, closed, same]

/-- **Between ports at two pressures it is the steady shallow flow**, whatever walls stand in its
way and however its depth steps. -/
theorem isShallow_fluid {low high : Port model.names}
    (low_eq : model.portAt ⟨axis, false⟩ = some low)
    (high_eq : model.portAt ⟨axis, true⟩ = some high) (low_holds : low.statesSpeed = false)
    (high_holds : high.statesSpeed = false)
    (alike : ∀ side, (model.portAt side).isSome → side.axis = axis) (t : ℝ) :
    Device.IsShallow model.resistance
      (fun side => (model.portAt side).elim 0 (·.value.value t)) (model.fluid t) := by
  have driven : model.drive axis t =
      (low.value.value t - high.value.value t) / (lattice.high axis - lattice.low axis) := by
    simp only [drive, low_eq, high_eq, low_holds, high_holds, Bool.false_eq_true, ite_false,
      length_eq device_eq]
    exact (div_eq_inv_mul _ _).symm
  rw [fluid, model.push_eq alike, driven]
  refine Device.isShallow_flow_uniformVelocity _
    ((isBounded_boxRegion _ _).subset (model.device_subset device_eq))
    (lattice.low_lt_high axis) (fun x x_mem => model.device_subset device_eq x_mem axis)
    fun side x x_mem => ?_
  simpa [low_eq, high_eq] using model.port_at_ends device_eq alike
    (fun side => (model.portAt side).elim 0 (·.value.value t)) side x x_mem

/-- **A port that states a speed carries it.** What the fluid brings in through one end of the
channel is what it does to a field that falls by one from there to the other. For the port that
states the speed it is that speed times its open area, if any fluid gets through. -/
theorem inner_fluid_of_statesSpeed {upper : Bool} {port other : Port model.names}
    (port_eq : model.portAt ⟨axis, upper⟩ = some port)
    (other_eq : model.portAt ⟨axis, !upper⟩ = some other) (states : port.statesSpeed)
    (holds : other.statesSpeed = false)
    (alike : ∀ side, (model.portAt side).isSome → side.axis = axis)
    (through : model.Connects axis) (t : ℝ) {q : model.device.SoluteField}
    (q_mem : q ∈ model.device.solutes fun side => if side.upper = upper then 1 else 0) :
    -⟪q.snd, (model.fluid t).1⟫ = port.value.value t * model.device.portArea ⟨axis, upper⟩ := by
  have long := model.length_eq device_eq (axis := axis)
  have carried := fun s => Device.inner_slope_flow_gain model.resistance
    ((isBounded_boxRegion _ _).subset (model.device_subset device_eq))
    (lattice.low_lt_high axis) (fun x x_mem => model.device_subset device_eq x_mem axis)
    (model.port_at_ends device_eq alike fun side => if side.upper = upper then 1 else 0)
    q_mem through s (model.device.portArea ⟨axis, upper⟩)
  rw [fluid, model.push_eq alike]
  cases upper with
  | false =>
    have driven : model.drive axis t = Device.gain axis model.resistance
        (model.device.portArea ⟨axis, false⟩)
          (lattice.high axis - lattice.low axis) * port.value.value t := by
      have other_eq : model.portAt ⟨axis, true⟩ = some other := other_eq
      simp only [drive, port_eq, other_eq, states, ite_true, delivery, long]
    rw [driven, carried]
    simp
  | true =>
    have driven : model.drive axis t = Device.gain axis model.resistance
        (model.device.portArea ⟨axis, true⟩)
          (lattice.high axis - lattice.low axis) * -port.value.value t := by
      have other_eq : model.portAt ⟨axis, false⟩ = some other := other_eq
      simp only [drive, port_eq, other_eq, states, holds, Bool.false_eq_true, ite_true, ite_false,
        delivery, long, mul_neg]
    rw [driven, carried]
    simp

/-! ### Whether a port can carry its speed -/

/-- A chamber with an open side and no wall in its way is all of its lattice. -/
private theorem device_eq_of_isClear (clear : model.environment.device.isClear)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) :
    model.device.Ω = boxRegion lattice.low lattice.high := by
  have isOpen := isOpen true
  unfold portAt at isOpen
  unfold device
  rw [device_eq] at clear isOpen ⊢
  exact (Shape.cutAll_eq_of_isClear clear isOpen).1

/-- **With no wall in its way the fluid moves alike everywhere**, at `H² / (12 μ)` times what pushes
it along an axis whose sides are both open. This is the flow between parallel plates. -/
theorem flow_of_isClear (clear : model.environment.device.isClear)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) (s : ℝ) :
    (model.resistance.flow (model.device.uniformVelocity (EuclideanSpace.single axis s))).1 =
      (12 * (model.environment.viscosity : ℚ) /
        ((lattice.depth (if blocks then walls else []) : ℚ) : ℝ) ^ 2)⁻¹ •
          model.device.uniformVelocity (EuclideanSpace.single axis s) := by
  have bounded := (isBounded_boxRegion _ _).subset (model.device_subset device_eq)
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  have value := model.device.coeFn_uniformVelocity (EuclideanSpace.single axis s)
  have mem := Device.mem_flow (value.mono fun x same => (congrArg norm same).le) fun φ test => by
    refine Eq.trans (integral_congr_ae ?_) (model.environment.device.integral_inner_gradient axis
      (s := s) (fun _ => clear) (fun _ => isOpen) test)
    filter_upwards [value] with x same
    rw [same]
  have resists : ∀ u, model.resistance.op u = (12 * (model.environment.viscosity : ℚ) /
      ((lattice.depth (if blocks then walls else []) : ℚ) : ℝ) ^ 2) • u := by
    have some_port : ports ≠ [] := by
      rintro rfl
      simpa [portAt, device_eq, Shape.portAt] using isOpen true
    have resists : ∀ shape : Shape model.names, shape = .chamber walls (some lattice) blocks ports →
        shape.isClear → ∀ u, (shape.resistance model.environment.viscosity).op u =
          (12 * (model.environment.viscosity : ℚ) /
            ((lattice.depth (if blocks then walls else []) : ℚ) : ℝ) ^ 2) • u := by
      rintro _ rfl clear
      exact Shape.resistance_of_isClear _ clear some_port
    exact resists _ device_eq clear
  have resistance_pos : (0 : ℝ) < 12 * (model.environment.viscosity : ℚ) /
      ((lattice.depth (if blocks then walls else []) : ℚ) : ℝ) ^ 2 :=
    div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr model.environment.viscosity.2))
      (pow_pos (Rat.cast_pos.mpr (lattice.depth _).2) 2)
  refine (congrArg Subtype.val (Device.Resistance.eq_flow (u := ⟨_, Submodule.smul_mem _ _ mem⟩)
    fun w => ?_)).symm
  rw [resists, smul_inv_smul₀ resistance_pos.ne']

/-- The energy of a uniform flow of speed one is the volume of the box, where no wall takes from
it. -/
private theorem sq_norm_uniform (clear : model.environment.device.isClear)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) :
    ‖model.device.uniformVelocity (EuclideanSpace.single axis 1)‖ ^ 2 =
      (lattice.high axis - lattice.low axis) * ∏ j, (lattice.high (axis.succAbove j) -
        lattice.low (axis.succAbove j)) := by
  have bounded := (isBounded_boxRegion _ _).subset (model.device_subset device_eq)
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  rw [← integral_one_boxRegion lattice.low_lt_high axis,
    ← model.device_eq_of_isClear device_eq clear isOpen, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [model.device.coeFn_uniformVelocity (EuclideanSpace.single axis 1)] with x same
  rw [same]
  simp

/-- **With no wall in its way the fluid moves at the speed that a port states**: the port pushes it
by what the gap resists of that speed. -/
theorem delivery_of_isClear (clear : model.environment.device.isClear)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) (upper : Bool) :
    model.delivery ⟨axis, upper⟩ = 12 * (model.environment.viscosity : ℚ) /
      ((lattice.depth (if blocks then walls else []) : ℚ) : ℝ) ^ 2 := by
  have area : model.device.portArea ⟨axis, upper⟩ =
      ∏ j, (lattice.high (axis.succAbove j) - lattice.low (axis.succAbove j)) := by
    have isOpen := isOpen upper
    unfold portAt at isOpen
    unfold device
    rw [device_eq] at clear isOpen ⊢
    refine ((Shape.cutAll_eq_of_isClear clear isOpen).2.2 _).trans ?_
    rw [← boxArea_face lattice.low_lt_high axis upper]
    simp only [Device.portArea, Lattice.region, Device.box, isOpen, ite_true]
    rfl
  have wide := sub_pos.mpr (lattice.low_lt_high axis)
  have rest_pos : 0 < ∏ j, (lattice.high (axis.succAbove j) - lattice.low (axis.succAbove j)) :=
    Finset.prod_pos fun j _ => sub_pos.mpr (lattice.low_lt_high _)
  rw [delivery, Device.gain, model.flow_of_isClear device_eq clear isOpen, real_inner_smul_right,
    real_inner_self_eq_norm_sq, model.sq_norm_uniform device_eq clear isOpen, area,
    model.length_eq device_eq, mul_comm (∏ j, _), div_mul_cancel_right₀ (mul_pos wide rest_pos).ne',
    inv_inv]

/-- **The check asks that fluid gets through** from a port that states a speed. -/
theorem connects_of_isGap (gapped : model.environment.device.isGap)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) {upper : Bool}
    {port : Port model.names} (port_eq : model.portAt ⟨axis, upper⟩ = some port)
    (states : port.statesSpeed) : model.Connects axis := by
  by_cases clear : model.environment.device.isClear
  · intro none
    have still := congrArg Subtype.val none
    rw [model.flow_of_isClear device_eq clear isOpen] at still
    have resistance_pos : (0 : ℝ) < 12 * (model.environment.viscosity : ℚ) /
        ((lattice.depth (if blocks then walls else []) : ℚ) : ℝ) ^ 2 :=
      div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr model.environment.viscosity.2))
        (pow_pos (Rat.cast_pos.mpr (lattice.depth _).2) 2)
    have energy := model.sq_norm_uniform device_eq clear isOpen
    rw [(smul_eq_zero.mp still).resolve_left (inv_pos.mpr resistance_pos).ne', norm_zero,
      zero_pow two_ne_zero] at energy
    exact (mul_pos (sub_pos.mpr (lattice.low_lt_high axis))
      (Finset.prod_pos fun j _ => sub_pos.mpr (lattice.low_lt_high _))).ne energy
  have blocking : blocks = true := by
    by_contra free
    rw [device_eq] at clear
    simp [Shape.isClear, free] at clear
  subst blocking
  have found : port ∈ ports ∧ port.side = ⟨axis, upper⟩ := by
    unfold portAt at port_eq
    rw [device_eq] at port_eq
    exact ⟨List.mem_of_find?_eq_some port_eq, by simpa using List.find?_some port_eq⟩
  have way : lattice.letsThrough walls axis := by
    simp only [Shape.isGap, clear, Bool.false_or] at gapped
    rw [device_eq] at gapped
    simp only [Bool.and_eq_true, List.all_eq_true] at gapped
    simpa [states, found.2] using gapped.2 port found.1
  have works : ∀ shape : Shape model.names, shape = .chamber walls (some lattice) true ports →
      (∀ upper, (shape.portAt ⟨axis, upper⟩).isSome) → ∃ w : shape.region.device.Flow,
        ⟪shape.region.device.uniformVelocity (EuclideanSpace.single axis 1), w.1⟫ ≠ 0 := by
    rintro _ rfl isOpen
    exact Lattice.exists_inner_ne_zero_of_isWay way rfl fun upper => by
      simp only [Lattice.region, Device.box, isOpen, ite_true]
  obtain ⟨w, works⟩ : ∃ w : model.device.Flow,
      ⟪model.device.uniformVelocity (EuclideanSpace.single axis 1), w.1⟫ ≠ 0 :=
    works _ device_eq isOpen
  intro still
  have pos := Device.Resistance.inner_flow_pos (R := model.resistance) works
  rw [still, Submodule.coe_zero, inner_zero_right] at pos
  exact pos.false

end Chamber

/-- The open sides of a sound model lie across one axis. -/
theorem exists_axis (straight : model.isStraight) :
    ∃ axis, ∀ side, (model.portAt side).isSome → side.axis = axis := by
  have found {side : Side} (isOpen : (model.portAt side).isSome) :
      ∃ port ∈ model.environment.device.ports, port.side = side := by
    unfold portAt Shape.portAt at isOpen
    split at isOpen
    · rename_i shape
      obtain ⟨port, port_eq⟩ := Option.isSome_iff_exists.mp isOpen
      rw [shape]
      exact ⟨port, List.mem_of_find?_eq_some port_eq,
        by simpa using List.find?_some port_eq⟩
    · exact absurd isOpen (by simp)
  simp only [isStraight, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at straight
  have alike := straight.1.1.1.1.2
  by_cases some_open : ∃ side, (model.portAt side).isSome
  · obtain ⟨side, isOpen⟩ := some_open
    obtain ⟨port, port_mem, rfl⟩ := found isOpen
    refine ⟨port.side.axis, fun side isOpen => ?_⟩
    obtain ⟨other, other_mem, rfl⟩ := found isOpen
    exact (alike other other_mem).2 port port_mem
  · exact ⟨0, fun side isOpen => absurd ⟨side, isOpen⟩ some_open⟩

/-- **The device of a sound model carries its signals.** -/
theorem carries (straight : model.isStraight) (bounded : Bornology.IsBounded model.device.Ω) :
    model.device.Carries (model.level k) ((model.environment.media k).diffusion : ℚ)
      model.fluid where
  D_pos := Rat.cast_pos.mpr (model.environment.media k).diffusion.2
  inside := bounded
  measurable := (model.stronglyMeasurable_fluid bounded).aestronglyMeasurable
  bounded := (model.exists_norm_fluid_le bounded).imp fun _ le => le.2
  stepped a T T_nonneg := by
    obtain ⟨axis, alike⟩ := exists_axis straight
    exact Device.isStepped_of_isPiecewiseLine
      (model.environment.device.nonempty_solutes axis alike)
      (fun side => (isPiecewiseLine_level k side).later a) T_nonneg
  level_nonneg := level_nonneg k
  level_bounded := ⟨model.highest k, level_le_highest k⟩

end Model

end MicroSimulator
