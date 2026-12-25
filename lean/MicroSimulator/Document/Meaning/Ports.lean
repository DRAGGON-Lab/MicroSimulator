module

public import MicroSimulator.Document.Meaning.Passage /- guide_ne_zero_of_isWay -/
public import MicroSimulator.Document.Meaning.Region /- Shape.region -/
public import MicroSimulator.Document.Meaning.Schedule /- Schedule.value -/
public import MicroSimulator.Document.Check.Valid /- isStraight -/
public import MicroSimulator.Flow.Shallow.Straight /- guide, IsShallow -/
public import MicroSimulator.Transport.Signals.Transported /- Carries -/

/-!
# The ports of a chamber

A port opens a whole side of a chamber. `Model.isStraight` asks that all ports lie across one axis,
so the chamber is a straight channel between two plates, and with nothing in its way the fluid
moves at one velocity, averaged over the depth: `Model.current`. Where one port states a speed, that
is the speed of the fluid. Where both hold pressures, the fluid moves at

  `(P_low - P_high) H² / (12 μ L)`

for the depth `H` and the length `L` of the channel, which is the flow between parallel plates.
Where one side is open and its opposite is not, the fluid is at rest, since it has nowhere to go.

Walls that block signals stand in the way of the fluid too, and it goes around them. `Model.fluid`
is the flow through the device that is closest to the uniform one, `Device.guide`. With nothing in
its way that is the uniform one, `Model.coeFn_fluid`. Between ports at two pressures it is the
steady shallow flow, `Model.isShallow_fluid`. Where walls close the channel it is at rest.

A port that states a speed carries that speed times its open area, whatever stands behind it,
`Model.inner_fluid_of_statesSpeed`. The uniform flow is made as much faster as this takes,
`Model.delivery`, which is possible if fluid gets through at all, `Model.Connects`. The check finds
a way for it, `Model.connects_of_isEven`.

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

/-- **What the speed that a port states is multiplied by** to be that of the fluid with no wall in
its way, so that past the walls the port carries the speed that it states. With no wall there it is
one, `Model.delivery_eq_one`. -/
noncomputable def delivery (side : Side) : ℝ :=
  model.device.gain side.axis (model.device.portArea side)
    (model.environment.device.length side.axis : ℚ)

/-- **How fast the fluid would move along an axis** at the time `t` with no wall in its way, where
both of the sides across the axis are open. -/
noncomputable def speed (axis : Fin 3) (t : ℝ) : ℝ :=
  match model.portAt ⟨axis, false⟩, model.portAt ⟨axis, true⟩ with
  | some low, some high =>
    if low.statesSpeed then model.delivery ⟨axis, false⟩ * low.value.value t
    else if high.statesSpeed then -(model.delivery ⟨axis, true⟩ * high.value.value t)
    else (model.environment.device.conductance model.environment.viscosity axis : ℝ) *
      (low.value.value t - high.value.value t)
  | _, _ => 0

/-- **The velocity that the ports drive** at the time `t`, which is that of the fluid with no wall
in its way. -/
noncomputable def current (t : ℝ) : ℝ³ :=
  WithLp.toLp 2 fun axis => model.speed axis t

/-- The speed along each axis moves along lines. -/
theorem isPiecewiseLine_speed (axis : Fin 3) : IsPiecewiseLine fun t => model.speed axis t := by
  unfold speed
  split
  · split_ifs
    · exact (Schedule.isPiecewiseLine_value _).const_mul _
    · exact ((Schedule.isPiecewiseLine_value _).const_mul _).neg
    · exact ((Schedule.isPiecewiseLine_value _).sub (Schedule.isPiecewiseLine_value _)).const_mul _
  · exact .const 0

/-- The velocity can be measured in time. -/
theorem stronglyMeasurable_current : StronglyMeasurable model.current := by
  refine Measurable.stronglyMeasurable ?_
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).measurable.comp
    (.of_eval fun axis => ?_)
  unfold speed
  split
  · split_ifs
    · exact (Schedule.measurable_value _).const_mul _
    · exact ((Schedule.measurable_value _).const_mul _).neg
    · exact ((Schedule.measurable_value _).sub (Schedule.measurable_value _)).const_mul _
  · exact measurable_const

/-- **The fluid is never faster than some speed.** -/
theorem exists_norm_current_le : ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.current t‖ ≤ U := by
  have each (axis : Fin 3) : ∃ B : ℝ, ∀ t, |model.speed axis t| ≤ B := by
    unfold speed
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

/-- **The flow that a document states.** The walls of the device guide what its ports drive. -/
noncomputable def fluid (t : ℝ) : model.device.Flow :=
  model.device.guide (model.device.uniformVelocity (model.current t))

/-- **The device is bounded, or the fluid in it is still.** In a device without end no port
opens. -/
theorem isBounded_or_still :
    Bornology.IsBounded model.device.Ω ∨ ∀ t, model.fluid t = 0 := by
  suffices still : Bornology.IsBounded model.device.Ω ∨ ∀ t, model.current t = 0 from
    still.imp_right fun still t => by
      rw [fluid, still, Device.uniformVelocity_zero, map_zero]
  unfold device
  match shape : model.environment.device with
  | .chamber walls (some lattice) blocks ports =>
    exact .inl ((isBounded_boxRegion lattice.low lattice.high).subset (Wall.cutAll_subset _))
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    refine .inr fun t => ?_
    ext axis
    simp [current, speed, portAt, shape, Shape.portAt]

/-- **The flow can be measured in time**, in a bounded device. -/
theorem stronglyMeasurable_fluid (bounded : Bornology.IsBounded model.device.Ω) :
    StronglyMeasurable model.fluid := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  unfold fluid
  simp only [Device.uniformVelocity_eq]
  exact (model.device.guide.continuous.comp
    (Lp.constL 2 model.device.volume ℝ).continuous).comp_stronglyMeasurable
      model.stronglyMeasurable_current

/-- **It never has more than some energy.** -/
theorem exists_norm_fluid_le (bounded : Bornology.IsBounded model.device.Ω) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.fluid t‖ ≤ U := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  obtain ⟨U, U_nonneg, le⟩ := model.exists_norm_current_le
  refine ⟨‖Lp.constL (E := ℝ³) 2 model.device.volume ℝ‖ * U, by positivity, fun t => ?_⟩
  refine (Device.norm_guide_le _).trans ?_
  rw [Device.uniformVelocity_eq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (le t) (norm_nonneg _))

/-! ### The levels of the ports -/

/-- **Fluid gets through along an axis**, past the walls that stand in its way. -/
def Connects (axis : Fin 3) : Prop :=
  model.device.guide (model.device.uniformVelocity (EuclideanSpace.single axis 1)) ≠ 0

/-- **Fluid enters through a port** at the time `t`. The inlet medium also stands outside a port
that states the speed zero. -/
def Enters (port : Port model.names) (t : ℝ) : Prop :=
  if port.statesSpeed then 0 ≤ port.value.value t
  else model.Connects port.side.axis ∧
    0 < if port.side.upper then -model.speed port.side.axis t else model.speed port.side.axis t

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
      · simpa using (model.isPiecewiseLine_speed port.side.axis).neg.ite_pos inlet (.const _)
      · simpa using (model.isPiecewiseLine_speed port.side.axis).ite_pos inlet (.const _)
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

/-- **What the ports drive carries as much out as in**, where no wall stands in its way. -/
theorem integral_current_eq_zero (model : Model) (clear : model.environment.device.isClear) (t : ℝ)
    {φ : ℝ³ → ℝ} (test : model.device.IsTestSolute 0 φ) :
    ∫ x in model.device.Ω, ⟪model.current t, ∇ φ x⟫ = 0 := by
  have parts : model.current t = ∑ axis, EuclideanSpace.single axis (model.speed axis t) := by
    ext axis
    simp [current, Finset.sum_apply]
  have each (axis : Fin 3) := model.environment.device.integral_inner_gradient axis
    (s := model.speed axis t) (fun _ => clear) (fun moves upper => by
      unfold speed at moves
      split at moves
      · rename_i low high low_eq high_eq
        change (model.portAt _).isSome
        cases upper
        · rw [low_eq]; rfl
        · rw [high_eq]; rfl
      · exact absurd rfl moves) test
  have integrable (axis : Fin 3) : Integrable (fun x =>
      ⟪EuclideanSpace.single axis (model.speed axis t), ∇ φ x⟫) model.device.volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.inner (contDiff_gradient test.smooth).continuous
    · refine ((test.compact.fderiv (𝕜 := ℝ)).comp_left
        (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _)).comp_left
          (g := fun v => ⟪EuclideanSpace.single axis (model.speed axis t), v⟫) (inner_zero_right _)
  rw [parts]
  simp only [sum_inner]
  rw [integral_finsetSum _ fun axis _ => integrable axis]
  exact Finset.sum_eq_zero fun axis _ => each axis

/-- **With no wall in its way the fluid moves alike everywhere**, at the velocity that the ports
drive. -/
theorem coeFn_fluid (bounded : Bornology.IsBounded model.device.Ω)
    (clear : model.environment.device.isClear) (t : ℝ) :
    model.fluid t =ᵐ[model.device.volume] fun _ => model.current t := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  have value := model.device.coeFn_uniformVelocity (model.current t)
  have mem := Device.mem_flow (value.mono fun x same => (congrArg norm same).le) fun φ test => by
    refine Eq.trans (integral_congr_ae ?_) (model.integral_current_eq_zero clear t test)
    filter_upwards [value] with x same
    rw [same]
  have same : model.fluid t = ⟨_, mem⟩ := Device.guide_eq ⟨_, mem⟩
  rw [same]
  exact value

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

omit device_eq in
/-- With both sides across an axis open and no other, the ports drive the fluid along it. -/
theorem current_eq (alike : ∀ side, (model.portAt side).isSome → side.axis = axis) (t : ℝ) :
    model.current t = EuclideanSpace.single axis (model.speed axis t) := by
  ext other
  by_cases same : other = axis
  · subst same
    simp [current]
  · have closed : model.portAt ⟨other, false⟩ = none := by
      by_contra isOpen
      exact same (alike _ (Option.isSome_iff_ne_none.mpr isOpen))
    simp [current, speed, closed, same]

/-- **Between ports at two pressures it is the steady shallow flow** in a gap of the depth `H`,
whose mobility is `H² / (12 μ)`, whatever walls of that depth stand in its way. -/
theorem isShallow_fluid {low high : Port model.names}
    (low_eq : model.portAt ⟨axis, false⟩ = some low)
    (high_eq : model.portAt ⟨axis, true⟩ = some high) (low_holds : low.statesSpeed = false)
    (high_holds : high.statesSpeed = false)
    (alike : ∀ side, (model.portAt side).isSome → side.axis = axis) (t : ℝ) :
    Device.IsShallow
      ((model.environment.device.depth : ℝ) ^ 2 / (12 * (model.environment.viscosity : ℚ)))
      (fun side => (model.portAt side).elim 0 (·.value.value t)) (model.fluid t) := by
  have driven : model.speed axis t =
      (model.environment.device.depth : ℝ) ^ 2 / (12 * (model.environment.viscosity : ℚ)) *
        (low.value.value t - high.value.value t) / (lattice.high axis - lattice.low axis) := by
    have long : model.environment.device.length axis = lattice.length axis := by rw [device_eq]; rfl
    simp only [speed, low_eq, high_eq, low_holds, high_holds, Bool.false_eq_true, ite_false,
      Shape.conductance, long, Lattice.high, add_sub_cancel_left]
    push_cast
    ring
  rw [fluid, model.current_eq alike, driven]
  refine Device.isShallow_guide_uniformVelocity
    ((isBounded_boxRegion _ _).subset (model.device_subset device_eq))
    (lattice.low_lt_high axis) (fun x x_mem => model.device_subset device_eq x_mem axis)
    (fun side x x_mem => ?_) _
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
  have long : ((model.environment.device.length axis : ℚ) : ℝ) =
      lattice.high axis - lattice.low axis := by
    rw [device_eq, Lattice.high, add_sub_cancel_left]
    rfl
  have carried := fun s => Device.inner_slope_guide_gain
    ((isBounded_boxRegion _ _).subset (model.device_subset device_eq))
    (lattice.low_lt_high axis) (fun x x_mem => model.device_subset device_eq x_mem axis)
    (model.port_at_ends device_eq alike fun side => if side.upper = upper then 1 else 0)
    q_mem through s (model.device.portArea ⟨axis, upper⟩)
  rw [fluid, model.current_eq alike]
  cases upper with
  | false =>
    have driven : model.speed axis t = model.device.gain axis (model.device.portArea ⟨axis, false⟩)
        (lattice.high axis - lattice.low axis) * port.value.value t := by
      have other_eq : model.portAt ⟨axis, true⟩ = some other := other_eq
      simp only [speed, port_eq, other_eq, states, ite_true, delivery, long]
    rw [driven, carried]
    simp
  | true =>
    have driven : model.speed axis t = model.device.gain axis (model.device.portArea ⟨axis, true⟩)
        (lattice.high axis - lattice.low axis) * -port.value.value t := by
      have other_eq : model.portAt ⟨axis, false⟩ = some other := other_eq
      simp only [speed, port_eq, other_eq, states, holds, Bool.false_eq_true, ite_true, ite_false,
        delivery, long, mul_neg]
    rw [driven, carried]
    simp

/-! ### Whether a port can carry its speed -/

omit device_eq in
/-- **A uniform flow is one through the device**, along an axis whose sides are both open, where no
wall stands in its way. -/
theorem guide_of_isClear (bounded : Bornology.IsBounded model.device.Ω)
    (clear : model.environment.device.isClear)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) (s : ℝ) :
    (model.device.guide (model.device.uniformVelocity (EuclideanSpace.single axis s))).1 =
      model.device.uniformVelocity (EuclideanSpace.single axis s) := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  have value := model.device.coeFn_uniformVelocity (EuclideanSpace.single axis s)
  have mem := Device.mem_flow (value.mono fun x same => (congrArg norm same).le) fun φ test => by
    refine Eq.trans (integral_congr_ae ?_) (model.environment.device.integral_inner_gradient axis
      (s := s) (fun _ => clear) (fun _ => isOpen) test)
    filter_upwards [value] with x same
    rw [same]
  exact congrArg Subtype.val (Device.guide_eq ⟨_, mem⟩)

/-- The energy of a uniform flow of speed one is the volume of the box, where no wall takes from
it. -/
private theorem sq_norm_uniform (clear : model.environment.device.isClear)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) :
    ‖model.device.guide (model.device.uniformVelocity (EuclideanSpace.single axis 1))‖ ^ 2 =
      (lattice.high axis - lattice.low axis) * ∏ j, (lattice.high (axis.succAbove j) -
        lattice.low (axis.succAbove j)) := by
  have bounded := (isBounded_boxRegion _ _).subset (model.device_subset device_eq)
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  have whole : model.device.Ω = boxRegion lattice.low lattice.high := by
    have isOpen := isOpen true
    unfold portAt at isOpen
    unfold device
    rw [device_eq] at clear isOpen ⊢
    exact (Shape.cutAll_eq_of_isClear clear isOpen).1
  have energy := congrArg (‖·‖) (model.guide_of_isClear bounded clear isOpen 1)
  rw [← integral_one_boxRegion lattice.low_lt_high axis, ← whole]
  refine (congrArg (· ^ 2) energy).trans ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [model.device.coeFn_uniformVelocity (EuclideanSpace.single axis 1)] with x same
  rw [same]
  simp

/-- **With no wall in its way the fluid moves at the speed that a port states.** -/
theorem delivery_eq_one (clear : model.environment.device.isClear)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) (upper : Bool) :
    model.delivery ⟨axis, upper⟩ = 1 := by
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
  have long : ((model.environment.device.length axis : ℚ) : ℝ) =
      lattice.high axis - lattice.low axis := by
    rw [device_eq, Lattice.high, add_sub_cancel_left]
    rfl
  have wide := sub_pos.mpr (lattice.low_lt_high axis)
  have rest_pos : 0 < ∏ j, (lattice.high (axis.succAbove j) - lattice.low (axis.succAbove j)) :=
    Finset.prod_pos fun j _ => sub_pos.mpr (lattice.low_lt_high _)
  rw [delivery, Device.gain, model.sq_norm_uniform device_eq clear isOpen, area, long, mul_comm]
  exact div_self (mul_pos wide rest_pos).ne'

/-- **The check asks that fluid gets through** from a port that states a speed. -/
theorem connects_of_isEven (even : model.environment.device.isEven)
    (isOpen : ∀ upper, (model.portAt ⟨axis, upper⟩).isSome) {upper : Bool}
    {port : Port model.names} (port_eq : model.portAt ⟨axis, upper⟩ = some port)
    (states : port.statesSpeed) : model.Connects axis := by
  by_cases clear : model.environment.device.isClear
  · intro none
    have energy := model.sq_norm_uniform device_eq clear isOpen
    rw [none, norm_zero, zero_pow two_ne_zero] at energy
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
    simp only [Shape.isEven, clear, Bool.false_or] at even
    rw [device_eq] at even
    simp only [Bool.and_eq_true, List.all_eq_true] at even
    simpa [states, found.2] using even.2 port found.1
  have through : ∀ shape : Shape model.names,
      shape = .chamber walls (some lattice) true ports →
        (∀ upper, (shape.portAt ⟨axis, upper⟩).isSome) →
          shape.region.device.guide (shape.region.device.uniformVelocity
            (EuclideanSpace.single axis 1)) ≠ 0 := by
    rintro _ rfl isOpen
    exact Lattice.guide_ne_zero_of_isWay way rfl fun upper => by
      simp only [Lattice.region, Device.box, isOpen, ite_true]
  exact through _ device_eq isOpen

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
