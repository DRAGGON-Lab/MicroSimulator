module

public import MicroSimulator.Device.Boundless /- space, overFloor, nearestInBox -/
public import MicroSimulator.Device.Cut /- carve, within -/
public import MicroSimulator.Device.Dish /- dish, nearestInDish -/
public import MicroSimulator.Device.Uniform /- uniformVelocity -/
public import MicroSimulator.Document.Meaning.Schedule /- Schedule.value -/
public import MicroSimulator.Document.Check.Valid /- isStraight -/
public import MicroSimulator.Transport.Signals.Transported /- Carries -/

/-!
# The ports of a chamber

A port opens a whole side of a chamber. `Model.isStraight` asks that all ports lie across one axis,
so the chamber is a straight channel between two plates, and the fluid in it moves at one velocity,
averaged over the depth: `Model.current`. Where one port states a speed, that is the speed of the
fluid. Where both hold pressures, the fluid moves at

  `(P_low - P_high) H² / (12 μ L)`

for the depth `H` and the length `L` of the channel, which is the flow between parallel plates.
Where one side is open and its opposite is not, the fluid is at rest, since it has nowhere to go.

Outside a port through which fluid enters stands the inlet medium, and outside one through which it
leaves the outlet medium, unless the port states its own. `Model.level` is the concentration of a
signal there. A schedule may change both the flow and the inlet, and where a flow turns around the
levels of its ports change places at once.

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

/-! ### The region of a device -/

/-- A box is bounded. -/
theorem isBounded_boxRegion (a b : Fin 3 → ℝ) : Bornology.IsBounded (boxRegion a b) := by
  have cube : Bornology.IsBounded (WithLp.ofLp ⁻¹' Icc a b : Set ℝ³) :=
    (PiLp.antilipschitzWith_ofLp 2 fun _ : Fin 3 => ℝ).isBounded_preimage
      (Metric.isBounded_Icc a b)
  exact cube.subset fun x inside => ⟨fun axis => (inside axis).1.le, fun axis => (inside axis).2.le⟩

/-- **A region** for cells and signals, with a port for each side, which is empty where the side is
closed. A cell at a place feels its surroundings at the `seat` of that place: the nearest point of
the region without the walls that stand inside it. -/
structure Region where
  /-- the device that the region is -/
  device : Device Side
  /-- where a cell at a place feels its surroundings -/
  seat : ℝ³ → ℝ³
  /-- a cell in the fluid feels them where it is, or at a point of the region -/
  seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω

namespace Document

namespace Lattice

variable (lattice : Lattice)

/-- How long the lattice is along each axis. -/
def length (axis : Fin 3) : ℚ := (lattice.shape axis : ℕ) * lattice.spacing axis

/-- The lattice has a length. -/
theorem length_pos (axis : Fin 3) : 0 < lattice.length axis :=
  mul_pos (Nat.cast_pos.mpr (lattice.shape axis).pos) (lattice.spacing axis).2

/-- The lower corner of the box that the sites of the lattice fill. -/
noncomputable def low (axis : Fin 3) : ℝ :=
  lattice.origin axis - (lattice.spacing axis : ℚ) / 2

/-- The upper corner of the box. -/
noncomputable def high (axis : Fin 3) : ℝ := lattice.low axis + lattice.length axis

/-- The lower corner is below the upper. -/
theorem low_lt_high (axis : Fin 3) : lattice.low axis < lattice.high axis :=
  lt_add_of_pos_right _ (Rat.cast_pos.mpr (lattice.length_pos axis))

/-- **A side of the box**, with its edges. -/
def face (side : Side) : Set ℝ³ :=
  {x ∈ closure (boxRegion lattice.low lattice.high) |
    x side.axis = if side.upper then lattice.high side.axis else lattice.low side.axis}

/-- A side lies in the boundary. -/
theorem face_subset (side : Side) :
    lattice.face side ⊆ frontier (boxRegion lattice.low lattice.high) := by
  rintro x ⟨x_mem, x_eq⟩
  refine ⟨x_mem, fun inside => ?_⟩
  rw [isOpen_boxRegion.interior_eq] at inside
  have between := inside side.axis
  split_ifs at x_eq
  · exact between.2.ne x_eq
  · exact between.1.ne' x_eq

/-- **The region of a lattice**: the box that its sites fill, each the center of a cell of the
lattice, with the sides open that `isOpen` names. -/
noncomputable def region (isOpen : Side → Bool) : Region :=
  ⟨.box lattice.low lattice.high (fun side => if isOpen side then lattice.face side else ∅)
      fun side => by
        split_ifs
        exacts [lattice.face_subset side, empty_subset _],
    nearestInBox lattice.low lattice.high, fun x _ => nearestInBox_mem lattice.low_lt_high x⟩

end Lattice

/-! ### Walls that block signals -/

namespace Wall

/-- **What a wall leaves of a device** to the signals: what lies outside of a box or a cylinder that
keeps cells out, and what lies inside of one that holds them. Flat walls and spheres take nothing
away. -/
noncomputable def cut (device : Device Side) : Wall → Device Side
  | .plane .. | .sphere .. => device
  | .box center half holdsCells =>
    let shape : Device Empty := .box (fun i => (center i : ℝ) - (half i : ℚ))
      (fun i => (center i : ℝ) + (half i : ℚ)) nofun nofun
    if holdsCells then device.within shape else device.carve shape
  | .cylinder center radius halfHeight holdsCells =>
    let shape : Device Empty :=
      .dish (WithLp.toLp 2 fun i => (center i : ℝ)) (radius : ℚ) (halfHeight : ℚ)
    if holdsCells then device.within shape else device.carve shape

variable {device : Device Side} (wall : Wall)

/-- A wall leaves a part of a device. -/
theorem cut_subset : (wall.cut device).Ω ⊆ device.Ω := by
  cases wall with
  | plane | sphere => exact subset_rfl
  | box | cylinder =>
    simp only [cut]
    split_ifs
    exacts [device.within_subset _, device.carve_subset _]

/-- A wall leaves a part of each port. -/
theorem port_cut_subset (side : Side) : (wall.cut device).port side ⊆ device.port side := by
  cases wall with
  | plane | sphere => exact subset_rfl
  | box | cylinder =>
    simp only [cut]
    split_ifs <;> exact device.port_cut_subset _ side

variable {wall} {lattice : Lattice}

/-- **A wall that leaves a lattice takes nothing away** from a device in it. -/
theorem cut_eq (leaves : wall.leaves lattice)
    (inside : device.Ω ⊆ boxRegion lattice.low lattice.high) :
    (wall.cut device).Ω = device.Ω ∧ ∀ side, (wall.cut device).port side = device.port side := by
  cases wall with
  | plane | sphere => exact ⟨rfl, fun _ => rfl⟩
  | cylinder => simp [Wall.leaves] at leaves
  | box center half holdsCells =>
    cases holdsCells with
    | false => simp [Wall.leaves] at leaves
    | true =>
      simp only [Wall.leaves, decide_eq_true_eq] at leaves
      have whole : (device.within (Device.box (σ := Empty) (fun i => (center i : ℝ) - (half i : ℚ))
          (fun i => (center i : ℝ) + (half i : ℚ)) nofun nofun)).Ω = device.Ω := by
        refine inter_eq_left.mpr fun x x_mem axis => ?_
        obtain ⟨above, below⟩ := inside x_mem axis
        obtain ⟨low, high⟩ := leaves axis
        have low' : (center axis : ℝ) - (half axis : ℚ) ≤ lattice.low axis := by
          unfold Lattice.low
          exact_mod_cast low
        have high' : lattice.high axis ≤ (center axis : ℝ) + (half axis : ℚ) := by
          unfold Lattice.high Lattice.low Lattice.length
          exact_mod_cast high
        exact ⟨low'.trans_lt above, below.trans_le high'⟩
      exact ⟨whole, fun side => device.port_cut _ whole side⟩

/-- **What several walls leave** of a device. -/
noncomputable def cutAll (device : Device Side) (walls : List Wall) : Device Side :=
  walls.foldr (fun wall left => wall.cut left) device

/-- Walls leave a part of a device. -/
theorem cutAll_subset (walls : List Wall) : (cutAll device walls).Ω ⊆ device.Ω := by
  induction walls with
  | nil => exact subset_rfl
  | cons wall walls subset => exact (wall.cut_subset).trans subset

/-- Walls leave a part of each port. -/
theorem port_cutAll_subset (walls : List Wall) (side : Side) :
    (cutAll device walls).port side ⊆ device.port side := by
  induction walls with
  | nil => exact subset_rfl
  | cons wall walls subset => exact (wall.port_cut_subset side).trans subset

/-- **Walls that leave a lattice take nothing away.** -/
theorem cutAll_eq {walls : List Wall} (leaves : walls.all (·.leaves lattice))
    (inside : device.Ω ⊆ boxRegion lattice.low lattice.high) :
    (cutAll device walls).Ω = device.Ω ∧
      ∀ side, (cutAll device walls).port side = device.port side := by
  induction walls with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons wall walls whole =>
    simp only [List.all_cons, Bool.and_eq_true] at leaves
    obtain ⟨region, port⟩ := whole leaves.2
    obtain ⟨region', port'⟩ := cut_eq leaves.1 (region.trans_subset inside)
    exact ⟨region'.trans region, fun side => (port' side).trans (port side)⟩

end Wall

/-- **A region with walls inside it.** Cells feel their surroundings where they did without the
walls. -/
noncomputable def _root_.MicroSimulator.Region.cutAll (region : Region) (walls : List Wall)
    (seat_eq : ∀ x ∈ region.device.Ω, region.seat x = x) : Region :=
  ⟨Wall.cutAll region.device walls, region.seat, fun x x_mem => by
    rw [seat_eq x (Wall.cutAll_subset walls x_mem)]
    exact subset_closure x_mem⟩

namespace Shape

variable {names : Vocabulary}

/-- **The port of a side**, where it has one. The ports of a chamber open onto its lattice. -/
def portAt : Shape names → Side → Option (Port names)
  | .chamber _ (some _) _ ports, side => ports.find? (·.side = side)
  | _, _ => none

/-- **How fast a pressure drives the fluid** along an axis, `H² / (12 μ L)`. -/
def conductance (μ : ℚ) : Shape names → Fin 3 → ℚ
  | .chamber _ (some lattice) _ _, axis => lattice.length 2 ^ 2 / (12 * μ * lattice.length axis)
  | _, _ => 0

/-- **The region of a device.** A chamber without a lattice carries no signals, and is all of
space. -/
noncomputable def region : Shape names → Region
  | .chamber walls (some lattice) blocks ports =>
    let whole := lattice.region fun side =>
      (portAt (.chamber walls (some lattice) blocks ports) side).isSome
    whole.cutAll (if blocks then walls else []) fun _ => nearestInBox_eq
  | .substrate => ⟨.overFloor, nearestOverFloor, fun x _ => nearestOverFloor_mem x⟩
  | .dish radius height center =>
    let o := WithLp.toLp 2 fun i => (center i : ℝ)
    let half : ℝ := (height : ℚ) / 2
    ⟨.dish o (radius : ℚ) half, nearestInDish o (radius : ℚ) half,
      fun x _ => nearestInDish_mem (Rat.cast_pos.mpr radius.2)
        (half_pos (Rat.cast_pos.mpr height.2)) x⟩
  | _ => ⟨.space, id, fun _ _ => subset_closure trivial⟩

/-- A concentration stands at any levels where no port is. -/
private theorem nonempty_solutes_of_closed {device : Device Side}
    (closed : ∀ side, device.port side = ∅) (level : Side → ℝ) :
    (device.solutes level).Nonempty := by
  refine ⟨0, subset_closure ⟨0, ⟨contDiff_const, .zero, fun side => ?_⟩, Lp.coeFn_zero _ _ _, ?_⟩⟩
  · rw [closed side, nhdsSet_empty]
    exact eventually_bot
  · filter_upwards [Lp.coeFn_zero ℝ³ 2 device.volume] with x zero
    exact zero.trans (gradient_const x (0 : ℝ)).symm

/-- **A concentration stands at any levels** of a device whose open sides lie across one axis. -/
theorem nonempty_solutes (shape : Shape names) (axis : Fin 3)
    (straight : ∀ side, (shape.portAt side).isSome → side.axis = axis) (level : Side → ℝ) :
    (shape.region.device.solutes level).Nonempty := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    refine Device.nonempty_solutes_of_sides _ axis (lattice.low_lt_high axis) (level ⟨axis, false⟩)
      (level ⟨axis, true⟩) (fun side x x_mem => ?_) (isBounded_boxRegion _ _).closure
      fun side => ((Wall.port_cutAll_subset _ side).trans (Device.port_subset _ side)).trans
        frontier_subset_closure
    have x_mem := Wall.port_cutAll_subset _ side x_mem
    simp only [Lattice.region, Device.box] at x_mem
    split_ifs at x_mem with isOpen
    · obtain ⟨on, upper⟩ := side
      obtain rfl : on = axis := straight _ isOpen
      have x_eq := x_mem.2
      cases upper
      · exact .inl ⟨x_eq, rfl⟩
      · exact .inr ⟨x_eq, rfl⟩
    · exact x_mem.elim
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    exact nonempty_solutes_of_closed (fun _ => rfl) level

/-- **A chamber with an open side and no wall in its way** is all of its lattice. -/
theorem cutAll_eq_of_isClear {walls : List Wall} {lattice : Lattice} {blocks : Bool}
    {ports : List (Port names)}
    (clear : isClear (.chamber walls (some lattice) blocks ports)) {side : Side}
    (isOpen : (portAt (.chamber walls (some lattice) blocks ports) side).isSome) :
    let device := (lattice.region fun side =>
      (portAt (.chamber walls (some lattice) blocks ports) side).isSome).device
    let left := (region (.chamber walls (some lattice) blocks ports)).device
    left.Ω = device.Ω ∧ ∀ side, left.port side = device.port side := by
  refine Wall.cutAll_eq (lattice := lattice) ?_ subset_rfl
  have some_port : ports.isEmpty = false := by
    cases ports with
    | nil => simp [portAt] at isOpen
    | cons => rfl
  cases blocks with
  | false => rfl
  | true => simpa [isClear, some_port] using clear

/-- **Fluid that moves from one open side to the other** carries as much out as in, where no wall
stands in its way. -/
theorem integral_inner_gradient (shape : Shape names) (axis : Fin 3) {s : ℝ}
    (clear : s ≠ 0 → shape.isClear)
    (isOpen : s ≠ 0 → ∀ upper, (shape.portAt ⟨axis, upper⟩).isSome) {φ : ℝ³ → ℝ}
    (test : shape.region.device.IsTestSolute 0 φ) :
    ∫ x in shape.region.device.Ω, ⟪EuclideanSpace.single axis s, ∇ φ x⟫ = 0 := by
  by_cases still : s = 0
  · have none : EuclideanSpace.single axis (0 : ℝ) = 0 := by
      ext
      simp
    simp only [still, none, inner_zero_left, integral_zero]
  replace isOpen := isOpen still
  replace clear := clear still
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    obtain ⟨region_eq, port_eq⟩ := cutAll_eq_of_isClear clear (isOpen true)
    rw [region_eq]
    refine integral_inner_gradient_box lattice.low_lt_high axis test.smooth
      (fun x x_mem on => ?_) s
    have zero (upper : Bool) (x_eq : x axis = if upper then lattice.high axis
        else lattice.low axis) : φ x = 0 := by
      refine (eventually_nhdsSet_iff_forall.mp (test.at_port ⟨axis, upper⟩) x ?_).self_of_nhds
      rw [port_eq]
      change x ∈ if _ then _ else _
      rw [ite_eq_left (isOpen upper)]
      exact ⟨x_mem, x_eq⟩
    exact on.elim (zero false) (zero true)
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    exact absurd (isOpen true) (by simp [portAt])

end Shape

end Document

namespace Model

variable (model : Model)

/-- **The device of a document.** -/
noncomputable def device : Device Side :=
  model.environment.device.region.device

/-- The port of a side. -/
def portAt (side : Side) : Option (Port model.names) :=
  model.environment.device.portAt side

/-! ### The flow -/

/-- **How fast the fluid moves along an axis** at the time `t`, where both of the sides across it
are open and no wall stands in its way. Fluid that has to go around a wall does not move at one
velocity, so there this one is zero and `Shape.isClear` keeps the model from being covered. -/
noncomputable def speed (axis : Fin 3) (t : ℝ) : ℝ :=
  match model.environment.device.isClear, model.portAt ⟨axis, false⟩, model.portAt ⟨axis, true⟩ with
  | true, some low, some high =>
    if low.statesSpeed then low.value.value t
    else if high.statesSpeed then -high.value.value t
    else (model.environment.device.conductance model.environment.viscosity axis : ℝ) *
      (low.value.value t - high.value.value t)
  | _, _, _ => 0

/-- **The velocity of the fluid** at the time `t`. -/
noncomputable def current (t : ℝ) : ℝ³ :=
  WithLp.toLp 2 fun axis => model.speed axis t

/-- The speed along each axis moves along lines. -/
theorem isPiecewiseLine_speed (axis : Fin 3) : IsPiecewiseLine fun t => model.speed axis t := by
  unfold speed
  split
  · split_ifs
    · exact Schedule.isPiecewiseLine_value _
    · exact (Schedule.isPiecewiseLine_value _).neg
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
    · exact Schedule.measurable_value _
    · exact (Schedule.measurable_value _).neg
    · exact ((Schedule.measurable_value _).sub (Schedule.measurable_value _)).const_mul _
  · exact measurable_const

/-- **The fluid is never faster than some speed.** -/
theorem exists_norm_current_le : ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.current t‖ ≤ U := by
  have each (axis : Fin 3) : ∃ B : ℝ, ∀ t, |model.speed axis t| ≤ B := by
    unfold speed
    split
    · rename_i low high _ _ _
      obtain ⟨B, low_le⟩ := low.value.exists_abs_value_le
      obtain ⟨B', high_le⟩ := high.value.exists_abs_value_le
      split_ifs
      · exact ⟨B, low_le⟩
      · exact ⟨B', fun t => (abs_neg _).trans_le (high_le t)⟩
      · refine ⟨_, fun t => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (low_le t) (high_le t))) (abs_nonneg _))⟩
    · exact ⟨0, fun _ => abs_zero.le⟩
  choose B le using each
  have B_nonneg (axis : Fin 3) : 0 ≤ B axis := (abs_nonneg _).trans (le axis 0)
  refine ⟨Real.sqrt (∑ axis, B axis ^ 2), Real.sqrt_nonneg _, fun t => ?_⟩
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun axis _ =>
    pow_le_pow_left₀ (norm_nonneg _) (le axis t) 2)

/-- **The flow that a document states**, as a field over its device. -/
noncomputable def fluid (t : ℝ) : model.device.VelocityField :=
  model.device.uniformVelocity (model.current t)

/-- Where a cell of the fluid is, it moves at that velocity. In a device without end no port opens,
so there the fluid is at rest. -/
theorem coeFn_fluid (t : ℝ) :
    (model.fluid t).fst =ᵐ[model.device.volume] fun _ => model.current t := by
  have still (closed : ∀ side, model.portAt side = none) : model.current t = 0 := by
    ext axis
    simp [current, speed, closed]
  unfold fluid device
  match shape : model.environment.device with
  | .chamber walls (some lattice) blocks ports =>
    have finite : IsFiniteMeasure
        (Shape.region (.chamber walls (some lattice) blocks ports)).device.volume :=
      ⟨(Measure.restrict_apply_univ _).trans_lt
        ((isBounded_boxRegion lattice.low lattice.high).subset
          (Wall.cutAll_subset _)).measure_lt_top⟩
    exact Device.coeFn_uniformVelocity _ _
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    rw [still fun side => by rw [portAt, shape]; rfl]
    exact Device.coeFn_uniformVelocity_zero _

/-- **The device is bounded, or the fluid in it is still.** -/
theorem isBounded_or_still :
    Bornology.IsBounded model.device.Ω ∨ ∀ t, (model.fluid t).fst = 0 := by
  unfold fluid device
  match shape : model.environment.device with
  | .chamber walls (some lattice) blocks ports =>
    exact .inl ((isBounded_boxRegion lattice.low lattice.high).subset (Wall.cutAll_subset _))
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    refine .inr fun t => ?_
    have still : model.current t = 0 := by
      ext axis
      simp [current, speed, portAt, shape, Shape.portAt]
    rw [still]
    exact Lp.ext ((Device.coeFn_uniformVelocity_zero _).trans (Lp.coeFn_zero _ _ _).symm)

/-- **The flow can be measured in time**, in a bounded device. -/
theorem stronglyMeasurable_fluid (bounded : Bornology.IsBounded model.device.Ω) :
    StronglyMeasurable fun t => (model.fluid t).fst := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  simp only [fluid, Device.fst_uniformVelocity]
  exact (Lp.constL 2 model.device.volume ℝ).continuous.comp_stronglyMeasurable
    model.stronglyMeasurable_current

/-- **It never has more than some energy.** -/
theorem exists_norm_fluid_le (bounded : Bornology.IsBounded model.device.Ω) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖(model.fluid t).fst‖ ≤ U := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  obtain ⟨U, U_nonneg, le⟩ := model.exists_norm_current_le
  refine ⟨‖Lp.constL (E := ℝ³) 2 model.device.volume ℝ‖ * U, by positivity, fun t => ?_⟩
  rw [fluid, Device.fst_uniformVelocity]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (le t) (norm_nonneg _))

/-! ### The levels of the ports -/

/-- **Fluid enters through a port** at the time `t`. The inlet medium also stands outside a port
that states the speed zero. -/
def Enters (port : Port model.names) (t : ℝ) : Prop :=
  if port.statesSpeed then 0 ≤ port.value.value t
  else 0 < if port.side.upper then -model.speed port.side.axis t else model.speed port.side.axis t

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
      split_ifs
      · simpa using (Schedule.isPiecewiseLine_value port.value).ite_nonneg inlet (.const _)
      · simpa using (model.isPiecewiseLine_speed port.side.axis).neg.ite_pos inlet (.const _)
      · simpa using (model.isPiecewiseLine_speed port.side.axis).ite_pos inlet (.const _)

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

/-- **The fluid carries as much out as in.** -/
theorem integral_current_eq_zero (model : Model) (t : ℝ) {φ : ℝ³ → ℝ}
    (test : model.device.IsTestSolute 0 φ) :
    ∫ x in model.device.Ω, ⟪model.current t, ∇ φ x⟫ = 0 := by
  have parts : model.current t = ∑ axis, EuclideanSpace.single axis (model.speed axis t) := by
    ext axis
    simp [current, Finset.sum_apply]
  have each (axis : Fin 3) := model.environment.device.integral_inner_gradient axis
    (s := model.speed axis t) (fun moves => by
      unfold speed at moves
      split at moves
      · assumption
      · exact absurd rfl moves) (fun moves upper => by
      unfold speed at moves
      split at moves
      · rename_i low high _ low_eq high_eq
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

variable (model) in
/-- **The stream** that carries the signals. -/
noncomputable def stream (t : ℝ) : model.device.Flow :=
  ⟨(model.fluid t).fst, by
    have value := model.coeFn_fluid t
    refine Device.mem_flow (U := ‖model.current t‖) (value.mono fun x same =>
      (congrArg norm same).le) fun φ test => ?_
    refine Eq.trans (integral_congr_ae ?_) (model.integral_current_eq_zero t test)
    filter_upwards [value] with x same
    rw [same]⟩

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
      model.stream where
  D_pos := Rat.cast_pos.mpr (model.environment.media k).diffusion.2
  inside := bounded
  measurable := by
    have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
    exact Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
      (model.stronglyMeasurable_fluid bounded).aestronglyMeasurable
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
