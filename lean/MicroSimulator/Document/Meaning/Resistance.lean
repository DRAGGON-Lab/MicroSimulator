module

public import MicroSimulator.Document.Meaning.Gap /- Shape.resistance -/
public import MicroSimulator.Document.Meaning.Passage /- exists_motion_of_isWay -/
public import MicroSimulator.Document.Meaning.Reservoirs /- Model.device -/
public import MicroSimulator.Flow.Stokes.Viscous /- Resistance.viscous -/

/-!
# What resists the fluid

A document says in one of two ways how the walls of a device hold the fluid back, and
`Model.resistance` is what it says.

* In a *shallow* flow the fluid between the floor and the ceiling moves as one, and at a depth `H`
  they resist it by `12 μ / H²`, `Shape.resistance`.
* In a flow that is *resolved* over the depth, `Environment.noSlip`, the fluid clings to every wall,
  and viscosity resists its shear, `Device.Resistance.viscous`. This needs a floor and a ceiling
  with no port in them, which every chamber with a lattice has whose ports lie in its sides,
  `Shape.between`.

Both let fluid through where the check finds a way for it, `Shape.exists_motion_of_hasWays`: the
velocity of a motion that clings to the walls is also one that a shallow flow admits,
`Model.exists_free`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

namespace Document.Shape

variable {names : Vocabulary}

/-- **A chamber whose ports lie in its sides has a floor and a ceiling.** -/
theorem between {walls : List Wall} {lattice : Lattice} {blocks : Bool}
    {ports : List (Port names)} (sides : ∀ port ∈ ports, port.side.axis ≠ 2)
    (reservoirs : Reservoirs (Shape.chamber walls (some lattice) blocks ports).region.device.port) :
    ((Shape.chamber walls (some lattice) blocks ports).region.device.withReservoirs
      reservoirs).Between (lattice.low 2) (lattice.high 2) where
  inside x x_mem :=
    have inside : x ∈ boxRegion lattice.low lattice.high := Wall.cutAll_subset _ x_mem
    ⟨(inside 2).1.le, (inside 2).2.le⟩
  upright n x x_mem t inside := by
    have inside : x + t • EuclideanSpace.single 2 1 ∈ boxRegion lattice.low lattice.high :=
      Wall.cutAll_subset _ inside
    have opened : x ∈ ports[n]?.elim ∅ lattice.rectangle := Wall.port_cutAll_subset _ n x_mem
    cases port_eq : ports[n]? with
    | none => simp [port_eq] at opened
    | some port =>
      rw [port_eq] at opened
      have across := sides port (List.mem_of_getElem? port_eq)
      have between := inside port.side.axis
      have same : (x + t • EuclideanSpace.single 2 (1 : ℝ) : ℝ³) port.side.axis =
          x port.side.axis := by simp [across]
      rw [same] at between
      have on := opened.2 port.side.axis
      simp only [Lattice.opening, ite_true] at on
      split_ifs at on
      · exact (between.2.trans_le on.1).false
      · exact (between.1.trans_le on.2).false

/-- **The check asks that fluid gets through** from a port that states a speed to one that holds a
pressure, and then it does, even where it clings to the walls. -/
theorem exists_motion_of_hasWays (shape : Shape names) (apart : ∀ walls lattice blocks ports,
      shape = .chamber walls (some lattice) blocks ports → ports.Pairwise (lattice.areApart · ·))
    (reservoirs : Reservoirs shape.region.device.port) {n : ℕ} {port : Port names}
    (port_eq : shape.openings[n]? = some port) (states : port.statesSpeed) (ways : shape.hasWays) :
    ∃ (m : ℕ) (goal : Port names), shape.openings[m]? = some goal ∧ goal.statesSpeed = false ∧
      ∃ U ∈ (shape.region.device.withReservoirs reservoirs).clinging, ∀ level,
        ∀ c ∈ (shape.region.device.withReservoirs reservoirs).untied.solutes level,
          ⟪c.snd, U.fst⟫ = level m - level n := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    obtain ⟨δ, δ_pos, fields⟩ := exists_isTestSolute _ apart
    have port_eq : ports[n]? = some port := port_eq
    have listed := List.mem_of_getElem? port_eq
    simp only [Shape.hasWays, List.all_eq_true] at ways
    have found := ways port listed
    simp only [states, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at found
    obtain ⟨goal, goal_mem, holds, through⟩ := found
    obtain ⟨m, goal_eq⟩ := List.getElem?_of_mem goal_mem
    refine ⟨m, goal, goal_eq, holds, Lattice.exists_motion_of_isWay through rfl rfl ?_ ?_ reservoirs
      δ_pos fun level => ?_⟩
    · change ports[n]?.elim ∅ lattice.rectangle = _
      rw [port_eq]
      rfl
    · change ports[m]?.elim ∅ lattice.rectangle = _
      rw [goal_eq]
      rfl
    · obtain ⟨ψ, test, near⟩ := fields level
      exact ⟨ψ, test, near _ _ _ _ rfl n port port_eq, near _ _ _ _ rfl m goal goal_eq⟩
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => simp [Shape.openings] at port_eq

end Document.Shape

open Document

namespace Model

variable (model : Model)

/-- **The fluid of a document clings to its walls**, between a floor and a ceiling. -/
def Clings : Prop := model.environment.noSlip = true ∧ ∃ a b, model.device.Between a b

/-- **What the floor and the ceiling resist** where the fluid between them moves as one. -/
noncomputable def shallow : model.device.Resistance :=
  model.environment.device.resistance model.environment.viscosity model.tanks

open Classical in
/-- **What resists the fluid**: viscosity where the fluid clings to the walls, and otherwise the
floor and the ceiling of a shallow device. -/
noncomputable def resistance : model.device.Resistance :=
  if clings : model.Clings then
    .viscous (Rat.cast_pos.mpr model.environment.viscosity.2) clings.2.choose_spec.choose_spec
  else model.shallow

variable {model}

section Chamber

variable (opens : model.opensApart) {walls : List Wall} {lattice : Lattice} {blocks : Bool}
  {ports : List (Port model.names)}
  (device : model.environment.device = .chamber walls (some lattice) blocks ports)
include opens device

/-- The chamber of a sound document lies between a floor and a ceiling. -/
theorem between_of_chamber : model.device.Between (lattice.low 2) (lattice.high 2) := by
  have sides : ∀ port ∈ ports, port.side.axis ≠ 2 := by
    simp only [opensApart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at opens
    have listed : model.environment.device.ports = ports := by
      rw [device]
      rfl
    exact listed ▸ opens.1.1.1.1.2
  suffices ∀ (shape : Shape model.names) (tanks : Reservoirs shape.region.device.port),
      shape = .chamber walls (some lattice) blocks ports →
        (shape.region.device.withReservoirs tanks).Between (lattice.low 2) (lattice.high 2) from
    this _ model.tanks device
  rintro _ tanks rfl
  exact Shape.between sides tanks

/-- **A resolved flow clings to the walls** of the chamber of a sound document. -/
theorem clings_of_noSlip (noSlip : model.environment.noSlip) : model.Clings :=
  ⟨noSlip, _, _, between_of_chamber opens device⟩

end Chamber

/-- **Then the motions that it admits cling to the walls.** -/
theorem free_resistance (clings : model.Clings) :
    model.resistance.free = model.device.clinging := by
  rw [resistance, dite_eq_left clings]
  rfl

/-- **And viscosity resists their shear**: `⟪R U, W⟫ = μ ∫ ⟪∇u, ∇w⟫`. -/
theorem inner_resistance (clings : model.Clings) (U W : model.device.VelocityField) :
    ⟪model.resistance.op U, W⟫ = (model.environment.viscosity : ℚ) * ⟪U.snd, W.snd⟫ := by
  rw [resistance, dite_eq_left clings]
  exact Device.Resistance.inner_viscous _ _ U W

/-- **What the check counts on resists the fluid**: no motion through a chamber takes less. -/
theorem leastResistance_le (opens : model.opensApart) {walls : List Wall} {lattice : Lattice}
    {blocks : Bool} {ports : List (Port model.names)}
    (device : model.environment.device = .chamber walls (some lattice) blocks ports)
    (U : model.resistance.free) : ((model.leastResistance lattice : ℚ) : ℝ) * ‖U.1.fst‖ ^ 2 ≤
      ⟪model.resistance.op U.1, U.1⟫ := by
  have μ_pos : (0 : ℝ) < (model.environment.viscosity : ℚ) :=
    Rat.cast_pos.mpr model.environment.viscosity.2
  by_cases noSlip : model.environment.noSlip
  · have clings := clings_of_noSlip opens device noSlip
    have high := lattice.low_lt_high 2
    have slope := Device.norm_sq_le_of_mem_clinging (between_of_chamber opens device)
      ((free_resistance clings).le U.2)
    rw [WithLp.prod_norm_sq_eq_of_L2] at slope
    have height : ((lattice.top 2 - lattice.bottom 2 : ℚ) : ℝ) =
        lattice.high 2 - lattice.low 2 := by push_cast; rfl
    rw [inner_resistance clings, real_inner_self_eq_norm_sq, leastResistance, ite_eq_left noSlip,
      Rat.cast_div, Rat.cast_pow, Rat.cast_mul, height, Rat.cast_ofNat, div_mul_eq_mul_div,
      div_le_iff₀ (by have := sub_pos.mpr high; positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ μ_pos.le
    linarith
  · have shallow : model.resistance = model.shallow := dite_eq_right fun clings => noSlip clings.1
    rw [leastResistance, ite_eq_right noSlip]
    suffices ∀ x, ((12 * model.environment.viscosity /
        (lattice.depth model.environment.device.solid : ℚ) ^ 2 : ℚ) : ℝ) ≤
          12 * (model.environment.viscosity : ℚ) / model.environment.device.depthAt x ^ 2 by
      have least := Device.Resistance.mul_norm_sq_le_byPlace (device := model.device)
        (model.environment.device.measurable_resistance model.environment.viscosity)
        (model.environment.device.resistance_mem model.environment.viscosity) this U.1
      generalize U.1 = V at least ⊢
      rw [shallow]
      exact least
    intro x
    have depth_pos : 0 < model.environment.device.depthAt x := by
      obtain ⟨_, _, least_pos, mem⟩ := model.environment.device.depthAt_mem
      exact least_pos.trans_le (mem x).1
    have depth_le : model.environment.device.depthAt x ≤
        (lattice.depth model.environment.device.solid : ℚ) := by
      rw [device]
      exact Lattice.depthAt_le_depth x
    push_cast
    gcongr

/-- **Fluid that can move while it clings to the walls can move** whichever way the document states
the flow. -/
theorem exists_free {U : model.device.VelocityField} (U_mem : U ∈ model.device.clinging) :
    ∃ W : model.resistance.free, W.1.fst = U.fst := by
  by_cases clings : model.Clings
  · exact ⟨⟨U, (free_resistance clings).ge U_mem⟩, rfl⟩
  · have flows := Device.fst_mem_flow_of_mem_clinging U_mem
    rw [resistance, dite_eq_right clings]
    exact ⟨⟨Device.bare U.fst, flows, rfl⟩, rfl⟩

end Model

end MicroSimulator
