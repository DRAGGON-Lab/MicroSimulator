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
  `Shape.exists_between`.

Both let fluid through where the check finds a way for it, `Shape.exists_motion_of_isGap`: the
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
theorem exists_between {walls : List Wall} {lattice : Lattice} {blocks : Bool}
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
theorem exists_motion_of_isGap (shape : Shape names) (apart : ∀ walls lattice blocks ports,
      shape = .chamber walls (some lattice) blocks ports → ports.Pairwise (lattice.areApart · ·))
    (reservoirs : Reservoirs shape.region.device.port) {n : ℕ} {port : Port names}
    (port_eq : shape.openings[n]? = some port) (states : port.statesSpeed) (gapped : shape.isGap) :
    ∃ (m : ℕ) (goal : Port names), shape.openings[m]? = some goal ∧ goal.statesSpeed = false ∧
      ∃ U ∈ (shape.region.device.withReservoirs reservoirs).clinging, ∀ level,
        ∀ c ∈ (shape.region.device.withReservoirs reservoirs).untied.solutes level,
          ⟪c.snd, U.fst⟫ = level m - level n := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    obtain ⟨δ, δ_pos, fields⟩ := exists_isTestSolute _ apart
    have port_eq : ports[n]? = some port := port_eq
    have listed := List.mem_of_getElem? port_eq
    have some_port : ports.isEmpty = false := by
      cases ports with
      | nil => simp at listed
      | cons => rfl
    simp only [Shape.isGap, some_port, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at gapped
    have found := gapped.2 port listed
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

/-- **A resolved flow clings to the walls** of the chamber of a sound document. -/
theorem clings_of_noSlip (opens : model.opensApart) (noSlip : model.environment.noSlip)
    {walls : List Wall} {lattice : Lattice} {blocks : Bool} {ports : List (Port model.names)}
    (device : model.environment.device = .chamber walls (some lattice) blocks ports) :
    model.Clings := by
  have sides : ∀ port ∈ ports, port.side.axis ≠ 2 := by
    simp only [opensApart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at opens
    have listed : model.environment.device.ports = ports := by
      rw [device]
      rfl
    exact listed ▸ opens.1.1.1.1.2
  refine ⟨noSlip, ?_⟩
  suffices ∀ (shape : Shape model.names) (tanks : Reservoirs shape.region.device.port),
      shape = .chamber walls (some lattice) blocks ports →
        ∃ a b, (shape.region.device.withReservoirs tanks).Between a b from
    this _ model.tanks device
  rintro _ tanks rfl
  exact ⟨_, _, Shape.exists_between sides tanks⟩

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
