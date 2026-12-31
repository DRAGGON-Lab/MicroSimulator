module

public import MicroSimulator.Document.Check.Valid /- opensApart -/
public import MicroSimulator.Document.Meaning.Region /- Shape.region -/

/-!
# The device of a document

`Model.device` is the region that the fluid of a document fills, `Model.shell`, with the reservoirs
behind its ports, `Model.tanks`. A reservoir is part of it if some port onto it is open to the
fluid. A wall may cover the others. It is taken to be at a point of such a port, `Model.mouth`, and
holds as much there as its volume.

Where no two ports touch, those of each reservoir keep clear of all others, `Model.areApart`, and a
concentration stands at any levels in the ports, `Model.nonempty_solutes`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MicroSimulator.Model

open Document

variable (model : Model)

/-! ### Ports and reservoirs by number -/

/-- **The region that the fluid of a document fills**, with its ports. -/
noncomputable abbrev shell : Device ℕ :=
  model.environment.device.region.device

open Classical in
/-- **The reservoirs that are open to the fluid**, by their numbers. -/
noncomputable def openTanks : Finset ℕ :=
  (model.numbers.filter fun n => (model.shell.port n).Nonempty).biUnion fun n =>
    (model.tankAt n).toFinset

open Classical in
/-- A point in a port of each reservoir that is open to the fluid. -/
noncomputable def mouth (j : ℕ) : ℝ³ :=
  if found : ∃ x n, model.tankAt n = some j ∧ x ∈ model.shell.port n then found.choose else 0

variable {model}

/-- A number that is not among those of the ports has no port. -/
theorem portAt_eq_none {n : ℕ} (n_notMem : n ∉ model.numbers) : model.portAt n = none :=
  List.getElem?_eq_none (by simpa [numbers] using n_notMem)

/-- What it means that a reservoir is open to the fluid. -/
theorem mem_openTanks_iff {j : ℕ} :
    j ∈ model.openTanks ↔ ∃ x n, model.tankAt n = some j ∧ x ∈ model.shell.port n := by
  classical
  simp only [openTanks, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset, Option.mem_def]
  refine ⟨fun ⟨n, ⟨_, x, x_mem⟩, onto⟩ => ⟨x, n, onto, x_mem⟩, fun ⟨x, n, onto, x_mem⟩ =>
    ⟨n, ⟨?_, x, x_mem⟩, onto⟩⟩
  by_contra n_notMem
  simp [tankAt, portAt_eq_none n_notMem] at onto

/-- The point is in a port of the reservoir. -/
theorem mouth_mem {j : ℕ} (j_mem : j ∈ model.openTanks) :
    ∃ n, model.tankAt n = some j ∧ model.mouth j ∈ model.shell.port n := by
  have found := mem_openTanks_iff.mp j_mem
  rw [mouth, dite_eq_left found]
  exact found.choose_spec

/-! ### The device -/

variable (model)

open Classical in
/-- **The reservoirs of a document**, behind those of its ports that are open to the fluid. -/
noncomputable def tanks : Reservoirs model.shell.port where
  behind n := (model.tankAt n).filter (· ∈ model.openTanks)
  held := model.openTanks
  mouth := model.mouth
  size j := (model.tankOf j).elim 1 fun tank => Real.toNNReal (tank.volume : ℚ)
  renewal j := (model.tankOf j).elim 0 fun tank =>
    (tank.feedFlow : ℝ≥0) / Real.toNNReal (tank.volume : ℚ)
  size_pos j _ := by
    cases model.tankOf j with
    | none => exact one_pos
    | some tank => exact Real.toNNReal_pos.mpr (Rat.cast_pos.mpr tank.volume.2)
  mouth_mem _ j_mem := (mouth_mem j_mem).imp fun _ found => found.2

/-- **The device of a document.** -/
noncomputable def device : Device ℕ := model.shell.withReservoirs model.tanks

/-- **The concentration of a signal in the feed** of each reservoir. -/
noncomputable def feed (k : Fin model.names.signals) (j : ℕ) : ℝ≥0 :=
  (model.tankOf j).elim 0 fun tank => (tank.feed k : ℝ≥0)

variable {model}

/-- Which reservoir is behind a port. -/
theorem behind_eq_iff {n j : ℕ} : model.device.reservoirs.behind n = some j ↔
    model.tankAt n = some j ∧ j ∈ model.openTanks := by
  change (model.tankAt n).filter _ = some j ↔ _
  simp [Option.filter_eq_some_iff]

/-- What a reservoir is fed for each unit of time, by its volume. -/
theorem size_mul_renewal (j : ℕ) :
    (model.device.reservoirs.size j * model.device.reservoirs.renewal j : ℝ) =
      model.feedFlowOf j := by
  change (((model.tankOf j).elim 1 _ : ℝ≥0) * ((model.tankOf j).elim 0 _ : ℝ≥0) : ℝ) = _
  unfold feedFlowOf
  cases model.tankOf j with
  | none => simp
  | some tank =>
    have volume_pos : (0 : ℝ) < (tank.volume : ℚ) := Rat.cast_pos.mpr tank.volume.2
    simp only [Option.elim_some]
    have flow_eq : ((tank.feedFlow : ℝ≥0) : ℝ) = tank.feedFlow := map_nnratCast NNReal.toRealHom _
    rw [NNReal.coe_div, Real.coe_toNNReal _ volume_pos.le, flow_eq,
      mul_div_cancel₀ _ volume_pos.ne']

/-- A number that the document does not list is no port. -/
theorem port_eq_empty : ∀ n ∉ model.numbers, model.device.port n = ∅ := fun _ =>
  model.environment.device.port_eq_empty

/-- Every port is compact. -/
theorem isCompact_port (n : ℕ) : IsCompact (model.device.port n) :=
  model.environment.device.isCompact_port n

section Apart

variable (opens : model.opensApart)
include opens

/-- No two ports of a chamber touch. -/
theorem pairwise_areApart : ∀ walls lattice blocks ports,
    model.environment.device = .chamber walls (some lattice) blocks ports →
      ports.Pairwise (lattice.areApart · ·) := fun walls lattice blocks ports shape => by
  simp only [opensApart, Bool.and_eq_true] at opens
  have apart := opens.1.1.1.1.1
  rw [shape] at apart
  exact of_decide_eq_true apart

/-- **A smooth field stands at any levels** near the ports of a sound document. -/
theorem exists_isTestSolute (level : ℕ → ℝ) :
    ∃ φ, model.shell.untied.IsTestSolute level φ := by
  obtain ⟨_, -, stands⟩ := model.environment.device.exists_isTestSolute (pairwise_areApart opens)
  exact (stands level).imp fun _ found => found.1

/-- So does a concentration, whatever reservoirs are behind them. -/
theorem nonempty_solutes_untied (level : ℕ → ℝ) :
    (model.device.untied.solutes level).Nonempty := by
  obtain ⟨φ, test⟩ := exists_isTestSolute opens level
  have here : model.device.untied.IsTestSolute level φ := ⟨test.smooth, test.compact, test.at_port⟩
  exact ⟨_, here.pair_mem⟩

/-- **A concentration stands at any levels** in the ports that open onto no reservoir. -/
theorem nonempty_solutes (level : ℕ → ℝ) : (model.device.solutes level).Nonempty := by
  obtain ⟨φ, test⟩ := exists_isTestSolute opens fun n =>
    (model.device.reservoirs.behind n).elim (level n) 0
  obtain ⟨_, near⟩ := test.at_port
  have here : model.device.IsTestSolute level φ := ⟨test.smooth, test.compact, 0, near⟩
  exact ⟨_, here.pair_mem⟩

/-- **The ports of each reservoir keep clear of all others.** -/
theorem areApart : model.device.reservoirs.AreApart := by
  refine ⟨fun n j onto => (behind_eq_iff.mp onto).2, fun j j_mem => ⟨?_, ?_⟩⟩
  · obtain ⟨n, onto, mem⟩ := mouth_mem j_mem
    exact ⟨n, behind_eq_iff.mpr ⟨onto, j_mem⟩, mem⟩
  · obtain ⟨φ, test⟩ := exists_isTestSolute opens fun n =>
      if model.device.reservoirs.behind n = some j then 1 else 0
    obtain ⟨_, near⟩ := test.at_port
    exact ⟨φ, test.smooth, test.compact, near⟩

end Apart

end MicroSimulator.Model
