module

public import MicroSimulator.Coupling.NearState /- State.ofCells -/
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic /- StronglyMeasurable -/
public import Mathlib.Topology.MetricSpace.Gluing /- the metric of a sigma type -/

/-!
# States that chance decides

A state that depends on chance has a distribution if it is a measurable function of what is drawn.
States are put together from many parts, some of which, such as the marks of cells, take their
values in spaces with no countable dense set. In such a space two measurable functions do not always
make one. *Strongly measurable* functions do: those that are limits of functions with finitely many
values. So that is what is asked here of each part, and `State.stronglyMeasurable_of_names`
concludes it for a state from its cells by name.
-/

@[expose] public section

open Filter Topology MeasureTheory TopologicalSpace Set

namespace MicroSimulator

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Strongly measurable functions -/

section General

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- **A function that countably many choose from** is strongly measurable if each of them is, and so
is the choice. -/
theorem stronglyMeasurable_choose [PseudoMetrizableSpace E] {ι : Type*} [Countable ι] {n : Ω → ι}
    (choice : ∀ k, MeasurableSet {ω | n ω = k}) {f : Ω → E} {h : ι → Ω → E}
    (each : ∀ k, StronglyMeasurable (h k)) (eq : ∀ ω, f ω = h (n ω) ω) : StronglyMeasurable f := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨fun U open_U => ?_, ?_⟩
  · have : f ⁻¹' U = ⋃ k, {ω | n ω = k} ∩ h k ⁻¹' U := by
      ext ω
      simp [eq ω]
    rw [this]
    exact .iUnion fun k => (choice k).inter ((each k).measurable open_U)
  · refine (IsSeparable.iUnion fun k => (each k).isSeparable_range).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact mem_iUnion.mpr ⟨n ω, ω, (eq ω).symm⟩

/-- **What is computed where a condition holds** is strongly measurable if the condition is
measurable and the result is there a strongly measurable function. -/
theorem stronglyMeasurable_dite {Y : Type*} {P : Ω → Prop} [DecidablePred P]
    (condition : MeasurableSet {ω | P ω}) (F : Y → E) {d : ∀ ω, P ω → Y} {other : Y} {g : Ω → E}
    (measurable : StronglyMeasurable g) (eq : ∀ ω here, F (d ω here) = g ω) :
    StronglyMeasurable fun ω => F (if here : P ω then d ω here else other) := by
  have same : (fun ω => F (if here : P ω then d ω here else other)) =
      fun ω => if P ω then g ω else F other := by
    funext ω
    split_ifs with here
    · exact eq ω here
    · rfl
  rw [same]
  exact measurable.ite condition stronglyMeasurable_const

/-- **Finitely many strongly measurable functions make one.** -/
theorem stronglyMeasurable_pi {ι : Type*} [Finite ι] {f : Ω → ι → E}
    (each : ∀ i, StronglyMeasurable fun ω => f ω i) : StronglyMeasurable f := by
  have := Fintype.ofFinite ι
  let steps (n : ℕ) : SimpleFunc Ω (ι → E) :=
    { toFun := fun ω i => (each i).approx n ω
      measurableSet_fiber' := fun x => by
        have : (fun ω i => (each i).approx n ω) ⁻¹' {x} = ⋂ i, (each i).approx n ⁻¹' {x i} := by
          ext ω
          simp [funext_iff]
        rw [this]
        exact .iInter fun i => SimpleFunc.measurableSet_fiber _ _
      finite_range' := by
        refine (Finite.pi fun i => ((each i).approx n).finite_range).subset ?_
        rintro _ ⟨ω, rfl⟩ i _
        exact mem_range_self ω }
  exact ⟨steps, fun ω => tendsto_pi_nhds.mpr fun i => (each i).tendsto_approx ω⟩

/-- **A continuous function of a strongly measurable one** is so where it is continuous on a set
that holds all the values. -/
theorem _root_.ContinuousOn.comp_stronglyMeasurable [PseudoMetrizableSpace X] {g : X → E}
    {s : Set X} (continuous : ContinuousOn g s) {f : Ω → X} (measurable : StronglyMeasurable f)
    (mem : ∀ ω, f ω ∈ s) : StronglyMeasurable fun ω => g (f ω) :=
  (continuousOn_iff_continuous_domRestrict.mp continuous).comp_stronglyMeasurable
    ((Embedding.comp_stronglyMeasurable_iff (f := fun ω => (⟨f ω, mem ω⟩ : s))
      IsEmbedding.subtypeVal).mp measurable)

end General

/-! ### Cells -/

section Cells

variable {ξ η M : Type*} [Finite ξ] [Finite η] [TopologicalSpace M] [MetrizableSpace M]

/-- A cell is what its coordinates say. -/
theorem Cell.isEmbedding_coordinates {ξ η M : Type*} [TopologicalSpace M] :
    IsEmbedding (Cell.coordinates : Cell ξ η M → _) where
  eq_induced := rfl
  injective := by
    rintro ⟨⟨x, p, l, r, _, _, _⟩, C, q, mark, events, chances, waited⟩
      ⟨⟨x', p', l', r', _, _, _⟩, C', q', mark', events', chances', waited'⟩
        same
    simp only [coordinates, Prod.mk.injEq] at same
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := same
    rfl

/-- The topology of cells comes from a metric. -/
instance : MetrizableSpace (Cell ξ η M) :=
  have := Fintype.ofFinite ξ
  have := Fintype.ofFinite η
  Cell.isEmbedding_coordinates.metrizableSpace

/-- **A cell that chance decides** is strongly measurable if all that it is is so. -/
theorem Cell.stronglyMeasurable {f : Ω → Cell ξ η M}
    (x : StronglyMeasurable fun ω => (f ω).rest.x) (p : StronglyMeasurable fun ω => (f ω).rest.p)
    (l : StronglyMeasurable fun ω => (f ω).rest.l) (r : StronglyMeasurable fun ω => (f ω).rest.r)
    (C : StronglyMeasurable fun ω => (f ω).C) (q : ∀ s, StronglyMeasurable fun ω => (f ω).q s)
    (mark : StronglyMeasurable fun ω => (f ω).mark)
    (events : StronglyMeasurable fun ω => (f ω).events)
    (chances : ∀ sort, StronglyMeasurable fun ω => (f ω).chances sort)
    (waited : ∀ sort, StronglyMeasurable fun ω => (f ω).waited sort) : StronglyMeasurable f := by
  have := Fintype.ofFinite ξ
  have := Fintype.ofFinite η
  exact (Embedding.comp_stronglyMeasurable_iff Cell.isEmbedding_coordinates).mp
    ((x.prodMk (p.prodMk (l.prodMk (r.prodMk C)))).prodMk ((stronglyMeasurable_pi q).prodMk
      (mark.prodMk (events.prodMk ((stronglyMeasurable_pi chances).prodMk
        (stronglyMeasurable_pi waited))))))

end Cells

/-! ### States -/

namespace State

variable {σ κ ξ η M : Type*} [TopologicalSpace M] {device : Device σ}

/-- A state is what its coordinates say. -/
theorem isEmbedding_coordinates :
    IsEmbedding (coordinates : State device κ ξ η M → _) where
  eq_induced := rfl
  injective := by
    rintro ⟨t, alive, cell, c⟩ ⟨t', alive', cell', c'⟩ same
    simp only [coordinates, Prod.mk.injEq, Sigma.mk.injEq] at same
    obtain ⟨⟨rfl, same⟩, rfl, rfl⟩ := same
    obtain rfl := eq_of_heq same
    rfl

variable [Finite κ] [Finite ξ] [Finite η] [MetrizableSpace M]

/-- The topology of states comes from a metric. -/
instance : MetrizableSpace (State device κ ξ η M) := by
  have := Fintype.ofFinite κ
  let (alive : Finset Name) : MetricSpace (alive → Cell ξ η M) := metrizableSpaceMetric _
  let : MetricSpace (Σ alive : Finset Name, alive → Cell ξ η M) := Metric.Sigma.metricSpace
  exact isEmbedding_coordinates.metrizableSpace

open Classical in
/-- The cell with a name, or another where no living cell has the name. -/
noncomputable def cellOr (other : Cell ξ η M) (state : State device κ ξ η M) (name : Name) :
    Cell ξ η M :=
  if here : name ∈ state.alive then state.cell ⟨name, here⟩ else other

omit [Finite κ] [Finite ξ] [Finite η] [MetrizableSpace M] [TopologicalSpace M] in
/-- The cell of a living cell's name is that cell. -/
theorem cellOr_of_mem (other : Cell ξ η M) {state : State device κ ξ η M} {name : Name}
    (here : name ∈ state.alive) : cellOr other state name = state.cell ⟨name, here⟩ :=
  dite_eq_left here

omit [Finite κ] [Finite ξ] [Finite η] [MetrizableSpace M] [TopologicalSpace M] in
/-- Of any other name it is the other. -/
theorem cellOr_of_notMem (other : Cell ξ η M) {state : State device κ ξ η M} {name : Name}
    (gone : name ∉ state.alive) : cellOr other state name = other :=
  dite_eq_right gone

omit [Finite κ] [Finite ξ] [Finite η] [MetrizableSpace M] in
/-- The cell with a name varies continuously with the state. -/
theorem continuous_cellOr (other : Cell ξ η M) (name : Name) :
    Continuous fun state : State device κ ξ η M => cellOr other state name := by
  refine continuous_iff_continuousAt.mpr fun state => ?_
  unfold ContinuousAt
  rw [nhds_eq, tendsto_map'_iff]
  by_cases here : name ∈ state.alive
  · have same : cellOr other state name = state.cell ⟨name, here⟩ :=
      cellOr_of_mem other here
    change Tendsto _ _ (𝓝 (cellOr other state name))
    rw [same]
    refine (tendsto_pi_nhds.mp (continuous_fst.tendsto (state.cell, state.t, state.c))
      ⟨name, here⟩).congr fun p => ?_
    exact (cellOr_of_mem other (state := ofCells state.alive p) here).symm
  · have same : cellOr other state name = other := cellOr_of_notMem other here
    change Tendsto _ _ (𝓝 (cellOr other state name))
    rw [same]
    exact tendsto_const_nhds.congr fun p =>
      (cellOr_of_notMem other (state := ofCells state.alive p) here).symm

/-- **A state that chance decides** is strongly measurable if its time, its signals, and the cell of
each name are so. -/
theorem stronglyMeasurable_of_names {f : Ω → State device κ ξ η M} (other : Cell ξ η M)
    (alive : ∀ name, MeasurableSet {ω | name ∈ (f ω).alive})
    (cells : ∀ name, StronglyMeasurable fun ω => cellOr other (f ω) name)
    (t : StronglyMeasurable fun ω => (f ω).t) (c : StronglyMeasurable fun ω => (f ω).c) :
    StronglyMeasurable f := by
  have choice (names : Finset Name) : MeasurableSet {ω | (f ω).alive = names} := by
    have : {ω | (f ω).alive = names} =
        ⋂ name, {ω | name ∈ (f ω).alive ↔ name ∈ names} := by
      ext ω
      simp [Finset.ext_iff]
    rw [this]
    refine .iInter fun name => ?_
    by_cases here : name ∈ names
    · simpa [here] using alive name
    · have : {ω | name ∈ (f ω).alive ↔ name ∈ names} = {ω | name ∈ (f ω).alive}ᶜ := by
        ext ω
        simp [here]
      exact this ▸ (alive name).compl
  have continuous (names : Finset Name) :
      Continuous fun p : (names → Cell ξ η M) × ℝ × (κ → Lp ℝ 2 device.volume) =>
        (ofCells names p : State device κ ξ η M) := by
    refine continuous_induced_rng.mpr ?_
    exact ((continuous_sigmaMk (σ := fun names : Finset Name => names → Cell ξ η M)
      (i := names)).comp continuous_fst).prodMk continuous_snd
  refine stronglyMeasurable_choose choice (h := fun names ω =>
    ofCells names (fun i => cellOr other (f ω) i, (f ω).t, (f ω).c)) (fun names =>
      (continuous names).comp_stronglyMeasurable
        ((stronglyMeasurable_pi (ι := names) fun i => cells i).prodMk (t.prodMk c))) fun ω => ?_
  have (i : (f ω).alive) : cellOr other (f ω) i = (f ω).cell i :=
    cellOr_of_mem other i.2
  simp only [this]
  rfl

end State

end MicroSimulator
