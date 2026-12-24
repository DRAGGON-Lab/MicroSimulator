module

public import MicroSimulator.Coupling.State /- State, Cell.coordinates -/
public import Mathlib.Topology.Constructions.SumProd /- nhds of a sigma type -/

/-!
# States that are near

Two states can only be near where the same cells are alive. Around a state, then, the space of
states is that of the cells, the time, and the signals for one set of names, and `State.nhds_eq`
says so. What is asked of the states near one can be asked of these.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace MicroSimulator

variable {σ κ ξ η M B : Type*} [TopologicalSpace M] {device : Device σ} {l : Filter B}

/-! ### Cells -/

/-- What a cell is varies continuously with it. -/
theorem Cell.continuous_coordinates : Continuous (coordinates : Cell ξ η M → _) :=
  continuous_induced_dom

/-- **Cells come near a cell** if all that they are does. -/
theorem Cell.tendsto {f : B → Cell ξ η M} {cell : Cell ξ η M}
    (x : Tendsto (fun b => (f b).rest.x) l (𝓝 cell.rest.x))
    (p : Tendsto (fun b => (f b).rest.p) l (𝓝 cell.rest.p))
    (len : Tendsto (fun b => (f b).rest.l) l (𝓝 cell.rest.l))
    (r : Tendsto (fun b => (f b).rest.r) l (𝓝 cell.rest.r))
    (C : Tendsto (fun b => (f b).C) l (𝓝 cell.C))
    (q : ∀ s, Tendsto (fun b => (f b).q s) l (𝓝 (cell.q s)))
    (mark : Tendsto (fun b => (f b).mark) l (𝓝 cell.mark))
    (events : ∀ᶠ b in l, (f b).events = cell.events)
    (chances : ∀ sort, ∀ᶠ b in l, (f b).chances sort = cell.chances sort)
    (waited : ∀ sort, Tendsto (fun b => (f b).waited sort) l (𝓝 (cell.waited sort))) :
    Tendsto f l (𝓝 cell) := by
  rw [nhds_induced, tendsto_comap_iff]
  exact (x.prodMk_nhds (p.prodMk_nhds (len.prodMk_nhds (r.prodMk_nhds C)))).prodMk_nhds
    ((tendsto_pi_nhds.mpr q).prodMk_nhds (mark.prodMk_nhds
      ((tendsto_nhds_of_eventually_eq events).prodMk_nhds
        ((tendsto_pi_nhds.mpr fun sort => tendsto_nhds_of_eventually_eq (chances sort)).prodMk_nhds
          (tendsto_pi_nhds.mpr waited)))))

section Parts

variable {f : B → Cell ξ η M} {cell : Cell ξ η M} (tendsto : Tendsto f l (𝓝 cell))
include tendsto

/-- What cells that come near a cell are comes near what it is. -/
private theorem tendsto_coordinates :
    Tendsto (fun b => (f b).coordinates) l (𝓝 cell.coordinates) :=
  (Cell.continuous_coordinates.tendsto cell).comp tendsto

/-- The places come near. -/
theorem _root_.Filter.Tendsto.cell_x : Tendsto (fun b => (f b).rest.x) l (𝓝 cell.rest.x) :=
  (tendsto_coordinates tendsto).fst_nhds.fst_nhds

/-- The axes come near. -/
theorem _root_.Filter.Tendsto.cell_p : Tendsto (fun b => (f b).rest.p) l (𝓝 cell.rest.p) :=
  (tendsto_coordinates tendsto).fst_nhds.snd_nhds.fst_nhds

/-- The lengths come near. -/
theorem _root_.Filter.Tendsto.cell_l : Tendsto (fun b => (f b).rest.l) l (𝓝 cell.rest.l) :=
  (tendsto_coordinates tendsto).fst_nhds.snd_nhds.snd_nhds.fst_nhds

/-- The radii come near. -/
theorem _root_.Filter.Tendsto.cell_r : Tendsto (fun b => (f b).rest.r) l (𝓝 cell.rest.r) :=
  (tendsto_coordinates tendsto).fst_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds

/-- The compressions come near. -/
theorem _root_.Filter.Tendsto.cell_C : Tendsto (fun b => (f b).C) l (𝓝 cell.C) :=
  (tendsto_coordinates tendsto).fst_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds

/-- The levels of each species come near. -/
theorem _root_.Filter.Tendsto.cell_q (s : ξ) : Tendsto (fun b => (f b).q s) l (𝓝 (cell.q s)) :=
  tendsto_pi_nhds.mp (tendsto_coordinates tendsto).snd_nhds.fst_nhds s

/-- The marks come near. -/
theorem _root_.Filter.Tendsto.cell_mark : Tendsto (fun b => (f b).mark) l (𝓝 cell.mark) :=
  (tendsto_coordinates tendsto).snd_nhds.snd_nhds.fst_nhds

/-- The numbers of events are in the end the same. -/
theorem _root_.Filter.Tendsto.cell_events : ∀ᶠ b in l, (f b).events = cell.events :=
  (tendsto_coordinates tendsto).snd_nhds.snd_nhds.snd_nhds.fst_nhds.eventually
    (show ∀ᶠ n in 𝓝 cell.events, n = cell.events by simp)

/-- The numbers of random events are in the end the same. -/
theorem _root_.Filter.Tendsto.cell_chances (sort : η) :
    ∀ᶠ b in l, (f b).chances sort = cell.chances sort :=
  (tendsto_pi_nhds.mp
    (tendsto_coordinates tendsto).snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds sort).eventually
      (show ∀ᶠ n in 𝓝 (cell.chances sort), n = cell.chances sort by simp)

/-- The waits come near. -/
theorem _root_.Filter.Tendsto.cell_waited (sort : η) :
    Tendsto (fun b => (f b).waited sort) l (𝓝 (cell.waited sort)) :=
  tendsto_pi_nhds.mp
    (tendsto_coordinates tendsto).snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds sort

/-- The lengths under load come near. -/
theorem _root_.Filter.Tendsto.cell_pressed_l :
    Tendsto (fun b => (f b).pressed.l) l (𝓝 cell.pressed.l) :=
  (tendsto.cell_l.add tendsto.cell_C.neg).max tendsto_const_nhds

end Parts

/-! ### States -/

namespace State

/-- The state of the cells `alive` with given cells, time, and signals. -/
def ofCells (alive : Finset Name) (p : (alive → Cell ξ η M) × ℝ × (κ → Lp ℝ 2 device.volume)) :
    State device κ ξ η M :=
  ⟨p.2.1, alive, p.1, p.2.2⟩

/-- **States near a state have its cells**, and are near it as those are, the time, and the
signals. -/
theorem nhds_eq (state : State device κ ξ η M) :
    𝓝 state = map (ofCells state.alive) (𝓝 (state.cell, state.t, state.c)) := by
  let e : State device κ ξ η M ≃
      (Σ alive : Finset Name, alive → Cell ξ η M) × ℝ × (κ → Lp ℝ 2 device.volume) :=
    { toFun := coordinates
      invFun := fun p => ⟨p.2.1, p.1.1, p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have pulled : 𝓝 state = comap e (𝓝 (e state)) := nhds_induced _ _
  have split : 𝓝 (e state) = map (Prod.map (Sigma.mk state.alive) id)
      (𝓝 (state.cell, state.t, state.c)) := by
    change 𝓝 ((⟨state.alive, state.cell⟩ : Σ alive : Finset Name, alive → Cell ξ η M),
      (state.t, state.c)) = _
    rw [nhds_prod_eq (x := state.cell), ← Filter.prod_map_map_eq', map_id, ← Sigma.nhds_mk,
      ← nhds_prod_eq]
  rw [pulled, split, ← Filter.map_equiv_symm, Filter.map_map]
  rfl

/-- The time of a state varies continuously with it. -/
theorem continuous_t : Continuous (t : State device κ ξ η M → ℝ) :=
  (continuous_induced_dom (f := coordinates)).snd.fst

/-- States near a state have its cells. -/
theorem eventually_alive_eq (state : State device κ ξ η M) :
    ∀ᶠ near in 𝓝 state, near.alive = state.alive := by
  rw [nhds_eq]
  exact eventually_map.mpr (.of_forall fun _ => rfl)

/-- **Cells, times, and signals come near those of a state** just where the states of them do. -/
theorem tendsto_ofCells {state : State device κ ξ η M}
    {f : B → (state.alive → Cell ξ η M) × ℝ × (κ → Lp ℝ 2 device.volume)} :
    Tendsto (fun b => ofCells state.alive (f b)) l (𝓝 state) ↔
      Tendsto f l (𝓝 (state.cell, state.t, state.c)) := by
  have injective : Function.Injective
      (ofCells state.alive : _ × ℝ × (κ → Lp ℝ 2 device.volume) → State device κ ξ η M) := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ same
    simp only [ofCells, State.mk.injEq, heq_eq_eq, true_and] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    rfl
  rw [nhds_eq, ← comap_map injective (f := 𝓝 (state.cell, state.t, state.c)), tendsto_comap_iff,
    comap_map injective]
  rfl

/-- **States come near a state** if they have in the end its cells, and the cell of each name, the
time, and the signals come near its own. -/
theorem tendsto_of_names {f : B → State device κ ξ η M} {state : State device κ ξ η M}
    (alive : ∀ᶠ b in l, (f b).alive = state.alive) (g : state.alive → B → Cell ξ η M)
    (cells : ∀ i, Tendsto (g i) l (𝓝 (state.cell i)))
    (cell_eq : ∀ i : state.alive, ∀ᶠ b in l, ∀ here : ↑i ∈ (f b).alive,
      (f b).cell ⟨i, here⟩ = g i b)
    (t : Tendsto (fun b => (f b).t) l (𝓝 state.t))
    (c : Tendsto (fun b => (f b).c) l (𝓝 state.c)) : Tendsto f l (𝓝 state) := by
  have made := tendsto_ofCells.mpr ((tendsto_pi_nhds.mpr cells).prodMk_nhds (t.prodMk_nhds c))
  refine made.congr' ?_
  filter_upwards [alive, eventually_all.mpr cell_eq] with b alive cell_eq
  generalize f b = now at *
  obtain ⟨t', alive', cell', c'⟩ := now
  subst alive
  simp only [ofCells, State.mk.injEq, heq_eq_eq, true_and, and_true]
  exact funext fun i => (cell_eq i i.2).symm

end State

end MicroSimulator
