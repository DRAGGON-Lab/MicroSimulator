module

public import MicroSimulator.Convergence.Moment /- Moment -/
public import MicroSimulator.Convergence.Excess /- exists_excess_near -/
public import MicroSimulator.Convergence.Rates /- IsCalm -/
public import MicroSimulator.Convergence.Run /- exists_run_near_signals -/
public import MicroSimulator.Convergence.Stocks /- KeepsStock -/
public import MicroSimulator.WellPosedness.Continuity.NearPath /- advance -/

/-!
# A stretch of a run between two events

A `Leg` of a run begins at one moment and ends at another, with the same cells. By the theorem on
runs between events it stays near the solution from any state that it begins near, `exists_keeps`.
This module draws from it what a run through events needs, `Leg.exists_near`. At each step every
cell is nearly as far past each cause as it is in the solution. If the stretch lasts nearly the time
`t`, the moment at which it ends is near the state that the solution has then.

The numbers at the end need not be those of the last step to the last digit, since a run may bring
the axis of a cell back to length one. They are those of cells within the error of it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {reach T : ℝ} {start : model.State}

/-- Both hold of a run of either kind. -/
theorem IsAnyRun.mono {g : FluidGrid ℝ} {record : Record start g} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G R R' α D₁ d Δt : ℝ}
    (run : IsAnyRun record o behind lag H G R α D₁ d Δt) (le : R' ≤ R) :
    IsAnyRun record o behind lag H G R' α D₁ d Δt :=
  ⟨run.alone, fun crowd => (run.among crowd).mono le⟩

@[inherit_doc IsAnyRun.mono]
theorem IsAnyRun.take {g : FluidGrid ℝ} {record : Record start g} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G R α D₁ d Δt : ℝ}
    (run : IsAnyRun record o behind lag H G R α D₁ d Δt) {N : ℕ} (le : N ≤ record.N) :
    IsAnyRun { record with N := N } o behind lag H G R α D₁ d Δt where
  alone lone :=
    { run.alone lone with moves := fun n n_lt => (run.alone lone).moves n (n_lt.trans_le le) }
  among crowd := (run.among crowd).take le

/-- **How a run stays near a solution** until the time `T`: at each step the numbers, what the cells
hear, and each signal are within `ε`. -/
def Record.Keeps {g : FluidGrid ℝ} {alike : Alike limits (reach + 1) start}
    (record : Record alike.state g) (o : ℝ³) (Δt ε : ℝ) (motion : MotionFrom start) : Prop :=
  ∀ n ≤ record.N, ‖record.Z n - numbersOf (motion.cell (n * Δt))‖ ≤ ε ∧
    ‖record.hear n - heardOf motion (n * Δt)‖ ≤ ε ∧
      ∀ k, g.off model.device o (record.c n k) (record.b n k) (motion.c (n * Δt) k).fst ≤ ε

/-- **A record begins at a moment**: its concentrations are within the errors of those that the
moment has, by amount. -/
def Moment.Begins (now : Moment model) {start : model.State} (record : Record start now.g) : Prop :=
  ∀ k, now.g.amount model.device (fun i => record.c 0 k i - now.c k i)
    (fun j => record.b 0 k j - now.b k j) ≤ now.d

/-- **Runs from near moments stay near the solution** from the state, and what they leave has a
bound that is the same for every grid, as has what their cells read. -/
theorem exists_keeps (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (T_pos : 0 < T) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) {lag : ℕ} {H G α D₁ : ℝ} (H_pos : 0 < H)
    (α_pos : 0 < α) (wider : InRange limits (reach + 1) start) :
    ∃ R₀ G', ∀ {P : Alike limits (reach + 1) start → Prop},
      (∀ᶠ alike in 𝓝 (Alike.self wider), P alike) → ∀ ε > 0,
        ∀ᶠ now in Moment.near limits start,
          ∃ alike : Alike limits (reach + 1) start, now.state = alike.state ∧ P alike ∧
            |alike.t - start.t| ≤ ε ∧
            (∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort) ∧
              ∀ R ≥ R₀, ∀ record : Record alike.state now.g,
                IsAnyRun record now.o now.behind lag H G R α D₁ now.d now.Δt →
                  now.Begins record → record.N * now.Δt ≤ T →
                    record.Keeps now.o now.Δt ε motion ∧
                      (¬ model.isLone → record.Leaves now.o now.d G' ∧
                        ∀ n < record.N, ‖record.reads n‖ ≤ G') := by
  by_cases lone : model.isLone
  · have none := isEmpty_of_isLone lone
    refine ⟨0, 0, fun {P} holds ε ε_pos => ?_⟩
    obtain ⟨d₀, d₀_pos, near⟩ := exists_lone_run_near sound lone wider T_pos.le solves ε_pos
    filter_upwards [Moment.eventually_exists_alike inRange wider (holds.and near)
      (lt_min d₀_pos ε_pos), Moment.eventually_d_lt d₀_pos]
      with now ⟨alike, same, ⟨holds, near⟩, _, clock, numbers, chances⟩ ⟨_, d_lt⟩
    refine ⟨alike, same, holds, clock.trans (min_le_right _ _), chances,
      fun R _ record run _ lasts => ⟨fun n n_le => ⟨near (numbers.trans (min_le_left _ _)) d_lt.le
        (run.alone lone) lasts n n_le, ?_, fun k => none.elim k⟩, fun among => absurd lone among⟩⟩
    rw [Subsingleton.elim (record.hear n - heardOf motion (n * now.Δt)) 0, norm_zero]
    exact ε_pos.le
  obtain ⟨R₀, G', near⟩ :=
    exists_run_near_signals sound covered (faces_of_isSound sound lone) wider T_pos solves
      (lag := lag) (G := G) (D₁ := D₁) H_pos α_pos
  refine ⟨R₀, G', fun {P} holds ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, near⟩ := near ε ε_pos
  let δ : ℝ := min (d₀ / 2) ε
  have δ_pos : 0 < δ := by positivity
  filter_upwards [Moment.eventually_exists_alike inRange wider (holds.and near) δ_pos,
    Moment.eventually_d_lt (half_pos d₀_pos), Moment.eventually_off_lt (half_pos d₀_pos)]
    with now ⟨alike, same, ⟨holds, near⟩, radii, clock, numbers, chances⟩ ⟨_, d_lt⟩ off
  have δ_le : δ ≤ d₀ := (min_le_left _ _).trans (half_le_self d₀_pos.le)
  refine ⟨alike, same, holds, clock.trans (min_le_right _ _), chances,
    fun R R_ge record any begins lasts => ?_⟩
  have run := any.among lone
  have signals (k : Fin model.names.signals) :
      now.g.off model.device now.o (record.c 0 k) (record.b 0 k) (start.c k) ≤ d₀ := by
    have own := (Finset.single_le_sum (f := fun k => now.g.off model.device now.o (now.c k)
      (now.b k) (start.c k)) (fun k _ => FluidGrid.amount_nonneg run.h_pos _ _)
        (Finset.mem_univ k)).trans ((le_abs_self _).trans off.le)
    refine (FluidGrid.amount_sub_le run.h_pos _ (now.c k) _ _ (now.b k) _).trans
      ((add_le_add (begins k) own).trans ?_)
    linarith
  obtain ⟨all, leaves⟩ := near radii (clock.trans δ_le) (numbers.trans δ_le)
    (d_lt.le.trans (half_le_self d₀_pos.le)) (run.mono R_ge) lasts signals
  exact ⟨fun n n_le => (all n n_le).imp id And.symm, fun _ => leaves⟩

/-- **A stretch of a run**, from one moment to where its record ends, with the cells that it leaves.
-/
structure Leg (model : Model) where
  /-- the moment at which it begins -/
  first : Moment model
  /-- what the run computes -/
  record : Record first.state first.g
  /-- the cells at the end -/
  cell : first.state.alive → model.names.Cell

namespace Leg

/-- The time that it takes. -/
noncomputable def time (leg : Leg model) : ℝ := leg.record.N * leg.first.Δt

/-- **The moment at which it ends.** -/
noncomputable def last (leg : Leg model) : Moment model :=
  { leg.first with
    state := ⟨leg.first.state.t + leg.time, leg.first.state.alive, leg.cell, leg.first.state.c⟩
    c := leg.record.c leg.record.N
    b := leg.record.b leg.record.N }

/-- **How far a cell is past a cause** of an event at a step, by its numbers in the run and what it
hears there. -/
noncomputable def excess (leg : Leg model) (draws : Draws model.names.Chance) (n : ℕ)
    (i : leg.first.state.alive) (cause : model.Condition ⊕ model.names.Chance) : ℝ :=
  excessAt (start := leg.first.state) draws (leg.record.hear n, leg.record.Z n) i cause

/-- **What a stretch of a run is**: its record is that of a run from the moment at which it begins,
and the cells at the end have the numbers of the last state, and the radii, the marks, and the
counts of random events that they had. -/
structure IsSound (leg : Leg model) (limits : model.Limits) (lag : ℕ) (H G R α D₁ : ℝ) :
    Prop where
  /-- the record is that of a run -/
  run : IsAnyRun leg.record leg.first.o leg.first.behind lag H G R α D₁ leg.first.d leg.first.Δt
  /-- it begins with the concentrations of the moment, but for the errors -/
  begins : leg.first.Begins leg.record
  /-- the cells have the last numbers -/
  ends : ‖(numbersOf leg.cell : Number leg.first.state → ℝ) - leg.record.Z leg.record.N‖ ≤
    leg.first.d
  /-- no cell gets thicker -/
  r_eq : ∀ i, (leg.cell i).rest.r = (leg.first.state.cell i).rest.r
  /-- each keeps its mark -/
  mark_eq : ∀ i, (leg.cell i).mark = (leg.first.state.cell i).mark
  /-- it has no random event -/
  chances_eq : ∀ i, (leg.cell i).chances = (leg.first.state.cell i).chances
  /-- the compression of each is in order -/
  pressed : ∀ i, (leg.cell i).IsPressed
  /-- a cell has its length at rest where nothing pushes -/
  unpressed : model.mechanics.enabled = false → ∀ i, (leg.cell i).C = 0
  /-- no wait is negative -/
  waited_nonneg : ∀ i sort, 0 ≤ (leg.cell i).waited sort
  /-- a cell uses up at most what it has of a species in a step -/
  stock : leg.record.KeepsStock leg.first.d leg.first.Δt
  /-- and has none of it negative at the end if the last amount is not -/
  stocked : ∀ i s, 0 ≤ leg.record.Z leg.record.N (i, .species s) → 0 ≤ (leg.cell i).q s

/-- Where the last amounts of a stretch are not negative, its cells end in the range of the check.
-/
theorem IsSound.range {leg : Leg model} {limits : model.Limits} {lag : ℕ} {H G R α D₁ : ℝ}
    (sounds : leg.IsSound limits lag H G R α D₁) (begins : leg.first.state ∈ statesInRange limits)
    (some : ∀ i s, 0 ≤ leg.record.Z leg.record.N (i, .species s)) :
    leg.last.state ∈ statesInRange limits := by
  obtain ⟨_, within⟩ := begins
  exact within.of_cells _ sounds.r_eq sounds.mark_eq sounds.chances_eq sounds.pressed
    sounds.waited_nonneg sounds.unpressed (fun i s => sounds.stocked i s (some i s))
      within.c_nonneg within.c_bounded

end Leg

/-- What a cell has of a number depends on the cell alone. -/
theorem numbersOf_congr {state state' : model.State} {cell : state.alive → model.names.Cell}
    {cell' : state'.alive → model.names.Cell} {i : state.alive} {i' : state'.alive}
    (same : cell i = cell' i') (number) :
    numbersOf cell (i, number) = numbersOf cell' (i', number) := by
  cases number <;> simp only [numbersOf, same]

section Near

/-- Runs from near moments stay near the solution, and use up no more of a species than there is.
How calm they are is the same for every grid. -/
theorem exists_keeps_stock (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (T_pos : 0 < T) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) {lag : ℕ} {H G α D₁ : ℝ} (H_pos : 0 < H)
    (α_pos : 0 < α) (wider : InRange limits (reach + 1) start) :
    ∃ R₀ G', ∀ {P : Alike limits (reach + 1) start → Prop},
      (∀ᶠ alike in 𝓝 (Alike.self wider), P alike) → ∀ ε > 0,
        ∀ᶠ now in Moment.near limits start,
          ∃ alike : Alike limits (reach + 1) start, now.state = alike.state ∧ P alike ∧
            |alike.t - start.t| ≤ ε ∧
            (∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort) ∧
              ∀ R ≥ R₀, ∀ record : Record alike.state now.g,
                IsAnyRun record now.o now.behind lag H G R α D₁ now.d now.Δt →
                  now.Begins record → record.N * now.Δt ≤ T →
                    record.Keeps now.o now.Δt ε motion ∧
                      (record.IsCalm G' ∧
                        (¬ model.isLone → record.Leaves now.o now.d G' ∧
                          ∀ n < record.N, ‖record.reads n‖ ≤ G')) ∧
                        (record.KeepsStock now.d now.Δt →
                          ∀ i s, 0 ≤ record.Z record.N (i, .species s)) := by
  obtain ⟨A, A_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_heardOf sound covered inRange T_pos.le solves).prodMk
      (continuousOn_solution inRange T_pos.le solves).2)
  obtain ⟨L, L_nonneg, spends⟩ := Alike.exists_spends_le sound wider (A + 1 + 1)
  obtain ⟨R₀, G', keeps⟩ := exists_keeps sound covered inRange T_pos solves (lag := lag) (G := G)
    (D₁ := D₁) H_pos α_pos wider
  obtain ⟨r, hazards⟩ := Alike.exists_hazard_le sound wider (A + 1)
  refine ⟨R₀, max G' (max (A + 1) r), fun {P} holds ε ε_pos => ?_⟩
  filter_upwards [keeps (holds.and (spends.and hazards)) (min ε 1) (by positivity),
    Moment.eventually_d_lt (by positivity : 0 < min 1 (1 / (2 * (L + 1))))]
    with now ⟨alike, same, ⟨holds, spends, hazards⟩, clock, chances, near⟩ ⟨_, d_lt⟩
  refine ⟨alike, same, holds, clock.trans (min_le_left _ _), chances,
    fun R R_ge record run begins lasts => ?_⟩
  obtain ⟨keeps, leaves⟩ := near R R_ge record run begins lasts
  have to_ε := min_le_left ε 1
  have Δt_pos := run.Δt_pos
  have fits (n : ℕ) (n_le : n ≤ record.N) : record.Fits (A + 1) n := by
    obtain ⟨cells, hears, -⟩ := keeps n n_le
    have size := A_le (n * now.Δt) ⟨mul_nonneg n.cast_nonneg Δt_pos.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans lasts⟩
    have to_one := min_le_right ε 1
    exact ⟨(norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add ((norm_snd_le _).trans size) (cells.trans to_one)),
      (norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add ((norm_fst_le _).trans size) (hears.trans to_one))⟩
  have calm : record.IsCalm (max (A + 1) r) := fun n n_le => by
    have size : ‖((record.hear n, record.Z n) : Sensed alike.state)‖ ≤ A + 1 :=
      norm_prod_le_iff.mpr ⟨(fits n n_le).2, (fits n n_le).1⟩
    exact ⟨(fits n n_le).mono (le_max_left _ _), (hazards _ size).trans (le_max_right _ _)⟩
  refine ⟨fun n n_le => ?_, ⟨calm.mono (le_max_right _ _),
    fun among => ⟨(leaves among).1.mono (le_max_left _ _),
      fun n n_lt => ((leaves among).2 n n_lt).trans (le_max_left _ _)⟩⟩, fun stock => ?_⟩
  · obtain ⟨cells, hears, amounts⟩ := keeps n n_le
    exact ⟨cells.trans to_ε, hears.trans to_ε, fun k => (amounts k).trans to_ε⟩
  have short : now.Δt * L ≤ 1 / 2 := by
    have small := (run.Δt_le.trans d_lt.le).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 2 * (L + 1))
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  refine stock.nonneg (M := A + 1) spends (d_lt.le.trans (min_le_left _ _)) Δt_pos.le short le_rfl
    fun n n_lt => fits n n_lt.le

/-- **The ends of stretches that take nearly the time `t`** come near the state that the solution
has then. -/
private theorem Leg.tendsto_last (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) {lag : ℕ} {H G R α D₁ t : ℝ} (t_mem : t ∈ Icc 0 T)
    (keeps : ∀ ε > 0, ∀ᶠ now in Moment.near limits start,
      ∃ alike : Alike limits (reach + 1) start, now.state = alike.state ∧
        |alike.t - start.t| ≤ ε ∧
        (∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort) ∧
          ∀ record : Record alike.state now.g,
            IsAnyRun record now.o now.behind lag H G R α D₁ now.d now.Δt →
              now.Begins record → record.N * now.Δt ≤ T →
                record.Keeps now.o now.Δt ε (solutionOf start T) ∧
                  (record.KeepsStock now.d now.Δt →
                    ∀ i s, 0 ≤ record.Z record.N (i, .species s))) :
    Tendsto Leg.last (comap Leg.first (Moment.near limits start) ⊓ (comap Leg.time (𝓝 t) ⊓
      𝓟 {leg | leg.IsSound limits lag H G R α D₁ ∧ leg.time ≤ T}))
        (Moment.near limits (advance start t)) := by
  classical
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have solves := isSolution_solutionOf sound covered inRange T_nonneg
  obtain ⟨cells_eq, signals_eq⟩ := advance_parts sound covered inRange solves t_mem
  obtain ⟨c_continuous, z_continuous⟩ := continuousOn_solution inRange T_nonneg solves
  obtain ⟨_, later⟩ := inRange.advance sound covered t_mem.1
  set l := comap Leg.first (Moment.near limits start) ⊓ (comap Leg.time (𝓝 t) ⊓
    𝓟 {leg : Leg model | leg.IsSound limits lag H G R α D₁ ∧ leg.time ≤ T})
  have first : Tendsto Leg.first l (Moment.near limits start) :=
    tendsto_comap.mono_left inf_le_left
  have time : Tendsto Leg.time l (𝓝 t) :=
    tendsto_comap.mono_left (inf_le_right.trans inf_le_left)
  have legs : ∀ᶠ leg in l, leg.IsSound limits lag H G R α D₁ ∧
      leg.time ≤ T := (inf_le_right.trans inf_le_right : l ≤ _) (mem_principal_self _)
  have times : ∀ᶠ leg in l, leg.time ∈ Icc 0 T := legs.mono fun leg ⟨sounds, le⟩ =>
    ⟨mul_nonneg (Nat.cast_nonneg _) sounds.run.Δt_pos.le, le⟩
  have within : Tendsto Leg.time l (𝓝[Icc 0 T] t) := tendsto_nhdsWithin_iff.mpr ⟨time, times⟩
  -- the numbers and the signals of the solution then
  have numbers : Tendsto (fun leg : Leg model => (numbersOf ((solutionOf start T).cell leg.time) :
      Number start → ℝ)) l (𝓝 (numbersOf (advance start t).cell)) := by
    rw [cells_eq]
    exact (z_continuous t t_mem).tendsto.comp within
  have signals (k : Fin model.names.signals) : Tendsto (fun leg : Leg model =>
      ((solutionOf start T).c leg.time k).fst) l (𝓝 ((advance start t).c k)) := by
    rw [signals_eq k]
    exact (c_continuous k t t_mem).tendsto.comp within
  -- the cells of the ends, by their names
  let cell (i : start.alive) (leg : Leg model) : model.names.Cell :=
    if here : ↑i ∈ leg.first.state.alive then leg.cell ⟨i, here⟩ else (advance start t).cell i
  have facts (ε : ℝ) (ε_pos : 0 < ε) : ∀ᶠ leg in l,
      leg.first.state.alive = start.alive ∧ |leg.first.state.t - start.t| ≤ ε ∧
        (∀ (i : start.alive) (here : ↑i ∈ leg.first.state.alive), (∀ number,
          |numbersOf leg.cell (⟨i, here⟩, number) -
            numbersOf ((solutionOf start T).cell leg.time) (i, number)| ≤ ε) ∧
          ∀ sort, (leg.cell ⟨i, here⟩).chances sort = (start.cell i).chances sort) ∧
        |leg.last.off fun k => ((solutionOf start T).c leg.time k).fst| ≤
          Fintype.card (Fin model.names.signals) * ε := by
    filter_upwards [first.eventually (keeps (ε / 2) (half_pos ε_pos)), legs,
      first.eventually (Moment.eventually_d_lt (half_pos ε_pos))] with leg near ⟨sounds, le⟩
      ⟨_, d_lt⟩
    obtain ⟨alike, same, clock, chances, near⟩ := near
    rcases leg with ⟨⟨g, o, behind, d, Δt, state, c, b⟩, record, cell⟩
    dsimp only at same
    subst same
    obtain ⟨numbers, -, amounts⟩ := (near record sounds.run sounds.begins le).1 _ le_rfl
    refine ⟨rfl, clock.trans (half_le_self ε_pos.le), fun i here => ⟨fun number => ?_,
      fun sort => ?_⟩, ?_⟩
    · have one := (norm_le_pi_norm _ (i, number)).trans sounds.ends
      have two := (norm_le_pi_norm _ (i, number)).trans numbers
      refine (abs_sub_le _ (record.Z record.N (i, number)) _).trans
        ((add_le_add one two).trans ?_)
      change d + ε / 2 ≤ ε
      change d < ε / 2 at d_lt
      linarith
    · exact (congrFun (sounds.chances_eq ⟨i, here⟩) sort).trans (chances i sort)
    · have nonneg (k : Fin model.names.signals) :
          0 ≤ g.off model.device o (record.c record.N k) (record.b record.N k)
            ((solutionOf start T).c (record.N * Δt) k).fst :=
        FluidGrid.amount_nonneg (sounds.run.of_signal k).h_pos _ _
      refine (abs_of_nonneg (Finset.sum_nonneg fun k _ => nonneg k)).trans_le ?_
      refine (Finset.sum_le_card_nsmul _ _ ε fun k _ =>
        (amounts k).trans (half_le_self ε_pos.le)).trans_eq ?_
      rw [Finset.card_univ, nsmul_eq_mul]
  have alive : ∀ᶠ leg in l, leg.first.state.alive = start.alive :=
    (facts 1 one_pos).mono fun _ fact => fact.1
  have cell_eq (i : start.alive) (leg : Leg model) (here : ↑i ∈ leg.first.state.alive) :
      cell i leg = leg.cell ⟨i, here⟩ := dite_eq_left here
  have marks (i : start.alive) :
      Tendsto (fun leg => (cell i leg).mark) l (𝓝 (start.cell i).mark) := fun W W_mem => by
    have near := (Alike.tendsto_cell (limits := limits) (reach := reach + 1) le_rfl i).cell_mark
    refine mem_map.mpr ?_
    filter_upwards [first.eventually (Moment.eventually_alike inRange (near W_mem)), legs]
      with leg ⟨alike, inside, _, _, same⟩ ⟨sounds, _⟩
    have here : ↑i ∈ leg.first.state.alive := by
      rw [same]
      exact i.2
    rw [mem_preimage, cell_eq i leg here, sounds.mark_eq]
    rcases leg with ⟨⟨g, o, behind, d, Δt, state, c, b⟩, record, cell⟩
    dsimp only at same here ⊢
    obtain ⟨c', rfl⟩ : ∃ c', state = { alike.state with c := c' } := ⟨_, same⟩
    exact inside
  have radii : ∀ᶠ leg in l, SameRadii leg.last.state (advance start t) := by
    filter_upwards [first.eventually Moment.eventually_sameRadii, legs, alive]
      with leg same ⟨sounds, _⟩ alive name here here'
    have r_eq := (advance_cell sound covered inRange t_mem.1 ⟨name, here'⟩).1
    exact (sounds.r_eq ⟨name, here⟩).trans ((same name here here').trans r_eq.symm)
  have ranges : ∀ᶠ leg in l, leg.last.state ∈ statesInRange limits := by
    filter_upwards [first.eventually (keeps 1 one_pos), legs,
      first.eventually Moment.eventually_inRange] with leg near ⟨sounds, le⟩ within
    refine sounds.range within ?_
    obtain ⟨alike, same, _, _, near⟩ := near
    rcases leg with ⟨⟨g, o, behind, d, Δt, state, c, b⟩, record, cell⟩
    dsimp only at same
    subst same
    exact (near record sounds.run sounds.begins le).2 sounds.stock
  have small : Tendsto (fun leg : Leg model => leg.last.d) l (𝓝[>] 0) := by
    have near : Tendsto Moment.d (Moment.near limits start) (𝓝[>] 0) :=
      tendsto_comap.mono_left inf_le_left
    have own : Tendsto (fun leg : Leg model => leg.first.d) l (𝓝[>] 0) := near.comp first
    exact own
  refine Moment.tendsto_near small ?_ radii
    ranges later.c_nonneg later.c_bounded ?_
  · refine State.tendsto_of_names alive cell (fun i => ?_) (fun i => .of_forall fun leg here =>
      (cell_eq i leg here).symm) ?_ tendsto_const_nhds
    · obtain ⟨r_eq, mark_eq, chances_eq⟩ := advance_cell sound covered inRange t_mem.1 i
      refine tendsto_cell_of_numbers (start := advance start t) (f := fun leg i => cell i leg)
        (cell := (advance start t).cell) i (fun number => ?_) ?_ (later.orderly.pressed i) ?_ ?_
          fun sort => ?_
      · refine tendsto_of_tendsto_of_dist (tendsto_pi_nhds.mp numbers (i, number)) ?_
        refine Metric.tendsto_nhds.mpr fun ε ε_pos => ?_
        filter_upwards [facts (ε / 2) (half_pos ε_pos)] with leg ⟨same, _, close, _⟩
        have here : ↑i ∈ leg.first.state.alive := by
          rw [same]
          exact i.2
        rw [numbersOf_congr (state := advance start t) (state' := leg.first.state)
          (cell := fun i => cell i leg) (cell' := leg.cell) (i := i) (i' := ⟨i, here⟩)
            (cell_eq i leg here), dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm,
              Real.dist_eq]
        exact ((close i here).1 number).trans_lt (half_lt_self ε_pos)
      · filter_upwards [alive, legs] with leg same ⟨sounds, _⟩
        have here : ↑i ∈ leg.first.state.alive := by
          rw [same]
          exact i.2
        rw [cell_eq i leg here]
        exact sounds.pressed ⟨i, here⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [alive, radii] with leg same radii
        have here : ↑i ∈ leg.first.state.alive := by
          rw [same]
          exact i.2
        rw [cell_eq i leg here]
        exact (radii i here i.2).symm
      · rw [mark_eq]
        exact marks i
      · filter_upwards [facts 1 one_pos] with leg ⟨same, _, close, _⟩
        have here : ↑i ∈ leg.first.state.alive := by
          rw [same]
          exact i.2
        rw [cell_eq i leg here, chances_eq]
        exact (close i here).2 sort
    · refine Tendsto.add (Metric.tendsto_nhds.mpr fun ε ε_pos => ?_) time
      filter_upwards [facts (ε / 2) (half_pos ε_pos)] with leg ⟨_, clock, _⟩
      rw [Real.dist_eq]
      exact clock.trans_lt (half_lt_self ε_pos)
  · -- the concentrations
    rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
    · simpa [Moment.off] using tendsto_const_nhds
    have finite := model.device.isFiniteMeasure_volume (isBounded_device sound k₀)
    set m : ℝ := (Fintype.card (Fin model.names.signals) : ℝ)
    have m_nonneg : 0 ≤ m := Nat.cast_nonneg _
    have near : Tendsto (fun leg : Leg model =>
        leg.last.off fun k => ((solutionOf start T).c leg.time k).fst) l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε ε_pos => ?_
      filter_upwards [facts (ε / (m + 1)) (by positivity)] with leg ⟨_, _, _, amounts⟩
      rw [Real.dist_eq, sub_zero]
      refine amounts.trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    have moved : Tendsto (fun leg : Leg model => ∑ k, ‖toAmount model.device.volume‖ *
        ‖((solutionOf start T).c leg.time k).fst - (advance start t).c k‖) l (𝓝 0) := by
      have each (k : Fin model.names.signals) :=
        ((tendsto_iff_norm_sub_tendsto_zero.mp (signals k)).const_mul
          ‖toAmount model.device.volume‖)
      simpa using tendsto_finsetSum Finset.univ fun k _ => each k
    refine squeeze_zero_norm' ?_ (by simpa using near.abs.add moved)
    filter_upwards [legs] with leg ⟨sounds, _⟩
    have run := sounds.run.of_signal k₀
    have h_pos := run.h_pos
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    refine (abs_of_nonneg (Finset.sum_nonneg fun k _ =>
      FluidGrid.amount_nonneg h_pos _ _)).trans_le ?_
    refine le_trans ?_ (add_le_add_left (le_abs_self _) _)
    rw [Moment.off, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    exact (FluidGrid.amount_sub_le (device := model.device) h_pos (leg.last.c k)
      (fun i => leg.first.g.siteMean leg.first.o ((solutionOf start T).c leg.time k).fst i)
      (fun i => leg.first.g.siteMean leg.first.o ((advance start t).c k) i) (leg.last.b k)
      (fun j => ((solutionOf start T).c leg.time k).fst (model.device.reservoirs.mouth j))
      fun j => (advance start t).c k (model.device.reservoirs.mouth j)).trans
        (add_le_add_right (off_siteMean_le h_pos laid.inside _ _) _)

/-- **Stretches of runs from near moments follow the solution.** At each step every cell is nearly
as far past each cause as it is in the solution. If a stretch takes nearly the time `t`, it ends
near the state that the solution has then. How calm it is and what it leaves have a bound. -/
theorem Leg.exists_near (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start)
    (T_pos : 0 < T) (draws : Draws model.names.Chance) {lag : ℕ} {H G α D₁ : ℝ} (H_pos : 0 < H)
    (α_pos : 0 < α) :
    ∃ R₀ G', ∀ R ≥ R₀,
      (∀ᶠ now in Moment.near limits start, ∀ leg : Leg model, leg.first = now →
        leg.IsSound limits lag H G R α D₁ → leg.time ≤ T →
          leg.record.IsCalm G' ∧
            (¬ model.isLone → leg.record.Leaves leg.first.o leg.first.d G')) ∧
      (∀ γ > 0, ∀ᶠ now in Moment.near limits start,
        now.state.alive = start.alive ∧ ∀ leg : Leg model, leg.first = now →
          leg.IsSound limits lag H G R α D₁ → ∀ n ≤ leg.record.N, n * leg.first.Δt ≤ T →
            ∀ i cause,
            |leg.excess draws n i cause -
              excessOf draws (advance start (n * leg.first.Δt)) i cause| ≤ γ) ∧
      ∀ t ∈ Icc 0 T, ∀ V ∈ Moment.near limits (advance start t), ∃ ρ > 0,
        ∀ᶠ now in Moment.near limits start, ∀ leg : Leg model, leg.first = now →
          leg.IsSound limits lag H G R α D₁ → leg.time ≤ T → |leg.time - t| < ρ →
            leg.last ∈ V := by
  have T_nonneg := T_pos.le
  have wider : InRange limits (reach + 1) start := inRange.mono (by linarith)
  have solves := isSolution_solutionOf sound covered inRange T_nonneg
  set motion := solutionOf start T
  obtain ⟨R₀, G', keeps⟩ := exists_keeps_stock sound covered inRange T_pos solves
    (lag := lag) (G := G) (D₁ := D₁)
    H_pos α_pos wider
  refine ⟨R₀, G', fun R R_ge => ⟨?_, fun γ γ_pos => ?_, fun t t_mem V V_mem => ?_⟩⟩
  · filter_upwards [keeps (P := fun _ => True) (.of_forall fun _ => trivial) 1 one_pos]
      with now keeps
    obtain ⟨alike, same, -, -, -, keeps⟩ := keeps
    rintro ⟨first, record, cell⟩ (rfl : first = now) leg lasts
    rcases first with ⟨g, o, behind, d, Δt, state, c, b⟩
    dsimp only at same
    subst same
    exact (keeps R R_ge record leg.run leg.begins lasts).2.1.imp_right
      fun leaves among => (leaves among).1
  · obtain ⟨ε, ε_pos, near⟩ := exists_excess_near sound covered wider T_nonneg solves draws
      γ_pos
    filter_upwards [keeps near ε ε_pos] with now keeps
    obtain ⟨alike, same, near, -, chances, keeps⟩ := keeps
    refine ⟨by rw [same], ?_⟩
    rintro ⟨first, record, cell⟩ (rfl : first = now) leg n n_le lasts i cause
    rcases first with ⟨g, o, behind, d, Δt, state, c, b⟩
    dsimp only at same
    subst same
    have time : (n : ℝ) * Δt ∈ Icc 0 T := ⟨mul_nonneg n.cast_nonneg leg.run.Δt_pos.le, lasts⟩
    obtain ⟨cells, hears, -⟩ := (keeps R R_ge { record with N := n } (leg.run.take n_le) leg.begins
      lasts).1 n le_rfl
    exact near chances _ time _ _ hears cells i cause
  · obtain ⟨F, F_mem, S', S'_mem, inside⟩ := mem_inf_iff_superset.mp
      (tendsto_last (H := H) (lag := lag) (G := G) (α := α) (D₁ := D₁) (R := R) sound covered
        inRange t_mem
        (fun ε ε_pos => (keeps (P := fun _ => True) (.of_forall fun _ => trivial) ε ε_pos).mono
          fun now keeps => by
            obtain ⟨alike, same, _, clock, chances, keeps⟩ := keeps
            exact ⟨alike, same, clock, chances, fun record run begins lasts =>
              (keeps R R_ge record run begins lasts).imp id And.right⟩) V_mem)
    obtain ⟨F', F'_mem, F'_le⟩ := mem_comap.mp F_mem
    obtain ⟨G'', G''_mem, S, S_mem, both⟩ := mem_inf_iff_superset.mp S'_mem
    obtain ⟨W, W_mem, W_le⟩ := mem_comap.mp G''_mem
    obtain ⟨ρ, ρ_pos, ball⟩ := Metric.mem_nhds_iff.mp W_mem
    refine ⟨ρ, ρ_pos, ?_⟩
    filter_upwards [F'_mem] with now now_mem leg first_eq sounds lasts near
    subst first_eq
    exact inside ⟨F'_le now_mem, both ⟨W_le (ball (by rwa [Metric.mem_ball, Real.dist_eq])),
      S_mem ⟨sounds, lasts⟩⟩⟩

end Near

end MicroSimulator.Model
