module

public import MicroSimulator.Convergence.Moment /- Moment -/
public import MicroSimulator.Convergence.Excess /- exists_excess_near -/
public import MicroSimulator.Convergence.Run /- exists_run_near_signals -/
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

/-- A run that keeps to what the cells make of readings up to a size keeps to it up to a smaller
one. -/
theorem IsRun.mono {g : FluidGrid ℝ} {record : Record start g} {axis : ℕ → Fin 3} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {H G R R' α D₁ d Δt : ℝ}
    (run : IsRun record axis o behind H G R α D₁ d Δt) (le : R' ≤ R) :
    IsRun record axis o behind H G R' α D₁ d Δt :=
  { run with
    gives := fun n n_lt small => run.gives n n_lt (small.trans le)
    moves := fun n n_lt small => run.moves n n_lt (small.trans le) }

/-- **The first steps of a run** are a run. -/
theorem IsRun.take {g : FluidGrid ℝ} {record : Record start g} {axis : ℕ → Fin 3} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {H G R α D₁ d Δt : ℝ}
    (run : IsRun record axis o behind H G R α D₁ d Δt) {N : ℕ} (le : N ≤ record.N) :
    IsRun { record with N := N } axis o behind H G R α D₁ d Δt :=
  { run with
    laid := fun n n_le => by
      obtain ⟨P', laid, driven⟩ := run.laid n (n_le.trans le)
      exact ⟨P', laid, fun n_lt => driven (n_lt.trans_le le)⟩
    weighs := fun n n_lt => run.weighs n (n_lt.trans_le le)
    p_nonneg := fun n n_lt => run.p_nonneg n (n_lt.trans_le le)
    p_sum_le := fun n n_lt => run.p_sum_le n (n_lt.trans_le le)
    gives := fun n n_lt => run.gives n (n_lt.trans_le le)
    idle := fun n n_lt => run.idle n (n_lt.trans_le le)
    balance := fun n n_lt => run.balance n (n_lt.trans_le le)
    leaks := fun n n_lt => run.leaks n (n_lt.trans_le le)
    moves := fun n n_lt => run.moves n (n_lt.trans_le le)
    c_nonneg := fun n n_le => run.c_nonneg n (n_le.trans le)
    near := fun n n_le => run.near n (n_le.trans le)
    w_nonneg := fun n n_le => run.w_nonneg n (n_le.trans le)
    hears := fun n n_le => run.hears n (n_le.trans le)
    releases := fun n n_lt => run.releases n (n_lt.trans_le le)
    loses := fun n n_lt => run.loses n (n_lt.trans_le le)
    carries := fun n n_lt => run.carries n (n_lt.trans_le le)
    faces := fun n n_lt => run.faces n (n_lt.trans_le le)
    levels := fun n n_lt => run.levels n (n_lt.trans_le le)
    steps := fun n n_lt => run.steps n (n_lt.trans_le le) }

/-- Both hold of a run of either kind. -/
theorem IsAnyRun.mono {g : FluidGrid ℝ} {record : Record start g} {axis : ℕ → Fin 3} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {H G R R' α D₁ d Δt : ℝ}
    (run : IsAnyRun record axis o behind H G R α D₁ d Δt) (le : R' ≤ R) :
    IsAnyRun record axis o behind H G R' α D₁ d Δt :=
  ⟨run.alone, fun crowd => (run.among crowd).mono le⟩

@[inherit_doc IsAnyRun.mono]
theorem IsAnyRun.take {g : FluidGrid ℝ} {record : Record start g} {axis : ℕ → Fin 3} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {H G R α D₁ d Δt : ℝ}
    (run : IsAnyRun record axis o behind H G R α D₁ d Δt) {N : ℕ} (le : N ≤ record.N) :
    IsAnyRun { record with N := N } axis o behind H G R α D₁ d Δt where
  alone lone :=
    { run.alone lone with moves := fun n n_lt => (run.alone lone).moves n (n_lt.trans_le le) }
  among crowd := (run.among crowd).take le

/-- **How a run stays near a solution** until the time `T`: at each step the numbers, what the cells
hear, and each signal are within `ε`. -/
def Record.Keeps {g : FluidGrid ℝ} {alike : Alike limits (reach + 1) start}
    (record : Record alike.state g) (o : ℝ³) (Δt ε : ℝ) (motion : MotionFrom start) : Prop :=
  ∀ n ≤ record.N, ‖record.Z n - numbersOf (motion.cell (n * Δt))‖ ≤ ε ∧
    ‖record.hear n - heardOf motion (n * Δt)‖ ≤ ε ∧
      ∀ k, (∏ a, g.h a) * ∑ i, |record.c n k i - g.siteMean o (motion.c (n * Δt) k).fst i| ≤ ε

/-- **Runs from near moments stay near the solution** from the state. -/
theorem exists_keeps {axis : ℕ → Fin 3} {a b : ℝ} (plain : model.IsPlain axis a b)
    (inRange : InRange limits reach start) (T_pos : 0 < T) (starts : a ≤ start.t)
    (ends : start.t + T < b) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) {H G α D₁ : ℝ} (H_pos : 0 < H)
    (α_pos : 0 < α) (wider : InRange limits (reach + 1) start) :
    ∃ R₀, ∀ {P : Alike limits (reach + 1) start → Prop},
      (∀ᶠ alike in 𝓝 (Alike.self wider), P alike) → ∀ ε > 0,
        ∀ᶠ now in Moment.near limits start, a ≤ now.state.t →
          ∃ alike : Alike limits (reach + 1) start, now.state = alike.state ∧ P alike ∧
            |alike.t - start.t| ≤ ε ∧
            (∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort) ∧
              ∀ R ≥ R₀, ∀ record : Record alike.state now.g,
                IsAnyRun record axis now.o now.behind H G R α D₁ now.d now.Δt → record.c 0 = now.c →
                  record.N * now.Δt ≤ T → record.Keeps now.o now.Δt ε motion := by
  by_cases lone : model.isLone
  · have none := isEmpty_of_isLone lone
    refine ⟨0, fun {P} holds ε ε_pos => ?_⟩
    obtain ⟨d₀, d₀_pos, near⟩ := exists_lone_run_near plain.sound lone wider T_pos.le solves ε_pos
    filter_upwards [Moment.eventually_exists_alike inRange wider (holds.and near)
      (lt_min d₀_pos ε_pos), Moment.eventually_d_lt d₀_pos]
      with now ⟨alike, same, ⟨holds, near⟩, _, clock, numbers, chances⟩ ⟨_, d_lt⟩ _
    refine ⟨alike, same, holds, clock.trans (min_le_right _ _), chances,
      fun R _ record run _ lasts n n_le => ⟨near (numbers.trans (min_le_left _ _)) d_lt.le
        (run.alone lone) lasts n n_le, ?_, fun k => none.elim k⟩⟩
    rw [Subsingleton.elim (record.hear n - heardOf motion (n * now.Δt)) 0, norm_zero]
    exact ε_pos.le
  obtain ⟨q, -, -, B, -, R₀, near⟩ :=
    exists_run_near_signals plain.sound plain.covered (plain.fluid lone) wider T_pos starts
      ends.le solves (G := G) (D₁ := D₁) H_pos α_pos
  refine ⟨R₀, fun {P} holds ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, near⟩ := near ε ε_pos
  let δ : ℝ := min (min d₀ ε) (b - start.t - T)
  have room : 0 < b - start.t - T := by linarith
  have δ_pos : 0 < δ := by positivity
  filter_upwards [Moment.eventually_exists_alike inRange wider (holds.and near) δ_pos,
    Moment.eventually_d_lt d₀_pos, Moment.eventually_off_lt d₀_pos]
    with now ⟨alike, same, ⟨holds, near⟩, radii, clock, numbers, chances⟩ ⟨_, d_lt⟩ off after
  have δ_le : δ ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨alike, same, holds, clock.trans ((min_le_left _ _).trans (min_le_right _ _)), chances,
    fun R R_ge record any begins lasts n n_le => ?_⟩
  have run := any.among lone
  have V_nonneg : 0 ≤ ∏ a, now.g.h a := Finset.prod_nonneg fun a _ => (run.h_pos a).le
  have signals (k : Fin model.names.signals) : (∏ a, now.g.h a) *
      ∑ i, |record.c 0 k i - now.g.siteMean now.o (start.c k) i| ≤ d₀ := by
    rw [begins]
    exact (Finset.single_le_sum (f := fun k => (∏ a, now.g.h a) *
      ∑ i, |now.c k i - now.g.siteMean now.o (start.c k) i|) (fun k _ => mul_nonneg V_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Finset.mem_univ k)).trans
          ((le_abs_self _).trans off.le)
  have late := (abs_le.mp (clock.trans (min_le_right _ _))).2
  rw [same] at after
  obtain ⟨cells, -, amounts, hears⟩ := near radii (clock.trans δ_le) (numbers.trans δ_le) d_lt.le
    (run.mono R_ge) lasts after (by linarith) signals n n_le
  exact ⟨cells, hears, amounts⟩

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
    c := leg.record.c leg.record.N }

/-- **How far a cell is past a cause** of an event at a step, by its numbers in the run and what it
hears there. -/
noncomputable def excess (leg : Leg model) (draws : Draws model.names.Chance) (n : ℕ)
    (i : leg.first.state.alive) (cause : model.Condition ⊕ model.names.Chance) : ℝ :=
  excessAt (start := leg.first.state) draws (leg.record.hear n, leg.record.Z n) i cause

/-- **What a stretch of a run is**: its record is that of a run from the moment at which it begins,
and the cells at the end have the numbers of the last state, and the radii, the marks, and the
counts of random events that they had. -/
structure IsSound (leg : Leg model) (limits : model.Limits) (axis : ℕ → Fin 3) (H G R α D₁ : ℝ) :
    Prop where
  /-- the record is that of a run -/
  run : IsAnyRun leg.record axis leg.first.o leg.first.behind H G R α D₁ leg.first.d leg.first.Δt
  /-- it begins with the concentrations of the moment -/
  begins : leg.record.c 0 = leg.first.c
  /-- the cells have the last numbers -/
  ends : ‖(numbersOf leg.cell : Number leg.first.state → ℝ) - leg.record.Z leg.record.N‖ ≤
    leg.first.d
  /-- no cell gets thicker -/
  r_eq : ∀ i, (leg.cell i).rest.r = (leg.first.state.cell i).rest.r
  /-- each keeps its mark -/
  mark_eq : ∀ i, (leg.cell i).mark = (leg.first.state.cell i).mark
  /-- it has no random event -/
  chances_eq : ∀ i, (leg.cell i).chances = (leg.first.state.cell i).chances
  /-- the cells that are left are in the range of the check -/
  range : leg.last.state ∈ statesInRange limits

end Leg

/-- What a cell has of a number depends on the cell alone. -/
theorem numbersOf_congr {state state' : model.State} {cell : state.alive → model.names.Cell}
    {cell' : state'.alive → model.names.Cell} {i : state.alive} {i' : state'.alive}
    (same : cell i = cell' i') (number) :
    numbersOf cell (i, number) = numbersOf cell' (i', number) := by
  cases number <;> simp only [numbersOf, same]

/-- The amounts by which the site means of two fields differ sum to no more than a multiple of
the distance of the fields. -/
theorem sum_siteMean_sub_le {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    (alone : model.device.reservoirs = .none model.device.port)
    [IsFiniteMeasure model.device.volume]
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω)
    (f f' : Lp ℝ 2 model.device.volume) :
    (∏ a, g.h a) * ∑ i : g.FluidSite, |g.siteMean o f i - g.siteMean o f' i| ≤
      ‖toAmount model.device.volume‖ * ‖f - f'‖ := by
  have volume_eq := model.device.volume_eq_of_alone alone
  have within : g.filled o ⊆ model.device.Ω := iUnion_subset fun i : g.FluidSite => inside i i.2
  have field (f : Lp ℝ 2 model.device.volume) : IntegrableOn f model.device.Ω :=
    (memLp_one_iff_integrable.mp (memLp_one f)).mono_measure volume_eq.ge
  refine (FluidGrid.sum_abs_siteMean_sub_le h_pos ((field f).mono_set within)
    ((field f').mono_set within)).trans ?_
  have whole : ∫ x in g.filled o, |f x - f' x| ≤ ∫ x, |f x - f' x| ∂model.device.volume :=
    (setIntegral_mono_set ((field f).sub (field f')).abs (.of_forall fun _ => abs_nonneg _)
      within.eventuallyLE).trans_eq
        (congrArg (fun μ : Measure ℝ³ => ∫ x, |f x - f' x| ∂μ) volume_eq.symm)
  refine whole.trans (le_trans (le_of_eq ?_) ((toAmount model.device.volume).le_opNorm (f - f')))
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toAmount (f - f'), Lp.coeFn_sub f f'] with x amount same
  rw [amount, same]
  rfl

section Near

variable {axis : ℕ → Fin 3} {a b : ℝ}

/-- **The ends of stretches that take nearly the time `t`** come near the state that the solution
has then. -/
private theorem Leg.tendsto_last (plain : model.IsPlain axis a b)
    (inRange : InRange limits reach start) {H G R α D₁ t : ℝ} (t_mem : t ∈ Icc 0 T)
    (keeps : ∀ ε > 0, ∀ᶠ now in Moment.near limits start, a ≤ now.state.t →
      ∃ alike : Alike limits (reach + 1) start, now.state = alike.state ∧ True ∧
        |alike.t - start.t| ≤ ε ∧
        (∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort) ∧
          ∀ record : Record alike.state now.g,
            IsAnyRun record axis now.o now.behind H G R α D₁ now.d now.Δt → record.c 0 = now.c →
              record.N * now.Δt ≤ T → record.Keeps now.o now.Δt ε (solutionOf start T)) :
    Tendsto Leg.last (comap Leg.first (Moment.near limits start) ⊓ (comap Leg.time (𝓝 t) ⊓
      𝓟 {leg | a ≤ leg.first.state.t ∧ leg.IsSound limits axis H G R α D₁ ∧ leg.time ≤ T}))
        (Moment.near limits (advance start t)) := by
  classical
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have sound := plain.sound
  have covered := plain.covered
  have solves := isSolution_solutionOf sound covered inRange T_nonneg
  obtain ⟨cells_eq, signals_eq⟩ := advance_parts sound covered inRange solves t_mem
  obtain ⟨c_continuous, z_continuous⟩ := continuousOn_solution inRange T_nonneg solves
  obtain ⟨_, later⟩ := inRange.advance sound covered t_mem.1
  set l := comap Leg.first (Moment.near limits start) ⊓ (comap Leg.time (𝓝 t) ⊓
    𝓟 {leg : Leg model | a ≤ leg.first.state.t ∧ leg.IsSound limits axis H G R α D₁ ∧ leg.time ≤ T})
  have first : Tendsto Leg.first l (Moment.near limits start) :=
    tendsto_comap.mono_left inf_le_left
  have time : Tendsto Leg.time l (𝓝 t) :=
    tendsto_comap.mono_left (inf_le_right.trans inf_le_left)
  have legs : ∀ᶠ leg in l, a ≤ leg.first.state.t ∧ leg.IsSound limits axis H G R α D₁ ∧
      leg.time ≤ T := (inf_le_right.trans inf_le_right : l ≤ _) (mem_principal_self _)
  have times : ∀ᶠ leg in l, leg.time ∈ Icc 0 T := legs.mono fun leg ⟨_, sounds, le⟩ =>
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
      first.eventually (Moment.eventually_d_lt (half_pos ε_pos))] with leg near ⟨after, sounds, le⟩
      ⟨_, d_lt⟩
    obtain ⟨alike, same, _, clock, chances, near⟩ := near after
    rcases leg with ⟨⟨g, o, behind, d, Δt, state, c⟩, record, cell⟩
    dsimp only at same
    subst same
    obtain ⟨numbers, -, amounts⟩ := near record sounds.run sounds.begins le _ le_rfl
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
    · have nonneg (k : Fin model.names.signals) := mul_nonneg (Finset.prod_nonneg
        fun a (_ : a ∈ Finset.univ) => ((sounds.run.of_signal k).h_pos a).le) (Finset.sum_nonneg
        fun (i : g.FluidSite) (_ : i ∈ Finset.univ) => abs_nonneg (record.c record.N k i -
          g.siteMean o ((solutionOf start T).c (record.N * Δt) k).fst i))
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
      with leg ⟨alike, inside, _, _, same⟩ ⟨_, sounds, _⟩
    have here : ↑i ∈ leg.first.state.alive := by
      rw [same]
      exact i.2
    rw [mem_preimage, cell_eq i leg here, sounds.mark_eq]
    rcases leg with ⟨⟨g, o, behind, d, Δt, state, c⟩, record, cell⟩
    dsimp only at same here ⊢
    obtain ⟨c', rfl⟩ : ∃ c', state = { alike.state with c := c' } := ⟨_, same⟩
    exact inside
  have radii : ∀ᶠ leg in l, SameRadii leg.last.state (advance start t) := by
    filter_upwards [first.eventually Moment.eventually_sameRadii, legs, alive]
      with leg same ⟨_, sounds, _⟩ alive name here here'
    have r_eq := (advance_cell sound covered inRange t_mem.1 ⟨name, here'⟩).1
    exact (sounds.r_eq ⟨name, here⟩).trans ((same name here here').trans r_eq.symm)
  have small : Tendsto (fun leg : Leg model => leg.last.d) l (𝓝[>] 0) := by
    have near : Tendsto Moment.d (Moment.near limits start) (𝓝[>] 0) :=
      tendsto_comap.mono_left inf_le_left
    have own : Tendsto (fun leg : Leg model => leg.first.d) l (𝓝[>] 0) := near.comp first
    exact own
  refine Moment.tendsto_near small ?_ radii
    (legs.mono fun _ ⟨_, sounds, _⟩ => sounds.range) later.c_nonneg later.c_bounded ?_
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
      · filter_upwards [alive, legs] with leg same ⟨_, sounds, _⟩
        have here : ↑i ∈ leg.first.state.alive := by
          rw [same]
          exact i.2
        rw [cell_eq i leg here]
        obtain ⟨_, range⟩ := sounds.range
        exact range.orderly.pressed ⟨i, here⟩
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
    have fluid := plain.fluid fun lone => (isEmpty_of_isLone lone).false k₀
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
    filter_upwards [legs] with leg ⟨_, sounds, _⟩
    have run := sounds.run.of_signal k₀
    have h_pos := run.h_pos
    have V_nonneg : 0 ≤ ∏ a, leg.first.g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    refine (abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg V_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans_le ?_
    refine le_trans ?_ (add_le_add_left (le_abs_self _) _)
    rw [Moment.off, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    refine le_trans ?_ (add_le_add_right (sum_siteMean_sub_le h_pos fluid.alone laid.inside _ _) _)
    have parts := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun (i : leg.first.g.FluidSite) (_ : i ∈ Finset.univ) => abs_sub_le (leg.last.c k i)
        (leg.first.g.siteMean leg.first.o
        ((solutionOf start T).c leg.time k).fst i)
          (leg.first.g.siteMean leg.first.o ((advance start t).c k) i)) V_nonneg
    rw [Finset.sum_add_distrib, mul_add] at parts
    exact parts

/-- **Stretches of runs from near moments follow the solution.** At each step every cell is nearly
as far past each cause as it is in the solution. If a stretch takes nearly the time `t`, it ends
near the state that the solution has then. -/
theorem Leg.exists_near (plain : model.IsPlain axis a b) (inRange : InRange limits reach start)
    (T_pos : 0 < T) (starts : a ≤ start.t) (ends : start.t + T < b)
    (draws : Draws model.names.Chance) {H G α D₁ : ℝ} (H_pos : 0 < H) (α_pos : 0 < α) :
    ∃ R₀, ∀ R ≥ R₀,
      (∀ γ > 0, ∀ᶠ now in Moment.near limits start, a ≤ now.state.t →
        now.state.alive = start.alive ∧ ∀ leg : Leg model, leg.first = now →
          leg.IsSound limits axis H G R α D₁ → ∀ n ≤ leg.record.N, n * leg.first.Δt ≤ T →
            ∀ i cause,
            |leg.excess draws n i cause -
              excessOf draws (advance start (n * leg.first.Δt)) i cause| ≤ γ) ∧
      ∀ t ∈ Icc 0 T, ∀ V ∈ Moment.near limits (advance start t), ∃ ρ > 0,
        ∀ᶠ now in Moment.near limits start, a ≤ now.state.t → ∀ leg : Leg model, leg.first = now →
          leg.IsSound limits axis H G R α D₁ → leg.time ≤ T → |leg.time - t| < ρ →
            leg.last ∈ V := by
  have T_nonneg := T_pos.le
  have wider : InRange limits (reach + 1) start := inRange.mono (by linarith)
  have sound := plain.sound
  have covered := plain.covered
  have solves := isSolution_solutionOf sound covered inRange T_nonneg
  set motion := solutionOf start T
  obtain ⟨R₀, keeps⟩ := exists_keeps plain inRange T_pos starts ends solves (G := G) (D₁ := D₁)
    H_pos α_pos wider
  refine ⟨R₀, fun R R_ge => ⟨fun γ γ_pos => ?_, fun t t_mem V V_mem => ?_⟩⟩
  · obtain ⟨ε, ε_pos, near⟩ := exists_excess_near sound covered wider T_nonneg solves draws
      γ_pos
    filter_upwards [keeps near ε ε_pos] with now keeps after
    obtain ⟨alike, same, near, -, chances, keeps⟩ := keeps after
    refine ⟨by rw [same], ?_⟩
    rintro ⟨first, record, cell⟩ (rfl : first = now) leg n n_le lasts i cause
    rcases first with ⟨g, o, behind, d, Δt, state, c⟩
    dsimp only at same
    subst same
    have time : (n : ℝ) * Δt ∈ Icc 0 T := ⟨mul_nonneg n.cast_nonneg leg.run.Δt_pos.le, lasts⟩
    obtain ⟨cells, hears, -⟩ := keeps R R_ge { record with N := n } (leg.run.take n_le) leg.begins
      lasts n le_rfl
    exact near chances _ time _ _ hears cells i cause
  · obtain ⟨F, F_mem, G', G'_mem, inside⟩ := mem_inf_iff_superset.mp
      (tendsto_last (H := H) (G := G) (α := α) (D₁ := D₁) (R := R) plain inRange t_mem
        (fun ε ε_pos => (keeps (P := fun _ => True) (.of_forall fun _ => trivial) ε ε_pos).mono
          fun now keeps after => by
            obtain ⟨alike, same, _, clock, chances, keeps⟩ := keeps after
            exact ⟨alike, same, trivial, clock, chances, keeps R R_ge⟩) V_mem)
    obtain ⟨F', F'_mem, F'_le⟩ := mem_comap.mp F_mem
    obtain ⟨G'', G''_mem, S, S_mem, both⟩ := mem_inf_iff_superset.mp G'_mem
    obtain ⟨W, W_mem, W_le⟩ := mem_comap.mp G''_mem
    obtain ⟨ρ, ρ_pos, ball⟩ := Metric.mem_nhds_iff.mp W_mem
    refine ⟨ρ, ρ_pos, ?_⟩
    filter_upwards [F'_mem] with now now_mem after leg first_eq sounds lasts near
    subst first_eq
    exact inside ⟨F'_le now_mem, both ⟨W_le (ball (by rwa [Metric.mem_ball, Real.dist_eq])),
      S_mem ⟨after, sounds, lasts⟩⟩⟩

end Near

end MicroSimulator.Model
