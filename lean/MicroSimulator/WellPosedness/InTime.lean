module

public import MicroSimulator.Document.Meaning.Capped /- coupled_capped, agrees_capped -/
public import MicroSimulator.WellPosedness.Boundedness.Short /- IsShort, IsCeiling -/
public import MicroSimulator.WellPosedness.Continuity.NearState /- Filter.Tendsto.mark_strain -/
public import MicroSimulator.WellPosedness.Statement /- IsWellPosed -/

/-!
# Colonies whose cells divide in time

Where every cell of a document divides in time, the check looks at the document in which growth
takes no cell for longer than a cap. This is why that is enough. No cell of the colony, or of one
that starts near it, gets longer than some number. For a cap above that number the two documents
have the same histories, `isHistory_capped`, and a history crosses its thresholds cleanly in one if
it does in the other. So the document is well-posed if the ones with a cap are,
`isWellPosed_of_capped`.

The cap is chosen from the start. No one cap serves all starts, since a colony may start with a cell
of any length.
-/

@[expose] public section

open MeasureTheory Set Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {Λ : ℝ} {cap : ℚ≥0} {start : model.State} {T : ℝ}
  {draws : Draws model.names.Chance}

/-- A document may start from the same states with a cap. -/
theorem starts_capped (cap : ℚ≥0) : (model.capped cap).starts = model.starts := by
  have range := rangeOf_capped (model := model) cap
  refine Set.ext fun state => ⟨fun start => ?_, fun start => ?_⟩
  · have least := start.least_radius
    have greatest := start.greatest_radius
    have held := start.properties
    rw [range] at least greatest held
    exact ⟨least, greatest, start.pressed, start.unpressed, start.species_nonneg,
      fun i => ⟨(held i).least, (held i).greatest, (held i).counts⟩, start.links_le,
      start.c_nonneg, start.c_bounded, start.waited_eq, start.apart⟩
  · have least := start.least_radius
    have greatest := start.greatest_radius
    have held := start.properties
    rw [← range] at least greatest held
    exact ⟨least, greatest, start.pressed, start.unpressed, start.species_nonneg,
      fun i => ⟨(held i).least, (held i).greatest, (held i).counts⟩, start.links_le,
      start.c_nonneg, start.c_bounded, start.waited_eq, start.apart⟩

/-- **The two agree in a posture of short cells**, whose rods are those of the cells under their
loads. -/
theorem IsShort.agrees {now : model.Posture} (short : IsShort Λ now.toState) (le : Λ ≤ cap)
    (rod_eq : ∀ i, now.rod i = (now.cell i).pressed) :
    model.coupled.Agrees (model.capped cap).rules (model.capped cap).events (cappedKind cap)
      now := by
  refine agrees_capped fun i => ?_
  cases idle : (model.strain (now.cell i).mark.strain).isIdle with
  | true =>
    simp only [Strain.isIdle, Bool.and_eq_true, Option.isNone_iff_eq_none] at idle
    exact .inl idle.1.1.1
  | false =>
    refine .inr ?_
    rw [rod_eq i]
    exact (short i idle).2.2.trans le

/-- **A history of one is a history of the other**, from short cells. -/
theorem isHistory_capped (divides : model.dividesInTime) (ceiling : model.IsCeiling Λ)
    (le : Λ ≤ cap) (short : IsShort Λ start) {N : ℕ} {stretch : ℕ → model.Stretch} :
    (model.capped cap).coupled.IsHistory draws start T N stretch ↔
      model.coupled.IsHistory draws start T N stretch := by
  constructor
  · intro history
    have ceiling' : (model.capped cap).IsCeiling Λ :=
      ⟨ceiling.nonneg, ceiling.radius_le, ceiling.drawn_le⟩
    have along := IsShort.run (model := model.capped cap) divides ceiling' short history.toIsRun
    rw [coupled_capped] at history
    exact history.ruledBy fun j j_le t t_mem =>
      (IsShort.agrees (model := model) (along j j_le t t_mem) le
        ((history.solves j j_le).rod_eq_pressed t_mem)).symm
  · intro history
    have along := IsShort.run divides ceiling short history.toIsRun
    rw [coupled_capped]
    exact history.ruledBy fun j j_le t t_mem =>
      (along j j_le t t_mem).agrees le ((history.solves j j_le).rod_eq_pressed t_mem)

/-- So the two reach the same states. -/
theorem reaches_capped (divides : model.dividesInTime) (ceiling : model.IsCeiling Λ)
    (le : Λ ≤ cap) (short : IsShort Λ start) {stop : model.State} :
    (model.capped cap).coupled.Reaches draws start T stop ↔
      model.coupled.Reaches draws start T stop :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_left fun _ => isHistory_capped divides ceiling le short

/-- **Cells stay short for some time**, if their ceiling is raised. -/
theorem IsShort.exists_lasts (short : IsShort Λ start) (T_pos : 0 < T)
    {motion : Motion model.device (Fin model.names.signals) (Fin model.names.species)
      model.names.Chance (Mark model.names) start.alive}
    (solves : model.coupled.IsSolution T start motion) :
    ∃ ε ∈ Ioc 0 T, ∀ t ∈ Icc 0 ε, IsShort (Λ + 1) (motion.posture start.t t).toState := by
  have each (i : start.alive) :
      (model.strain (start.cell i).mark.strain).isIdle = false →
        ∀ᶠ t in 𝓝[Icc 0 T] 0, (motion.cell t i).pressed.l < Λ + 1 := by
    intro grows
    have varies : ContinuousOn (fun t => (motion.cell t i).pressed.l) (Icc 0 T) := by
      refine (((solves.elongates i).continuousOn T_pos.le).sub
        ((solves.yields i).continuousOn T_pos.le)).congr fun t t_mem => ?_
      exact (solves.isPressed t_mem i).l_eq
    refine (varies 0 ⟨le_rfl, T_pos.le⟩).eventually_lt_const ?_
    change (motion.cell 0 i).pressed.l < Λ + 1
    rw [solves.cell_start]
    exact (short i grows).2.2.trans_lt (lt_add_one Λ)
  have all := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (each i)
  obtain ⟨ε, ε_pos, near⟩ := Metric.mem_nhdsWithin_iff.mp all
  refine ⟨min (ε / 2) T, ⟨lt_min (half_pos ε_pos) T_pos, min_le_right _ _⟩, fun t t_mem => ?_⟩
  have t_mem' : t ∈ Icc 0 T := ⟨t_mem.1, t_mem.2.trans (min_le_right _ _)⟩
  have close : t ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg t_mem.1]
    linarith [t_mem.2.trans (min_le_left _ _)]
  intro i grows
  have mark := solves.mark t t_mem' i
  change (model.strain (motion.cell t i).mark.strain).isIdle = false at grows
  rw [mark] at grows
  obtain ⟨r_le, D_le, _⟩ := short i grows
  have r_eq := solves.radius t t_mem' i
  exact ⟨((congrArg (2 * ·) r_eq).trans_le r_le).trans (lt_add_one Λ).le,
    ((congrArg Mark.divisionLength mark).trans_le D_le).trans (lt_add_one Λ).le,
      (near ⟨close, t_mem'⟩ i grows).le⟩

/-- **The two agree from short cells on**, for a cap with room above the ceiling. -/
theorem agreesFrom_capped (ceiling : model.IsCeiling Λ) (le : Λ + 1 ≤ cap) :
    model.coupled.AgreesFrom (model.capped cap).rules (model.capped cap).events (cappedKind cap)
      draws {state | IsShort Λ state} where
  still now short motion solves := by
    have now_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    have start_eq : motion.cell 0 = now.cell := solves.elim (·.cell_start) (·.cell_start)
    have short' : IsShort Λ (motion.posture now.t 0).toState := by
      intro i
      change (model.strain (motion.cell 0 i).mark.strain).isIdle = false →
        2 * (motion.cell 0 i).rest.r ≤ Λ ∧ (motion.cell 0 i).mark.divisionLength ≤ Λ ∧
          (motion.cell 0 i).pressed.l ≤ Λ
      rw [start_eq]
      exact short i
    exact short'.agrees (by linarith) fun i =>
      solves.elim (·.rod_eq_pressed now_mem i) (·.rod_eq_pressed now_mem i)
  leaves now short motion solves i due := by
    have now_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    have short' : IsShort Λ (motion.posture now.t 0).toState := by
      intro i
      change (model.strain (motion.cell 0 i).mark.strain).isIdle = false →
        2 * (motion.cell 0 i).rest.r ≤ Λ ∧ (motion.cell 0 i).mark.divisionLength ≤ Λ ∧
          (motion.cell 0 i).pressed.l ≤ Λ
      rw [solves.cell_start]
      exact short i
    exact short'.after ceiling (solves.isPressed now_mem i) due
  lasts now short δ δ_pos motion solves := by
    obtain ⟨ε, ε_mem, along⟩ := IsShort.exists_lasts short δ_pos solves
    exact ⟨ε, ε_mem, fun t t_mem => (along t t_mem).agrees le
      (solves.rod_eq_pressed ⟨t_mem.1, t_mem.2.trans ε_mem.2⟩)⟩

/-- **States near one of short cells have short cells**, if the ceiling is raised. -/
theorem IsShort.eventually (short : IsShort Λ start) :
    ∀ᶠ near in 𝓝 start, IsShort (Λ + 1) near := by
  rw [State.nhds_eq, Filter.eventually_map]
  set F := 𝓝 (start.cell, start.t, start.c)
  have cells (i : start.alive) : Filter.Tendsto
      (fun p : (start.alive → model.names.Cell) × ℝ × _ => p.1 i) F (𝓝 (start.cell i)) :=
    ((continuous_apply i).comp continuous_fst).tendsto _
  have strain (i : start.alive) : ∀ᶠ p in F, (p.1 i).mark.strain = (start.cell i).mark.strain :=
    (cells i).cell_mark.mark_strain
  have each (i : start.alive) : (model.strain (start.cell i).mark.strain).isIdle = false →
      ∀ᶠ p in F, 2 * (p.1 i).rest.r < Λ + 1 ∧ (p.1 i).mark.divisionLength < Λ + 1 ∧
        (p.1 i).pressed.l < Λ + 1 := by
    intro grows
    obtain ⟨r_le, D_le, l_le⟩ := short i grows
    have above := lt_add_one Λ
    exact ((tendsto_const_nhds.mul (cells i).cell_r).eventually_lt_const (r_le.trans_lt above)).and
      (((cells i).cell_mark.mark_divisionLength.eventually_lt_const (D_le.trans_lt above)).and
        ((cells i).cell_pressed_l.eventually_lt_const (l_le.trans_lt above)))
  filter_upwards [Filter.eventually_all.mpr strain,
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (each i)] with p strain all i grows
  change (model.strain (p.1 i).mark.strain).isIdle = false at grows
  rw [strain i] at grows
  obtain ⟨r_lt, D_lt, l_lt⟩ := all i grows
  exact ⟨r_lt.le, D_lt.le, l_lt.le⟩

/-- **Every start has numbers for its ceiling and its cap**, and any greater ones serve. -/
theorem exists_isShort {Λ₀ : ℝ} (ceilings : ∀ Λ ≥ Λ₀, model.IsCeiling Λ) (start : model.State) :
    ∃ Λ, IsShort Λ start ∧ model.IsCeiling Λ ∧ model.IsCeiling (Λ + 1) ∧
      ∃ cap : ℚ≥0, Λ + 1 ≤ cap := by
  let sizes : ℝ := ∑ i, (2 * (start.cell i).rest.r + |(start.cell i).mark.divisionLength| +
    (start.cell i).pressed.l)
  have part_nonneg (i : start.alive) : 0 ≤ 2 * (start.cell i).rest.r +
      |(start.cell i).mark.divisionLength| + (start.cell i).pressed.l :=
    add_nonneg (add_nonneg (mul_nonneg zero_le_two (start.cell i).rest.r_pos.le) (abs_nonneg _))
      (start.cell i).pressed.l_nonneg
  have within (i : start.alive) := Finset.single_le_sum (fun i _ => part_nonneg i)
    (Finset.mem_univ i)
  obtain ⟨n, n_ge⟩ := exists_nat_ge (max Λ₀ sizes + 1)
  refine ⟨max Λ₀ sizes, fun i _ => ?_, ceilings _ (le_max_left _ _),
    ceilings _ ((le_max_left _ _).trans (lt_add_one _).le), n, by simpa using n_ge⟩
  have r_pos := (start.cell i).rest.r_pos
  have l_nonneg := (start.cell i).pressed.l_nonneg
  have D_le := le_abs_self (start.cell i).mark.divisionLength
  have D_nonneg := abs_nonneg (start.cell i).mark.divisionLength
  have le := (within i).trans (le_max_right Λ₀ sizes)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **A history that crosses cleanly does so with a cap** that has room above the ceiling. -/
theorem crossesCleanly_capped (divides : model.dividesInTime) (ceiling : model.IsCeiling Λ)
    (le : Λ + 1 ≤ cap) (short : IsShort Λ start) {N : ℕ} {stretch : ℕ → model.Stretch}
    (history : model.coupled.IsHistory draws start T N stretch)
    (clean : model.coupled.CrossesCleanly draws N stretch) :
    (model.capped cap).coupled.CrossesCleanly draws N stretch := by
  have along := IsShort.run divides ceiling short history.toIsRun
  rw [coupled_capped]
  exact (agreesFrom_capped ceiling le).crossesCleanly
    (fun j j_lt => along j j_lt.le _ ⟨history.length_nonneg j j_lt.le, le_rfl⟩) clean

/-- **A document whose cells all divide in time is well-posed if those with a cap are.** -/
theorem isWellPosed_of_capped (divides : model.dividesInTime)
    (shares : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ s u,
      (model.strain s).share u ≤ ρ ∧ 1 - (model.strain s).share u ≤ ρ)
    (wellPosed : ∀ cap, (model.capped cap).coupled.IsWellPosed (model.capped cap).starts) :
    model.coupled.IsWellPosed model.starts := by
  obtain ⟨Λ₀, ceilings⟩ := exists_isCeiling divides shares
  have chosen (start : model.State) := exists_isShort ceilings start
  have starts_eq (cap : ℚ≥0) : (model.capped cap).starts = model.starts :=
    starts_capped cap
  constructor
  · intro start allowed
    obtain ⟨Λ, short, ceiling, _, cap, le⟩ := chosen start
    filter_upwards [(wellPosed cap).existsUnique start ((starts_eq cap).symm ▸ allowed)]
      with draws one T later
    exact (existsUnique_congr fun stop =>
      reaches_capped divides ceiling (by linarith) short).mp (one T later)
  · intro start allowed T later
    obtain ⟨Λ, short, ceiling, _, cap, le⟩ := chosen start
    obtain ⟨outcome, measurable, reaches⟩ :=
      (wellPosed cap).measurable start ((starts_eq cap).symm ▸ allowed) T later
    refine ⟨outcome, measurable, ?_⟩
    filter_upwards [reaches] with draws reaches
    exact (reaches_capped divides ceiling (by linarith) short).mp reaches
  · intro start allowed
    obtain ⟨Λ, short, ceiling, ceiling', cap, le⟩ := chosen start
    filter_upwards [(wellPosed cap).continuous start ((starts_eq cap).symm ▸ allowed)]
      with draws depends T later N stretch history clean U U_mem
    have history' := (isHistory_capped divides ceiling (by linarith) short).mpr history
    have clean' := crossesCleanly_capped divides ceiling le short history clean
    have nearby := depends T later N stretch history' clean' U U_mem
    rw [starts_eq] at nearby
    filter_upwards [nearby, nhdsWithin_le_nhds short.eventually] with near ⟨reached, all⟩ short'
    exact ⟨reached.imp fun stop => (reaches_capped divides ceiling' le short').mp,
      fun stop reaches => all stop ((reaches_capped divides ceiling' le short').mpr reaches)⟩

end MicroSimulator.Model
