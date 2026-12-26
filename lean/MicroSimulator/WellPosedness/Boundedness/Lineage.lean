module

public import MicroSimulator.WellPosedness.Boundedness.Divisions /- IsCounted, descendants -/

/-!
# A line of descent

Some of what a cell has, it has from its parent: the levels of its species, and its counts of
molecules. A strain may give each daughter twice the level of a species that the parent had, and
then the level of a cell grows by a factor with each division behind it. So the divisions behind a
cell are counted, along its line of descent alone. `Divisions` finds that there are at most `M`, up
to a given time. The cells that descend from the start by at most so many divisions have finitely
many names, `descendants`, and since the draws of a division belong to the name of the cell,
whatever is drawn at these divisions has a bound as well.

`Model.Carries` says what the lines of cells have to do with a level for this to bound it. At a
division a daughter has at most `F` times what her parent had, and `D` more, and at no other event
does the level rise. What a cell sheds is of a strain that `grows` does not hold of, and starts
with a level of at most `A`. `Model.exists_level_le` concludes that the level of every cell is at
most

  `F^M (A + C ∫ made + M D)`

for the greatest level `A` at the start. The strains in which divisions may raise the level are
those that `grows` holds of. The others need no count, and nothing has to bound their growth.

That `M` exists is what the check asks of the strains in which `grows` holds, `Model.Feeds`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits}

/-! ### What is carried along a line -/

variable {draws : Draws model.names.Chance} {start : model.State} {N : ℕ}
  {stretch : ℕ → model.Stretch} {reach : ℝ}

/-- **A level that cells carry along their lines**: what the events of a colony in range do to it,
for cells with at most `M` divisions behind them. Divisions may raise it in the strains that `grows`
holds of. -/
structure Carries (limits : model.Limits) (draws : Draws model.names.Chance)
    (cells : Set Name) (M : ℕ) (grows : Fin model.names.strains → Prop)
    (level : Name → model.names.Cell → ℝ) (F D : ℝ) : Prop where
  /-- the factor takes nothing away -/
  one_le : 1 ≤ F
  /-- the rest takes nothing away -/
  nonneg : 0 ≤ D
  /-- a change of strain does not raise it -/
  change : ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
    (i : now.alive), level i { now.cell i with mark := (model.changed now i).mark } ≤
      level i (now.cell i)
  /-- a daughter has a multiple of it, and a little more -/
  divide : ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
    (i : now.alive) (daughter : model.names.Cell) (second : Bool) (name : Name),
    IsDaughter (now.cell i) (model.changed now i).mark.strain i
      (draws.ofDivision i) daughter second name →
    (∃ m ≤ M, (i : Name) ∈ descendants cells m) →
      level name daughter ≤ F * level i (now.cell i) + D
  /-- in the other strains a daughter has no more than her parent -/
  keep : ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
    (i : now.alive) (daughter : model.names.Cell) (second : Bool) (name : Name),
    IsDaughter (now.cell i) (model.changed now i).mark.strain i
      (draws.ofDivision i) daughter second name →
    ¬ grows (now.cell i).mark.strain → level name daughter ≤ level i (now.cell i)
  /-- a random event does not raise it, once the wait for it is over -/
  strike : ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
    (i : now.alive) (sort : model.names.Chance) (u : ℕ → unitInterval),
    draws.waitsBefore i sort ((now.cell i).chances sort + 1) ≤
      draws.waitsBefore i sort ((now.cell i).chances sort) + (now.cell i).waited sort →
    level i (model.struck (now.cell i) sort u) ≤ level i (now.cell i)

/-- **What is shed begins with a level of at most `A`**, in a strain that `grows` does not hold
of. -/
def BeginsBelow (grows : Fin model.names.strains → Prop)
    (level : Name → model.names.Cell → ℝ) (A : ℝ) : Prop :=
  ∀ s m, ((model.strain s).shedding m).isSome → ¬ grows m ∧
    ∀ name x u, level name (model.particle m x u) ≤ A

/-- **What is known of a level along the lines of descent** from the cells of `origin` at the time
`τ`, where `a` is what a cell would have at most if no division had raised it. -/
structure IsKept (draws : Draws model.names.Chance) (origin : model.State)
    (v : model.names.Quantity) (pace : Pace) (grows : Fin model.names.strains → Prop)
    (level : Name → model.names.Cell → ℝ) (F D τ a : ℝ) (state : model.State) : Prop where
  /-- in a strain whose divisions may raise it, the divisions behind a cell are counted -/
  raised : ∀ i, grows (state.cell i).mark.strain →
    ∃ m : ℕ, IsCounted draws origin v pace τ i (state.cell i) m ∧
      level i (state.cell i) ≤ F ^ m * (a + m * D)
  /-- in any other strain no division raises it -/
  other : ∀ i, ¬ grows (state.cell i).mark.strain → level i (state.cell i) ≤ a

variable {origin : model.State} {v : model.names.Quantity} {pace : Pace}
  {grows : Fin model.names.strains → Prop} {level : Name → model.names.Cell → ℝ}
  {T F D τ a : ℝ} {M : ℕ}

/-- **Between events** a cell is stretched as fast as its molecules allow. -/
theorem IsKept.evolve {length δ : ℝ} {motion : MotionFrom start}
    (kept : IsKept draws origin v pace grows level F D τ a start)
    (solves : model.coupled.IsSolution length start motion) (one_le : 1 ≤ F)
    (δ_nonneg : 0 ≤ δ) {t : ℝ} (t_mem : t ∈ Icc 0 length)
    (growth : ∀ i, grows (start.cell i).mark.strain → ∀ u ∈ Icc 0 length,
      rateAt motion i u ≤ pace.G * (1 + stock v model.depth (start.cell i)))
    (waits : ∀ i, ∀ sort ∈ adding v, (motion.cell t i).waited sort ≤
      (start.cell i).waited sort + pace.Λ * (1 + stock v (rank v sort) (start.cell i)) * t)
    (rises : ∀ i : start.alive, level i (motion.cell t i) ≤ level i (start.cell i) + δ) :
    IsKept draws origin v pace grows level F D (τ + t) (a + δ) (postureAt motion t).toState := by
  have mark := solves.mark t t_mem
  refine ⟨fun (i : start.alive) raised => ?_, fun (i : start.alive) never => ?_⟩
  · change grows (motion.cell t i).mark.strain at raised
    rw [mark i] at raised
    obtain ⟨m, counted, le⟩ := kept.raised i raised
    refine ⟨m, counted.evolve t_mem.1 (mark i) (solves.chances t t_mem i) (waits i) ?_, ?_⟩
    · have law := lengthens solves i
      have length_nonneg := t_mem.1.trans t_mem.2
      have rate_nonneg : 0 ≤ pace.G * (1 + stock v model.depth (start.cell i)) :=
        mul_nonneg pace.G_nonneg (by linarith [stock_nonneg v model.depth (start.cell i)])
      have continuous : ContinuousOn (fun u => (motion.cell u i).rest.L) (Icc 0 length) := by
        refine ((law.continuousOn length_nonneg).add
          (continuousOn_const (c := 2 * (start.cell i).rest.r))).congr fun t t_mem => ?_
        change (motion.cell t i).rest.l + 2 * (motion.cell t i).rest.r = _
        rw [solves.radius t t_mem i]
        rfl
      have integrable := continuous.intervalIntegrable_of_Icc (μ := volume) length_nonneg
      exact le_mul_exp_of_le_integral (a := (start.cell i).rest.L) rate_nonneg integrable
        (fun u u_mem => by
          have := law.le (integrable.const_mul _) (fun v v_mem => mul_le_mul_of_nonneg_right
            (growth i raised v v_mem) (motion.cell v i).rest.L_pos.le) u_mem
          rw [intervalIntegral.integral_const_mul, solves.cell_start] at this
          change (motion.cell u i).rest.l + 2 * (motion.cell u i).rest.r ≤
            (start.cell i).rest.l + 2 * (start.cell i).rest.r + _
          rw [solves.radius u u_mem i]
          linarith) t t_mem
    · refine (rises i).trans ?_
      have more := le_mul_of_one_le_left δ_nonneg (one_le_pow₀ one_le (n := m))
      change _ ≤ F ^ m * (a + δ + m * D)
      linarith
  · change ¬ grows (motion.cell t i).mark.strain at never
    rw [mark i] at never
    exact (rises i).trans (add_le_add (kept.other i never) le_rfl)

/-- **At an event** a daughter has one division more behind it, and is shorter. -/
theorem IsKept.jump {now : model.Posture} (within : InRange limits reach now.toState)
    (kept : IsKept draws origin v pace grows level F D τ a now.toState)
    (shorter : ∀ (parent daughter : model.names.Cell) next name u second name',
      IsDaughter parent next name u daughter second name' →
        pace.σ * daughter.rest.L ≤ parent.rest.L)
    (few : ∀ (i : now.alive) m, IsCounted draws origin v pace τ i (now.cell i) m → m ≤ M)
    (carries : Carries limits draws (range fun i : origin.alive => (i : Name)) M grows level F D)
    (alike : ∀ s other, model.becomes s other → (grows s ↔ grows other))
    (i : now.alive) :
    IsKept draws origin v pace grows level F D τ a (model.jump now i (draws.ofDivision i)) := by
  have cases := jump_cases (within.orderly.pressed i) (draws.ofDivision i)
  have F_nonneg : 0 ≤ F := zero_le_one.trans carries.one_le
  -- divisions may raise the level in all strains of a line or in none
  have alike : grows (model.changed now i).mark.strain ↔ grows (now.cell i).mark.strain := by
    rcases changed_cases now i with same | becomes
    · rw [same]
    · exact (alike _ _ becomes).symm
  refine ⟨fun j raised => ?_, fun j never => ?_⟩
  · rcases cases j with ⟨alive, same⟩ | ⟨own, same⟩ | ⟨second, daughter⟩
    · rw [same] at raised ⊢
      exact kept.raised ⟨j, alive⟩ raised
    · rw [same] at raised ⊢
      obtain ⟨m, counted, le⟩ := kept.raised i (alike.mp raised)
      rw [own]
      exact ⟨m, counted.keep rfl rfl rfl rfl, (carries.change _ now within i).trans le⟩
    rw [daughter.strain_eq, alike] at raised
    obtain ⟨m, counted, le⟩ := kept.raised i raised
    refine ⟨m + 1, counted.divide limits (within.orderly.waited_nonneg i) daughter
      (shorter _ _ _ _ _ _ _ daughter), ?_⟩
    have one := carries.divide _ now within i _ _ _ daughter
      ⟨m, few i m counted, counted.mem_descendants⟩
    have more := le_mul_of_one_le_left carries.nonneg
      (one_le_pow₀ carries.one_le (n := m + 1))
    refine one.trans ((add_le_add (mul_le_mul_of_nonneg_left le F_nonneg) more).trans_eq ?_)
    push_cast
    ring
  · rcases cases j with ⟨alive, same⟩ | ⟨own, same⟩ | ⟨second, daughter⟩
    · rw [same] at never ⊢
      exact kept.other ⟨j, alive⟩ never
    · rw [same] at never ⊢
      rw [own]
      exact (carries.change _ now within i).trans (kept.other i (mt alike.mpr never))
    rw [daughter.strain_eq] at never
    exact (carries.keep _ now within i _ _ _ daughter (mt alike.mpr never)).trans
      (kept.other i (mt alike.mpr never))

/-- **An event that is due** keeps what is known. -/
theorem IsKept.after {now : model.Posture} (within : InRange limits reach now.toState)
    (kept : IsKept draws origin v pace grows level F D τ a now.toState) (τ_nonneg : 0 ≤ τ)
    (shorter : ∀ (parent daughter : model.names.Cell) next name u second name',
      IsDaughter parent next name u daughter second name' →
        pace.σ * daughter.rest.L ≤ parent.rest.L)
    (gains : ∀ sort, ∑ p, (model.gainOf p sort : ℝ) ≤ pace.ν)
    (few : ∀ (i : now.alive) m, IsCounted draws origin v pace τ i (now.cell i) m → m ≤ M)
    (carries : Carries limits draws (range fun i : origin.alive => (i : Name)) M grows level F D)
    (alike : ∀ s other, model.becomes s other → (grows s ↔ grows other))
    (begins : BeginsBelow grows level a)
    {i : now.alive} (due : model.events.IsDue draws now i) :
    IsKept draws origin v pace grows level F D τ a (model.events.after draws now i) := by
  rcases after_cases due with ⟨some, after_eq⟩ | ⟨_, sort, long, after_eq⟩ <;> rw [after_eq]
  · exact kept.jump within shorter few carries alike i
  · have strain : grows (model.struck (now.cell i) sort
        (draws.ofChance i (now.cell i) sort)).mark.strain ↔ grows (now.cell i).mark.strain := by
      rw [model.mark_struck]
      rcases strainAfter_cases (now.cell i).mark.strain sort with same | becomes
      · exact iff_of_eq (congrArg grows same)
      · exact (alike _ _ becomes).symm
    have falls := carries.strike _ now within i sort (draws.ofChance i (now.cell i) sort)
      (Draws.waitsBefore_succ_le long)
    have cases := State.cell_strike (state := now.toState) i
      (model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort))
    have strikes : IsKept draws origin v pace grows level F D τ a
        (now.toState.strike i
          (model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort))) := by
      refine ⟨fun (j : now.alive) => ?_, fun (j : now.alive) => ?_⟩ <;>
      rcases cases j with ⟨eq, rfl⟩ | eq <;> rw [eq]
      · rw [strain]
        intro raised
        obtain ⟨m, counted, le⟩ := kept.raised j raised
        exact ⟨m, counted.strike τ_nonneg gains _ long, falls.trans le⟩
      · exact kept.raised j
      · rw [strain]
        exact fun never => falls.trans (kept.other j never)
      · exact kept.other j
    rcases model.chance_cases now i sort (draws.ofChance i (now.cell i) sort) with
      eq | ⟨m, x, sheds, _, eq⟩ <;> rw [eq]
    · exact strikes
    · obtain ⟨never, low⟩ := begins _ m sheds
      refine ⟨fun j => ?_, fun j => ?_⟩ <;>
      by_cases before : ↑j ∈ now.alive
      · rw [now.toState.cell_shed_of_mem i _ j before]
        exact strikes.raised ⟨j, before⟩
      · rw [(now.toState.cell_shed_of_notMem i _ j before).1]
        exact fun grows => absurd grows never
      · rw [now.toState.cell_shed_of_mem i _ j before]
        exact strikes.other ⟨j, before⟩
      · rw [(now.toState.cell_shed_of_notMem i _ j before).1]
        exact fun _ => low _ _ _

/-- **How fast the lines of a colony may go**, where what feeds a quantity from outside is at most
`K`: its cells grow, wait, and gain molecules no faster than the pace says, and those at the start
are not above it. -/
private theorem exists_pace (limits : model.Limits) (sound : model.isSound)
    (origin : model.State) (v : model.names.Quantity) (K : ℝ) : ∃ pace : Pace,
      (∀ (parent daughter : model.names.Cell) next name u second name',
        IsDaughter parent next name u daughter second name' →
          pace.σ * daughter.rest.L ≤ parent.rest.L) ∧
      (∀ sort, ∑ p, (model.gainOf p sort : ℝ) ≤ pace.ν) ∧
      (∀ i : origin.alive, IsCounted draws origin v pace 0 i (origin.cell i) 0) ∧
      ∀ (reach : ℝ) (now : model.Posture), InRange limits reach now.toState → model.Bears now →
        (∀ w ∈ model.feeders v, w ∉ model.loop v → quantities now.toState reach w ≤ K) →
        ∀ i : now.alive, (Feeds v (now.cell i).mark.strain →
          model.growing now i ≤ pace.G * (1 + stock v model.depth (now.cell i))) ∧
          ∀ sort ∈ adding v,
            model.hazard now i sort ≤ pace.Λ * (1 + stock v (rank v sort) (now.cell i)) := by
  obtain ⟨σ, one_lt, shorter⟩ := exists_shorter sound
  obtain ⟨G, G_nonneg, growth⟩ := exists_growing_le limits sound v K
  obtain ⟨Λ, Λ_nonneg, adds⟩ := exists_adding_le limits sound v K
  have gain_nonneg sort : 0 ≤ ∑ p, (model.gainOf p sort : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let pace : Pace :=
    { σ, G, Λ, one_lt, G_nonneg, Λ_nonneg
      ν := ∑ sort, ∑ p, (model.gainOf p sort : ℝ)
      L₀ := ∑ i, (origin.cell i).rest.L
      U := ∑ i, ∑ sort, |(origin.cell i).waited sort|
      P := ∑ i, ∑ p, (model.poolOf p (origin.cell i).mark.property : ℝ)
      ν_nonneg := Finset.sum_nonneg fun sort _ => gain_nonneg sort
      L₀_nonneg := Finset.sum_nonneg fun i _ => (origin.cell i).rest.L_pos.le
      P_nonneg := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => Nat.cast_nonneg _ }
  refine ⟨pace, shorter,
    fun sort => Finset.single_le_sum (fun sort _ => gain_nonneg sort) (Finset.mem_univ sort),
    fun i => .first i (fun sort => ?_) (fun k => ?_) ?_, fun reach now range bears outside i =>
      ⟨growth reach now range bears outside i, adds reach now range bears outside i⟩⟩
  · exact (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun sort => |(origin.cell i).waited sort|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ sort)).trans (Finset.single_le_sum
          (f := fun i => ∑ sort, |(origin.cell i).waited sort|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => Nat.cast_nonneg _).trans (Finset.single_le_sum
        (f := fun i => ∑ p, (model.poolOf p (origin.cell i).mark.property : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
  · exact Finset.single_le_sum (f := fun i => (origin.cell i).rest.L)
      (fun i _ => (origin.cell i).rest.L_pos.le) (Finset.mem_univ i)

/-- **The level of every cell in a run** of at most the time `T` is at most a multiple of what it is
at the start and of what the run has made of it, and in the strains where divisions may raise it no
cell has more than `M` divisions behind it. -/
theorem exists_level_le (sound : model.isSound) (endless : draws.IsEndless)
    (inRange : InRange limits reach start) (T : ℝ) (v : model.names.Quantity) (K : ℝ)
    (grows : Fin model.names.strains → Prop) (feeds : ∀ n, grows n → Feeds v n)
    (alike : ∀ s other, model.becomes s other → (grows s ↔ grows other)) :
    ∃ M : ℕ, ∀ (level : Name → model.names.Cell → ℝ) (A C F D : ℝ), 0 ≤ A → 0 ≤ C →
      (∀ i : start.alive, level i (start.cell i) ≤ A) → BeginsBelow grows level A →
      (∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
        model.coupled.IsSolution T start motion → InRange limits reach start →
        (∀ t ∈ Icc 0 T, Within (model.production v) (quantitiesAt limits reach motion t) K) →
        ∀ t ∈ Icc 0 T, ∀ i : start.alive, level i (motion.cell t i) ≤ level i (start.cell i) +
          C * ∫ u in 0..t, total (model.production v) (quantitiesAt limits reach motion u)) →
      Carries limits draws (range fun i : start.alive => (i : Name)) M
        grows level F D →
      ∀ (N : ℕ) (stretch : ℕ → model.Stretch), model.coupled.IsJoined draws start N stretch →
        beginning (fun j => (stretch j).length) (N + 1) ≤ T →
        (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ w ∈ model.feeders v, w ∉ model.loop v →
          piece limits reach stretch j t w ≤ K) →
        ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ i : (stretch j).start.alive,
          (grows ((stretch j).motion.cell t i).mark.strain → ∃ m ≤ M,
            (i : Name) ∈ descendants (range fun i : start.alive => (i : Name)) m) ∧
          level i ((stretch j).motion.cell t i) ≤
            F ^ M * (A + C * madeOf limits reach stretch v j t + M * D) := by
  have tame : model.isTame := isTame_of_isSound sound
  obtain ⟨pace, shorter, gains, counted, paced⟩ :=
    exists_pace (draws := draws) limits sound start v K
  obtain ⟨M, few⟩ := IsCounted.exists_le draws endless start v pace limits.thinnest_pos T
  refine ⟨M, fun level A C F D A_nonneg C_nonneg first begins rises carries N stretch run short
      outside => ?_⟩
  have one_le := carries.one_le
  have F_nonneg : 0 ≤ F := zero_le_one.trans one_le
  set length := fun j => (stretch j).length
  have time_nonneg {j} (j_le : j ≤ N + 1) : 0 ≤ beginning length j :=
    (by simp [beginning] : (0 : ℝ) = beginning length 0).trans_le
      (beginning_le (N := N) run.length_nonneg (Nat.zero_le _) j_le)
  have few_at {j} (j_le : j ≤ N) {t} (t_mem : t ∈ Icc 0 (stretch j).length)
      (i : ((stretch j).posture t).alive) m (own : IsCounted draws start v pace
        (beginning length j + t) i (((stretch j).posture t).cell i) m) : m ≤ M := by
    have range := inRange_run_at sound run inRange j_le t_mem
    have late :=
      (beginning_le (N := N) run.length_nonneg (Nat.succ_le_succ j_le) le_rfl).trans short
    rw [Nat.succ_eq_add_one, beginning_succ] at late
    have longer (rod : Rod) (thick : limits.thinnest ≤ rod.r) : limits.thinnest ≤ rod.L := by
      change _ ≤ rod.l + 2 * rod.r
      linarith [rod.l_nonneg, rod.r_pos]
    exact few own (add_nonneg (time_nonneg (Nat.le_succ_of_le j_le)) t_mem.1)
      ((add_le_add le_rfl t_mem.2).trans late) (longer _ (range.orderly.thick i))
      (range.orderly.waited_nonneg i)
  -- in one stretch
  have evolve : ∀ j ≤ N, IsKept draws start v pace grows level F D (beginning length j)
      (A + C * madeOf limits reach stretch v j 0) (stretch j).start →
      ∀ t ∈ Icc 0 (stretch j).length,
        IsKept draws start v pace grows level F D (beginning length j + t)
          (A + C * madeOf limits reach stretch v j t)
            (postureAt (stretch j).motion t).toState := by
    intro j j_le kept t t_mem
    have solves := run.solves j j_le
    have within := inRange_run sound run inRange j j_le
    have rises := rises _ _ _ _ solves within
      (fun u u_mem => within_of_outside tame (outside j j_le u u_mem)) t t_mem
    have pace_at u (u_mem : u ∈ Icc 0 (stretch j).length) (i : (stretch j).start.alive) :=
      paced _ (postureAt (stretch j).motion u) (inRange_run_at sound run inRange j_le u_mem)
        (bears solves u_mem) (outside j j_le u u_mem) i
    rw [madeOf_eq, mul_add, ← add_assoc]
    refine kept.evolve solves one_le (mul_nonneg C_nonneg ?_) t_mem ?_ ?_ rises
    · exact intervalIntegral.integral_nonneg t_mem.1 fun u u_mem => total_nonneg
        (inRange_run_at sound run inRange j_le
          ⟨u_mem.1, u_mem.2.trans t_mem.2⟩).quantities_nonneg
    · intro i raised u u_mem
      have mark : ((postureAt (stretch j).motion u).cell i).mark =
          ((stretch j).start.cell i).mark := solves.mark u u_mem i
      have rate := (pace_at u u_mem i).1 (by rw [mark]; exact feeds _ raised)
      unfold stock at rate ⊢
      rwa [mark] at rate
    · intro i sort adds
      have waited := (solves.waits i sort).eq t t_mem
      rw [solves.cell_start] at waited
      change ((stretch j).motion.cell t i).waited sort = _ at waited
      rw [waited]
      refine add_le_add le_rfl ((intervalIntegral.integral_mono_on t_mem.1
        ((solves.waits i sort).integrable_of_mem t_mem) intervalIntegrable_const
          fun u u_mem => ?_).trans_eq
            (b := ∫ _ in 0..t, pace.Λ * (1 + stock v (rank v sort) ((stretch j).start.cell i))) ?_)
      · have u_mem : u ∈ Icc 0 (stretch j).length := ⟨u_mem.1, u_mem.2.trans t_mem.2⟩
        have mark : ((postureAt (stretch j).motion u).cell i).mark =
            ((stretch j).start.cell i).mark := solves.mark u u_mem i
        have rate := (pace_at u u_mem i).2 sort adds
        unfold stock at rate ⊢
        rwa [mark] at rate
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have starts : ∀ j ≤ N, IsKept draws start v pace grows level F D (beginning length j)
      (A + C * madeOf limits reach stretch v j 0) (stretch j).start := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [run.starts]
      have none : madeOf limits reach stretch v 0 0 = 0 := by simp [madeOf, made]
      have zero : beginning length 0 = 0 := by simp [beginning]
      rw [none, mul_zero, add_zero, zero]
      exact ⟨fun i _ => ⟨0, counted i, by simpa using first i⟩, fun i _ => first i⟩
    | succ j ih =>
      intro j_lt
      have j_le := (Nat.lt_of_succ_le j_lt).le
      have last : (stretch j).length ∈ Icc 0 (stretch j).length :=
        ⟨run.length_nonneg j j_le, le_rfl⟩
      obtain ⟨i, next, start_eq⟩ := run.jumps j (Nat.lt_of_succ_le j_lt)
      have range := inRange_run_at sound run inRange j_le last
      have kept := evolve j j_le (ih j_le) _ last
      have made_eq : madeOf limits reach stretch v j (stretch j).length =
        madeOf limits reach stretch v (j + 1) 0 := made_length _ j
      have few := few_at j_le last
      have τ_eq : beginning length j + (stretch j).length = beginning length (j + 1) :=
        (beginning_succ j).symm
      rw [made_eq, τ_eq] at kept
      rw [τ_eq] at few
      rw [start_eq]
      exact kept.after range (time_nonneg (Nat.le_succ_of_le j_lt)) shorter gains few carries alike
        (fun s m sheds => (begins s m sheds).imp_right fun low name x u =>
          (low name x u).trans (le_add_of_nonneg_right (mul_nonneg C_nonneg
            (madeOf_nonneg sound run inRange v j_lt
              ⟨le_rfl, run.length_nonneg _ j_lt⟩)))) next.1
  intro j j_le t t_mem i
  have kept := evolve j j_le (starts j j_le) t t_mem
  have made_nonneg := madeOf_nonneg sound run inRange v j_le t_mem
  set a := A + C * madeOf limits reach stretch v j t with a_eq
  have a_nonneg : 0 ≤ a := by positivity
  have D_nonneg := carries.nonneg
  by_cases raised : grows ((stretch j).motion.cell t i).mark.strain
  · obtain ⟨m, counted, le⟩ := kept.raised i raised
    have m_le : m ≤ M := few_at j_le t_mem i m counted
    refine ⟨fun _ => ⟨m, m_le, counted.mem_descendants⟩, le.trans ?_⟩
    have m_le' : (m : ℝ) ≤ M := Nat.cast_le.mpr m_le
    exact mul_le_mul (pow_le_pow_right₀ one_le m_le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right m_le' D_nonneg)) (by positivity)
      (by positivity)
  · refine ⟨fun own => absurd own raised, (kept.other i raised).trans ?_⟩
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le))

end Model

end MicroSimulator
