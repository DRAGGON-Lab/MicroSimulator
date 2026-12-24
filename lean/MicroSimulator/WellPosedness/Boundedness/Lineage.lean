module

public import MicroSimulator.WellPosedness.Boundedness.Run /- madeOf, inRange_run -/

/-!
# A line of descent

Some of what a cell has, it has from its parent: the levels of its species, and its counts of
molecules. A strain may give each daughter twice the level of a species that the parent had, and
then the level of a cell grows by a factor with each division behind it. So the divisions behind a
cell are counted, along its line of descent alone. Suppose its strain grows at a rate of at most
`G`. A division leaves a daughter shorter than its parent by at least `2r₀`, and between divisions a
cell is stretched by at most `exp(G t)`. After `m` divisions a cell of length `L` therefore has

  `2r₀ m exp(-G T) + L exp(-G t) ≤ L₀`

for the greatest length `L₀` at the start, and `m` has a bound. The cells that descend from the
start by at most so many divisions have finitely many names, `descendants`, and since the draws of
a division belong to the name of the cell, whatever is drawn at these divisions has a
bound as well.

`Model.Carries` says what the lines of cells have to do with a level for this to bound it. At a
division a daughter has at most `F` times what her parent had, and `D` more, and at no other event
does the level rise. What a cell sheds is of a strain that `grows` does not hold of, and starts
with a level of at most `A`. `Model.exists_level_le` concludes that the level of every cell is at
most

  `F^M (A + C ∫ made + M D)`

for the greatest level `A` at the start. The strains in which divisions may raise the level are
those that `grows` holds of. The others need no count, and nothing has to bound their growth.

That `G` exists is what the check asks of the strains in which `grows` holds. `Model.production`
counts growth in what such a level is made of, and in a tame model whatever growth reads is then
bounded before the level is, `Model.feeds_of_mem`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits}

/-! ### The cells of a line -/

/-- **The names of the cells that descend** from some cells by `m` divisions. -/
def descendants (cells : Set Name) : ℕ → Set Name
  | 0 => cells
  | m + 1 => (fun p : Name × Bool => p.1.daughter p.2) '' descendants cells m ×ˢ univ

/-- Finitely many cells have finitely many descendants after `m` divisions. -/
theorem finite_descendants {cells : Set Name} (finite : cells.Finite) (m : ℕ) :
    (descendants cells m).Finite := by
  induction m with
  | zero => exact finite
  | succ m ih => exact (ih.prod finite_univ).image _

/-- In a tame model, whatever growth reads in a strain where it feeds a level feeds the level from
outside of its loop. -/
theorem feeds_of_mem (tame : model.isTame) {v : model.names.Quantity}
    {t : model.names.Monomial}
    (made : t + of v ∈ model.production v) {w : model.names.Quantity} (reads : t w ≠ 0) :
    w ∈ model.feeders v ∧ w ∉ model.loop v := by
  refine ⟨by simpa [feeders] using ⟨_, made, by simp [reads]⟩, fun inside => reads ?_⟩
  have total_le : ∑ w ∈ model.loop v, (t w + (of v : model.names.Monomial) w) ≤ 1 :=
    of_decide_eq_true tame _ _ made
  have self : v ∈ model.loop v := (model.mem_loop).mpr (.inl rfl)
  have one : (1 : WithTop ℚ≥0) ≤ ∑ w ∈ model.loop v, (of v : Monomial _ _ _) w :=
    (show (1 : WithTop ℚ≥0) ≤ of v v by simp [of]).trans
      (Finset.single_le_sum (f := (of v : model.names.Monomial)) (fun _ _ => zero_le) self)
  have both : t w + 1 ≤ 0 + 1 := by
    rw [zero_add]
    refine le_trans (add_le_add
      (Finset.single_le_sum (f := t) (fun _ _ => zero_le) inside) one) ?_
    rw [← Finset.sum_add_distrib]
    exact total_le
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_right WithTop.one_ne_top).mp both)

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

/-- **What is known of a level along the lines of descent** at the time `τ`, where `a` is what a
cell would have at most if no division had raised it. -/
structure IsKept (grows : Fin model.names.strains → Prop)
    (level : Name → model.names.Cell → ℝ) (cells : Set Name) (r₀ G T L₀ F D τ a : ℝ)
    (state : model.State) : Prop where
  /-- in a strain whose divisions may raise it, the divisions behind a cell are counted -/
  raised : ∀ i, grows (state.cell i).mark.strain →
    ∃ m : ℕ, (i : Name) ∈ descendants cells m ∧
      2 * r₀ * m * Real.exp (-(G * T)) + (state.cell i).rest.L * Real.exp (-(G * τ)) ≤ L₀ ∧
      level i (state.cell i) ≤ F ^ m * (a + m * D)
  /-- in any other strain no division raises it -/
  other : ∀ i, ¬ grows (state.cell i).mark.strain → level i (state.cell i) ≤ a

variable {grows : Fin model.names.strains → Prop} {level : Name → model.names.Cell → ℝ}
  {cells : Set Name} {G T L₀ F D τ a : ℝ}

/-- A cell that is kept has at most `M` divisions behind it. -/
private theorem le_ceil (thin : 0 < limits.thinnest) {m : ℕ} {L : ℝ} (L_nonneg : 0 ≤ L)
    (count : 2 * limits.thinnest * m * Real.exp (-(G * T)) + L * Real.exp (-(G * τ)) ≤ L₀) :
    m ≤ ⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊ := by
  refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
  rw [le_div_iff₀ (by positivity)]
  have rest : 0 ≤ L * Real.exp (-(G * τ)) := by positivity
  have := mul_le_mul_of_nonneg_right (show 2 * limits.thinnest * m * Real.exp (-(G * T)) ≤ L₀ by
    linarith) (Real.exp_pos (G * T)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  linarith

/-- **Between events** a cell is stretched by at most `exp(G t)`. -/
theorem IsKept.evolve {length δ : ℝ} {motion : MotionFrom start}
    (kept : IsKept grows level cells limits.thinnest G T L₀ F D τ a start)
    (solves : model.coupled.IsSolution length start motion) (one_le : 1 ≤ F) (G_nonneg : 0 ≤ G)
    (δ_nonneg : 0 ≤ δ) {t : ℝ} (t_mem : t ∈ Icc 0 length)
    (growth : ∀ i, grows (start.cell i).mark.strain → ∀ u ∈ Icc 0 length, rateAt motion i u ≤ G)
    (rises : ∀ i : start.alive, level i (motion.cell t i) ≤ level i (start.cell i) + δ) :
    IsKept grows level cells limits.thinnest G T L₀ F D (τ + t) (a + δ)
      (postureAt motion t).toState := by
  have mark := solves.mark t t_mem
  refine ⟨fun (i : start.alive) raised => ?_, fun (i : start.alive) never => ?_⟩
  · change grows (motion.cell t i).mark.strain at raised
    rw [mark i] at raised
    obtain ⟨m, line, count, le⟩ := kept.raised i raised
    refine ⟨m, line, ?_, ?_⟩
    · have law := lengthens solves i
      have length_nonneg := t_mem.1.trans t_mem.2
      have continuous : ContinuousOn (fun u => (motion.cell u i).rest.L) (Icc 0 length) := by
        refine ((law.continuousOn length_nonneg).add
          (continuousOn_const (c := 2 * (start.cell i).rest.r))).congr fun t t_mem => ?_
        change (motion.cell t i).rest.l + 2 * (motion.cell t i).rest.r = _
        rw [solves.radius t t_mem i]
        rfl
      have integrable := continuous.intervalIntegrable_of_Icc (μ := volume) length_nonneg
      have longer := le_mul_exp_of_le_integral (a := (start.cell i).rest.L) G_nonneg integrable
        (fun u u_mem => by
          have := law.le (integrable.const_mul G) (fun v v_mem => mul_le_mul_of_nonneg_right
            (growth i raised v v_mem) (motion.cell v i).rest.L_pos.le) u_mem
          rw [intervalIntegral.integral_const_mul, solves.cell_start] at this
          change (motion.cell u i).rest.l + 2 * (motion.cell u i).rest.r ≤
            (start.cell i).rest.l + 2 * (start.cell i).rest.r + _
          rw [solves.radius u u_mem i]
          linarith) t t_mem
      have shrunk := mul_le_mul_of_nonneg_right longer (Real.exp_pos (-(G * (τ + t)))).le
      rw [mul_assoc, ← Real.exp_add, show G * t + -(G * (τ + t)) = -(G * τ) by ring] at shrunk
      exact (add_le_add le_rfl shrunk).trans count
    · refine (rises i).trans ?_
      have more := le_mul_of_one_le_left δ_nonneg (one_le_pow₀ one_le (n := m))
      change _ ≤ F ^ m * (a + δ + m * D)
      linarith
  · change ¬ grows (motion.cell t i).mark.strain at never
    rw [mark i] at never
    exact (rises i).trans (add_le_add (kept.other i never) le_rfl)

/-- **At an event** a daughter has one division more behind it, and is shorter by two caps. -/
theorem IsKept.jump {now : model.Posture} (within : InRange limits reach now.toState)
    (kept : IsKept grows level cells limits.thinnest G T L₀ F D τ a now.toState)
    (G_nonneg : 0 ≤ G) (τ_le : τ ≤ T)
    (carries : Carries limits draws cells ⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊
      grows level F D)
    (alike : ∀ s other, model.becomes s other → (grows s ↔ grows other))
    (i : now.alive) :
    IsKept grows level cells limits.thinnest G T L₀ F D τ a
      (model.jump now i (draws.ofDivision i)) := by
  have cases := jump_cases (within.orderly.pressed i) (draws.ofDivision i)
  have thin := limits.thinnest_pos
  have F_nonneg : 0 ≤ F := zero_le_one.trans carries.one_le
  have lineal := limits.lineal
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
      obtain ⟨m, line, count, le⟩ := kept.raised i (alike.mp raised)
      rw [own]
      exact ⟨m, line, count, (carries.change _ now within i).trans le⟩
    rw [daughter.strain_eq, alike] at raised
    obtain ⟨m, line, count, le⟩ := kept.raised i raised
    refine ⟨m + 1, ?_, ?_, ?_⟩
    · rw [daughter.name_eq]
      exact ⟨(i, second), ⟨line, mem_univ _⟩, rfl⟩
    · have shorter := daughter.L_le
      have thick := within.orderly.thick i
      have later : Real.exp (-(G * T)) ≤ Real.exp (-(G * τ)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left τ_le G_nonneg))
      have caps := mul_le_mul_of_nonneg_left later (show 0 ≤ 2 * limits.thinnest by positivity)
      have less := mul_le_mul_of_nonneg_right
        (show ((model.jump now i (draws.ofDivision i)).cell j).rest.L ≤
          (now.cell i).rest.L - 2 * limits.thinnest by linarith) (Real.exp_pos (-(G * τ))).le
      push_cast
      linarith
    · have one := carries.divide _ now within i _ _ _ daughter
        ⟨m, le_ceil thin (now.cell i).rest.L_pos.le count, line⟩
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
    (kept : IsKept grows level cells limits.thinnest G T L₀ F D τ a now.toState)
    (G_nonneg : 0 ≤ G) (τ_le : τ ≤ T)
    (carries : Carries limits draws cells ⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊
      grows level F D)
    (alike : ∀ s other, model.becomes s other → (grows s ↔ grows other))
    (begins : BeginsBelow grows level a)
    {i : now.alive} (due : model.events.IsDue draws now i) :
    IsKept grows level cells limits.thinnest G T L₀ F D τ a (model.events.after draws now i) := by
  rcases after_cases due with ⟨some, after_eq⟩ | ⟨_, sort, long, after_eq⟩ <;> rw [after_eq]
  · exact kept.jump within G_nonneg τ_le carries alike i
  · have struck := model.isStruck_struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)
    have strain : grows (model.struck (now.cell i) sort
        (draws.ofChance i (now.cell i) sort)).mark.strain ↔ grows (now.cell i).mark.strain := by
      rw [model.mark_struck]
      rcases strainAfter_cases (now.cell i).mark.strain sort with same | becomes
      · exact iff_of_eq (congrArg grows same)
      · exact (alike _ _ becomes).symm
    have falls := carries.strike _ now within i sort (draws.ofChance i (now.cell i) sort)
      (Draws.waitsBefore_succ_le long)
    have cases := State.cell_strike (state := now.toState) i
      (model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort))
    have strikes : IsKept grows level cells limits.thinnest G T L₀ F D τ a
        (now.toState.strike i
          (model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort))) := by
      refine ⟨fun (j : now.alive) => ?_, fun (j : now.alive) => ?_⟩ <;>
      rcases cases j with ⟨eq, rfl⟩ | eq <;> rw [eq]
      · rw [strain]
        unfold Rod.L
        rw [struck.l_eq, struck.r_eq]
        intro raised
        obtain ⟨m, line, count, le⟩ := kept.raised j raised
        exact ⟨m, line, count, falls.trans le⟩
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

/-- **The level of every cell in a run** of at most the time `T` is at most a multiple of what it is
at the start and of what the run has made of it, and in the strains where divisions may raise it no
cell has more than `M` divisions behind it. -/
theorem exists_level_le (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T : ℝ) (v : model.names.Quantity) (K : ℝ)
    (grows : Fin model.names.strains → Prop)
    (feeds : ∀ n, grows n → ∀ t ∈ model.rise n (model.strain n).growth,
      t + of v ∈ model.production v)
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
  have thin := limits.thinnest_pos
  obtain ⟨E, E_nonneg, growth⟩ := exists_growth_le limits sound covered K
  choose H H_nonneg reads using fun n =>
    exists_total_le_of_le (model.rise n (model.strain n).growth) K
  set G := E * ∑ n, H n
  have G_nonneg : 0 ≤ G := mul_nonneg E_nonneg (Finset.sum_nonneg fun n _ => H_nonneg n)
  set L₀ := quantities start reach .length
  set cells : Set Name := range fun i : start.alive => (i : Name)
  refine ⟨⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊,
    fun level A C F D A_nonneg C_nonneg first begins rises carries N stretch run short
      outside => ?_⟩
  set M := ⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊ with M_eq
  have one_le := carries.one_le
  have F_nonneg : 0 ≤ F := zero_le_one.trans one_le
  set length := fun j => (stretch j).length
  -- in one stretch
  have evolve : ∀ j ≤ N, IsKept grows level cells limits.thinnest G T L₀ F D (beginning length j)
      (A + C * madeOf limits reach stretch v j 0) (stretch j).start →
      ∀ t ∈ Icc 0 (stretch j).length,
        IsKept grows level cells limits.thinnest G T L₀ F D (beginning length j + t)
          (A + C * madeOf limits reach stretch v j t)
            (postureAt (stretch j).motion t).toState := by
    intro j j_le kept t t_mem
    have solves := run.solves j j_le
    have within := inRange_run sound run inRange j j_le
    have rises := rises _ _ _ _ solves within
      (fun u u_mem => within_of_outside tame (outside j j_le u u_mem)) t t_mem
    rw [madeOf_eq, mul_add, ← add_assoc]
    refine kept.evolve solves one_le G_nonneg (mul_nonneg C_nonneg ?_) t_mem ?_ rises
    · exact intervalIntegral.integral_nonneg t_mem.1 fun u u_mem => total_nonneg
        (inRange_run_at sound run inRange j_le
          ⟨u_mem.1, u_mem.2.trans t_mem.2⟩).quantities_nonneg
    · intro i raised u u_mem
      have range := inRange_run_at sound run inRange j_le u_mem
      have strain : ((postureAt (stretch j).motion u).cell i).mark.strain =
          ((stretch j).start.cell i).mark.strain := congrArg Mark.strain (solves.mark u u_mem i)
      have read : ∀ t ∈ model.rise ((stretch j).start.cell i).mark.strain
          (model.strain ((stretch j).start.cell i).mark.strain).growth, ∀ w, t w ≠ 0 →
            piece limits reach stretch j u w ≤ K := fun t t_mem w reads =>
        have feeds := feeds_of_mem tame (feeds _ raised t t_mem) reads
        outside j j_le u u_mem w feeds.1 feeds.2
      have rate := growth _ _ range (bears solves u_mem) i
      unfold strainOf at rate
      rw [strain] at rate
      have small := rate fun t t_mem w hidden => read t t_mem w (by simp [hidden])
      have total_le := reads _ _ range.quantities_nonneg read
      exact small.trans (mul_le_mul_of_nonneg_left (total_le.trans
        (Finset.single_le_sum (fun n _ => H_nonneg n) (Finset.mem_univ _))) E_nonneg)
  have starts : ∀ j ≤ N, IsKept grows level cells limits.thinnest G T L₀ F D (beginning length j)
      (A + C * madeOf limits reach stretch v j 0) (stretch j).start := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [run.starts]
      have none : madeOf limits reach stretch v 0 0 = 0 := by simp [madeOf, made]
      have L_le (i : start.alive) : (start.cell i).rest.L ≤ L₀ :=
        (le_abs_self _).trans (norm_le_pi_norm (fun i => (start.cell i).rest.L) i)
      rw [none, mul_zero, add_zero]
      exact ⟨fun i _ => ⟨0, ⟨i, rfl⟩, by simpa [beginning] using L_le i,
        by simpa using first i⟩,
        fun i _ => first i⟩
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
      have τ_eq : beginning length j + (stretch j).length = beginning length (j + 1) :=
        (beginning_succ j).symm
      rw [made_eq, τ_eq] at kept
      rw [start_eq]
      exact kept.after range G_nonneg
        ((beginning_le (N := N) run.length_nonneg (Nat.le_succ_of_le j_lt) le_rfl).trans short)
        carries alike (fun s m sheds => (begins s m sheds).imp_right fun low name x u =>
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
  · obtain ⟨m, line, count, le⟩ := kept.raised i raised
    have m_le : m ≤ M :=
      le_ceil thin ((postureAt (stretch j).motion t).cell i).rest.L_pos.le count
    refine ⟨fun _ => ⟨m, m_le, line⟩, le.trans ?_⟩
    have m_le' : (m : ℝ) ≤ M := Nat.cast_le.mpr m_le
    exact mul_le_mul (pow_le_pow_right₀ one_le m_le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right m_le' D_nonneg)) (by positivity)
      (by positivity)
  · refine ⟨fun own => absurd own raised, (kept.other i raised).trans ?_⟩
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le))

end Model

end MicroSimulator
