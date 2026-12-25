module

public import MicroSimulator.WellPosedness.Boundedness.Divisions /- exists_share_le, after_cases -/

/-!
# Cells that divide in time stay short

A cell whose growth is faster the longer it is would be infinitely long in finite time, if nothing
stopped it. Where every strain of a colony draws a length at which its cells divide, and the draws
have a greatest, something does. `Model.IsCeiling` says what a length has to be above, so that no
cell gets longer: every draw, and twice every radius.

`IsShort` is what is known of the cells: under its load, no cell that can grow is longer than the
ceiling. It holds between events, as a cell that is longer than the length at which it divides has
an event due, `IsShort.posture`. An event leaves it, `IsShort.after`. A daughter has at most the
share `ρ < 1` of her parent. If her strain adds the length that it draws to the one that she is
born with, she divides at `ρ Λ` and the draw together, which is below the ceiling `Λ`.
-/

@[expose] public section

open Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **A length that no cell outgrows**, if every cell divides in time. -/
structure IsCeiling (model : Model) (Λ : ℝ) : Prop where
  /-- it is not negative -/
  nonneg : 0 ≤ Λ
  /-- a particle that is shed is not thicker than it is long -/
  radius_le : ∀ s, 2 * (((model.strain s).radius : ℚ) : ℝ) ≤ Λ
  /-- a daughter and what is drawn for her are not longer together -/
  drawn_le : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ (∀ s u, (model.strain s).share u ≤ ρ ∧
    1 - (model.strain s).share u ≤ ρ) ∧ ∀ s length, (model.strain s).divisionLength = some length →
      ∀ u, length.sample u ≤ (1 - ρ) * Λ

/-- **There are such lengths**, above any number. -/
theorem exists_isCeiling (divides : model.dividesInTime)
    (shares : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ s u,
      (model.strain s).share u ≤ ρ ∧ 1 - (model.strain s).share u ≤ ρ) :
    ∃ Λ₀, ∀ Λ ≥ Λ₀, model.IsCeiling Λ := by
  obtain ⟨ρ, ρ_nonneg, ρ_lt, share_le⟩ := shares
  have each (s : Fin model.names.strains) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ length, (model.strain s).divisionLength = some length → ∀ u, length.sample u ≤ D := by
    cases stated : (model.strain s).divisionLength with
    | none => exact ⟨0, le_rfl, nofun⟩
    | some length =>
      have timed := of_decide_eq_true divides s
      simp only [Strain.dividesInTime, Strain.isIdle, Strain.holdsLength, stated,
        Option.isSome_some, Option.all_some, Option.isNone_some, Bool.and_eq_true, Bool.true_and,
        Bool.and_false, Bool.false_and, Bool.or_false] at timed
      obtain ⟨high, high_eq⟩ := Option.isSome_iff_exists.mp timed.2
      refine ⟨max high 0, le_max_right _ _, fun other eq u => ?_⟩
      obtain rfl := Option.some.inj eq
      exact (Distribution.sample_le_greatest high_eq u).trans (le_max_left _ _)
  choose D D_nonneg sample_le using each
  have share_pos : 0 < 1 - ρ := by linarith
  have radius_nonneg (s : Fin model.names.strains) :
      0 ≤ 2 * (((model.strain s).radius : ℚ) : ℝ) :=
    mul_nonneg zero_le_two (Rat.cast_pos.mpr (model.strain s).radius.2).le
  refine ⟨∑ s, (D s / (1 - ρ) + 2 * (((model.strain s).radius : ℚ) : ℝ)), fun Λ above => ?_⟩
  have part_nonneg (s) : 0 ≤ D s / (1 - ρ) + 2 * (((model.strain s).radius : ℚ) : ℝ) :=
    add_nonneg (div_nonneg (D_nonneg s) share_pos.le) (radius_nonneg s)
  have part_le (s) : D s / (1 - ρ) + 2 * (((model.strain s).radius : ℚ) : ℝ) ≤ Λ :=
    (Finset.single_le_sum (fun s _ => part_nonneg s) (Finset.mem_univ s)).trans above
  refine ⟨(Finset.sum_nonneg fun s _ => part_nonneg s).trans above, fun s => ?_, ρ, ρ_nonneg,
    ρ_lt.le, share_le, fun s length eq u => (sample_le s length eq u).trans ?_⟩
  · linarith [part_le s, div_nonneg (D_nonneg s) share_pos.le]
  · rw [← div_le_iff₀' share_pos]
    linarith [part_le s, radius_nonneg s]

/-- **No cell that can grow is longer** than `Λ`, or divides at a greater length. -/
def IsShort (Λ : ℝ) (state : model.State) : Prop :=
  ∀ i, (model.strain (state.cell i).mark.strain).isIdle = false →
    2 * (state.cell i).rest.r ≤ Λ ∧ (state.cell i).mark.divisionLength ≤ Λ ∧
      (state.cell i).pressed.l ≤ Λ

namespace IsShort

variable {Λ : ℝ} {start : model.State} {T : ℝ}
  {motion : Motion model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names) start.alive}
  {draws : Draws model.names.Chance}

/-- **Cells stay short until an event is due.** -/
theorem posture (divides : model.dividesInTime) (short : IsShort Λ start)
    (solves : model.coupled.IsSolution T start motion)
    (quiet : ∀ t ∈ Ico 0 T, ∀ i, ¬ model.events.IsDue draws (motion.posture start.t t) i)
    {t : ℝ} (t_mem : t ∈ Icc 0 T) : IsShort Λ (motion.posture start.t t).toState := by
  intro i grows
  have mark := solves.mark t t_mem i
  change (model.strain (motion.cell t i).mark.strain).isIdle = false at grows
  rw [mark] at grows
  obtain ⟨r_le, D_le, l_le⟩ := short i grows
  have r_eq := solves.radius t t_mem i
  refine ⟨(congrArg (2 * ·) r_eq).trans_le r_le,
    (congrArg Mark.divisionLength mark).trans_le D_le, ?_⟩
  change (motion.cell t i).pressed.l ≤ Λ
  have before (s) (s_mem : s ∈ Ico 0 T) : (motion.cell s i).pressed.l ≤ Λ := by
    have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.le⟩
    by_contra long
    refine quiet s s_mem i ⟨.inl .divisionLength, ?_⟩
    change 0 ≤ (model.strain (motion.cell s i).mark.strain).divisionLength.elim (-1) fun _ =>
      min ((motion.cell s i).pressed.l - (motion.cell s i).mark.divisionLength)
        ((motion.cell s i).pressed.l - 2 * (motion.cell s i).rest.r)
    rw [solves.mark s s_mem' i, solves.radius s s_mem' i]
    have timed := (Bool.or_eq_true _ _).mp
      (of_decide_eq_true divides (start.cell i).mark.strain)
    rw [grows] at timed
    have states := ((Bool.and_eq_true _ _).mp (timed.resolve_right nofun)).1
    obtain ⟨length, eq⟩ := Option.isSome_iff_exists.mp states
    rw [eq]
    exact le_min (by linarith) (by linarith)
  rcases t_mem.2.lt_or_eq with earlier | rfl
  · exact before t ⟨t_mem.1, earlier⟩
  rcases t_mem.1.lt_or_eq with t_pos | rfl
  · have varies : ContinuousOn (fun s => (motion.cell s i).pressed.l) (Icc 0 t) := by
      refine (((solves.elongates i).continuousOn t_mem.1).sub
        ((solves.yields i).continuousOn t_mem.1)).congr fun s s_mem => ?_
      exact (solves.isPressed s_mem i).l_eq
    have closed := varies.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := Λ))
    have inside := closure_minimal
      (fun s s_mem => ⟨⟨s_mem.1, s_mem.2.le⟩, before s s_mem⟩ :
        Ico 0 t ⊆ Icc 0 t ∩ (fun s => (motion.cell s i).pressed.l) ⁻¹' Iic Λ) closed
    rw [closure_Ico t_pos.ne] at inside
    exact (inside ⟨t_pos.le, le_rfl⟩).2
  · rw [solves.cell_start]
    exact l_le

variable {now : model.Posture}

/-- An idle cell keeps its strain. -/
private theorem strain_changed {i : now.alive}
    (idle : (model.strain (now.cell i).mark.strain).isIdle) :
    (model.changed now i).mark.strain = (now.cell i).mark.strain := by
  simp only [Strain.isIdle, Bool.and_eq_true, List.isEmpty_iff] at idle
  change model.nextOf (now.cell i).mark.strain _ = _
  unfold nextOf
  rw [idle.1.1.2]
  cases (List.finRange model.mostChanges).find? _ <;> rfl

/-- A random event leaves the shape of its cell, and an idle cell its strain. -/
private theorem strike (short : IsShort Λ now.toState) {i : now.alive}
    (sort : model.names.Chance) (u : ℕ → unitInterval) :
    IsShort Λ (now.toState.strike i (model.struck (now.cell i) sort u)) := by
  intro (j : now.alive) grows
  by_cases own : j = i
  · subst own
    rw [now.toState.cell_strike_self j] at grows ⊢
    have r_eq : (model.struck (now.cell j) sort u).rest.r = (now.cell j).rest.r := by
      cases sort <;> rfl
    have l_eq : (model.struck (now.cell j) sort u).pressed.l = (now.cell j).pressed.l := by
      cases sort <;> rfl
    rw [r_eq, l_eq, model.mark_struck]
    rw [model.mark_struck] at grows
    refine short j (Bool.eq_false_iff.mpr fun idle => ?_)
    have same : model.strainAfter (now.cell j).mark.strain sort = (now.cell j).mark.strain := by
      simp only [Strain.isIdle, Bool.and_eq_true, List.isEmpty_iff] at idle
      cases sort with
      | meet target => simp [strainAfter, Strain.mayMeet, idle.1.1.2]
      | _ => rfl
    change (model.strain (model.strainAfter (now.cell j).mark.strain sort)).isIdle = false at grows
    rw [same, idle] at grows
    cases grows
  · rw [now.toState.cell_strike_of_ne i _ own] at grows ⊢
    exact short j grows

/-- **An event leaves the cells short.** -/
theorem after (ceiling : model.IsCeiling Λ) (short : IsShort Λ now.toState) {i : now.alive}
    (pressed : (now.cell i).IsPressed) (due : model.events.IsDue draws now i) :
    IsShort Λ (model.events.after draws now i) := by
  obtain ⟨Λ_nonneg, radius_le, ρ, ρ_nonneg, ρ_le_one, share_le, drawn_le⟩ := ceiling
  have ρ_le : ρ * Λ ≤ Λ := mul_le_of_le_one_left Λ_nonneg ρ_le_one
  rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, sort, _, after_eq⟩ <;> rw [after_eq]
  · intro j grows
    rcases jump_cases pressed _ j with ⟨alive, eq⟩ | ⟨_, eq⟩ | ⟨second, daughter⟩
    · rw [eq] at grows ⊢
      exact short ⟨j, alive⟩ grows
    · rw [eq] at grows ⊢
      refine short i (Bool.eq_false_iff.mpr fun idle => ?_)
      change (model.strain (model.changed now i).mark.strain).isIdle = false at grows
      rw [strain_changed idle, idle] at grows
      cases grows
    · rw [daughter.strain_eq] at grows
      obtain ⟨r_le, _, l_le⟩ := short i (Bool.eq_false_iff.mpr fun idle => by
        rw [strain_changed idle, idle] at grows
        cases grows)
      have r_pos := (now.cell i).rest.r_pos
      have room := daughter.room
      have shorter : ((model.jump now i (draws.ofDivision i)).cell j).pressed.l ≤ ρ * Λ := by
        rw [daughter.pressed_l_eq]
        refine mul_le_mul ?_ (by linarith) (sub_nonneg.mpr room) ρ_nonneg
        split_ifs
        exacts [(share_le _ _).2, (share_le _ _).1]
      refine ⟨by rwa [daughter.r_eq], ?_, shorter.trans ρ_le⟩
      rw [daughter.divisionLength_eq]
      unfold Strain.nextDivision
      cases states : (model.strain (model.changed now i).mark.strain).divisionLength with
      | none => exact Λ_nonneg
      | some length =>
        have drawn := drawn_le _ length states (drawFor (draws.ofDivision i) second 3)
        have part : (if (model.strain (model.changed now i).mark.strain).addsLength then
            ((model.jump now i (draws.ofDivision i)).cell j).pressed.l else 0) ≤ ρ * Λ := by
          split_ifs
          exacts [shorter, mul_nonneg ρ_nonneg Λ_nonneg]
        simp only [Option.elim_some]
        linarith
  · have strikes := short.strike (i := i) sort (draws.ofChance i (now.cell i) sort)
    rcases model.chance_cases now i sort (draws.ofChance i (now.cell i) sort) with
      eq | ⟨m, x, _, _, eq⟩ <;> rw [eq]
    · exact strikes
    · intro j grows
      by_cases before : ↑j ∈ now.alive
      · rw [now.toState.cell_shed_of_mem i _ j before] at grows ⊢
        exact strikes ⟨j, before⟩ grows
      · rw [(now.toState.cell_shed_of_notMem i _ j before).1]
        have r_eq : (model.particle m x (draws.ofChance i (now.cell i) sort)).rest.r =
          ((model.strain m).radius : ℚ) := model.r_particleRod m x
        have l_eq : (model.particle m x (draws.ofChance i (now.cell i) sort)).pressed.l = 0 := by
          change max ((model.particleRod m x).l + -0) 0 = 0
          rw [model.l_particleRod, neg_zero, add_zero, max_self]
        refine ⟨by rw [r_eq]; exact radius_le m, ?_, l_eq.trans_le Λ_nonneg⟩
        change (model.strain m).nextDivision _ ((0 : ℚ≥0) : ℚ) ≤ Λ
        unfold Strain.nextDivision
        cases states : (model.strain m).divisionLength with
        | none => exact Λ_nonneg
        | some length =>
          have drawn := drawn_le m length states (draws.ofChance i (now.cell i) sort 32)
          have rest := mul_nonneg ρ_nonneg Λ_nonneg
          simp only [Option.elim_some, NNRat.cast_zero, Rat.cast_zero, ite_self, zero_add]
          linarith

/-- **The cells of a run stay short.** -/
theorem run (divides : model.dividesInTime) (ceiling : model.IsCeiling Λ) (short : IsShort Λ start)
    {N : ℕ} {stretch : ℕ → model.Stretch} (runs : model.coupled.IsRun draws start N stretch) :
    ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, IsShort Λ ((stretch j).posture t).toState := by
  have starts : ∀ j ≤ N, IsShort Λ (stretch j).start := by
    intro j
    induction j with
    | zero => exact fun _ => runs.starts.symm ▸ short
    | succ j step =>
      intro j_lt
      have j_le := Nat.le_of_succ_le j_lt
      have last : (stretch j).length ∈ Icc 0 (stretch j).length :=
        ⟨runs.length_nonneg j j_le, le_rfl⟩
      obtain ⟨i, next, start_eq⟩ := runs.jumps j j_lt
      rw [start_eq]
      exact ((step j_le).posture divides (runs.solves j j_le) (runs.quiet j j_le) last).after
        ceiling ((runs.solves j j_le).isPressed last i) next.1
  exact fun j j_le t t_mem =>
    (starts j j_le).posture divides (runs.solves j j_le) (runs.quiet j j_le) t_mem

end IsShort

end MicroSimulator.Model
