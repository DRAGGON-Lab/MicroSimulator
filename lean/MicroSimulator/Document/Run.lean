module

public import MicroSimulator.Document.Balance /- exists_census_le -/
public import MicroSimulator.Document.Joined /- made -/
public import MicroSimulator.Document.Passage /- InRange.jump, IsDaughter -/

/-!
# A colony over many events

A run goes from stretch to stretch, and `Evolution` and `Passage` say what a colony does in each and
between them. Here the two are put together: every number of the census is at most a start and a
multiple of what the run has made of it, `Model.exists_made_le_of_ne` and
`Model.exists_made_le_species`.

For all but the species that is a sum over the stretches, since they do not rise at an event. A
species can. A strain may give each daughter twice what the parent had, and then the level of a cell
grows by a factor with each division behind it. So the divisions behind a cell are counted, along
its line of descent alone. Suppose its strain grows at a rate of at most `G`. A division leaves a
daughter shorter than its parent by at least `2r₀`, and between divisions a cell is stretched by at
most `exp(G t)`. After `m` divisions a cell of length `L` therefore has

  `2r₀ m exp(-G T) + L exp(-G t) ≤ L₀`

for the greatest length `L₀` at the start, and `m` has a bound. The factors are bounded as well,
since the cells that descend from the start by at most so many divisions have finitely many names,
and the draws of an event belong to a name and the number of the event. A cell comes to its division
after as many events as it has changed its strain, which are few as well. All strains of a line
count as multiplying the same species, `Model.multiplies`, so a change of strain keeps the bound.

That `G` exists is what the check asks of such a strain. `Model.production` counts growth in what a
species is made of, and in a tame model whatever growth reads is then bounded before the species is.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits}

/-- The stretches of a run of a document. -/
abbrev Stretch (model : Model) :=
  MicroSimulator.Stretch model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names)

/-- **The reach of a colony** at the start of each stretch. -/
noncomputable def reaches (limits : model.Limits) (reach : ℝ) (stretch : ℕ → model.Stretch) :
    ℕ → ℝ
  | 0 => reach
  | j + 1 => reachAt limits (reaches limits reach stretch j) (stretch j).motion (stretch j).length

/-- **The census of a run**, a piece for each stretch. -/
noncomputable def piece (limits : model.Limits) (reach : ℝ) (stretch : ℕ → model.Stretch) (j : ℕ)
    (t : ℝ) : model.names.Quantity → ℝ :=
  censusAt limits (reaches limits reach stretch j) (stretch j).motion t

/-- **What a run has made** of a quantity, up to the time `t` of the stretch `j`. -/
noncomputable def madeOf (limits : model.Limits) (reach : ℝ) (stretch : ℕ → model.Stretch)
    (v : model.names.Quantity) (j : ℕ) (t : ℝ) : ℝ :=
  made (fun j => (stretch j).length)
    (fun j u => total (model.production v) (piece limits reach stretch j u)) j t

variable {draws : Draws model.names.Chance} {start : model.State} {N : ℕ}
  {stretch : ℕ → model.Stretch} {reach : ℝ}

/-- **A colony stays in range for all of a run.** -/
theorem inRange_run (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start) :
    ∀ j ≤ N, InRange limits (reaches limits reach stretch j) (stretch j).start := by
  intro j
  induction j with
  | zero => exact fun _ => run.starts ▸ inRange
  | succ j ih =>
    intro j_lt
    have j_le := (Nat.lt_of_succ_le j_lt).le
    obtain ⟨i, next, start_eq⟩ := run.jumps j (Nat.lt_of_succ_le j_lt)
    have within := inRange_postureAt (run.solves j j_le) sound (ih j_le)
      ⟨run.length_nonneg j j_le, le_rfl⟩
    rw [start_eq]
    exact within.after next.1

/-- At every time of a run the colony is in range. -/
theorem inRange_run_at (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start)
    {j : ℕ} (j_le : j ≤ N) {t : ℝ} (t_mem : t ∈ Icc 0 (stretch j).length) :
    InRange limits (reachAt limits (reaches limits reach stretch j) (stretch j).motion t)
      (postureAt (stretch j).motion t).toState :=
  inRange_postureAt (run.solves j j_le) sound (inRange_run sound run inRange j j_le) t_mem

/-- What a run has made is not negative. -/
theorem madeOf_nonneg (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start)
    (v : model.names.Quantity) {j : ℕ} (j_le : j ≤ N) {t : ℝ}
    (t_mem : t ∈ Icc 0 (stretch j).length) : 0 ≤ madeOf limits reach stretch v j t :=
  made_nonneg (N := N) (length := fun j => (stretch j).length) run.length_nonneg
    (fun _ j_le _ t_mem =>
      total_nonneg (inRange_run_at sound run inRange j_le t_mem).census_nonneg) j_le t_mem

/-- What a run has made is what it had made before the stretch, and what it makes in it. -/
theorem madeOf_eq (v : model.names.Quantity) (j : ℕ) (t : ℝ) :
    madeOf limits reach stretch v j t = madeOf limits reach stretch v j 0 +
      ∫ u in 0..t, total (model.production v)
        (censusAt limits (reaches limits reach stretch j) (stretch j).motion u) := by
  simp [madeOf, made, piece]

/-! ### All but the species -/

/-- **All numbers of the census but the species** are at most their start and a multiple of what the
run has made of them. -/
theorem exists_made_le_of_ne (limits : model.Limits) (sound : model.isSound)
    (covered : model.coversDevice) {v : model.names.Quantity} (other : ∀ s, v ≠ .species s)
    (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (draws : Draws model.names.Chance) (start : model.State) (N : ℕ)
      (stretch : ℕ → model.Stretch) (reach : ℝ),
      model.coupled.IsJoined draws start N stretch → InRange limits reach start →
      (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
        Within (model.production v) (piece limits reach stretch j t) K) →
      ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
        piece limits reach stretch j t v ≤
          census start reach v + C * madeOf limits reach stretch v j t := by
  obtain ⟨C, C_nonneg, bound⟩ := exists_census_le limits sound covered v K
  refine ⟨C, C_nonneg, fun draws start N stretch reach run inRange within => ?_⟩
  -- in one stretch
  have one : ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, piece limits reach stretch j t v ≤
      census (stretch j).start (reaches limits reach stretch j) v +
        C * ∫ u in 0..t, total (model.production v)
          (censusAt limits (reaches limits reach stretch j) (stretch j).motion u) := by
    intro j j_le t t_mem
    have := bound _ _ _ _ (run.solves j j_le) (inRange_run sound run inRange j j_le)
      (within j j_le) t t_mem
    cases v with
    | species s => exact absurd rfl (other s)
    | signal | length | colony => exact this
  have starts : ∀ j ≤ N, census (stretch j).start (reaches limits reach stretch j) v ≤
      census start reach v + C * madeOf limits reach stretch v j 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [run.starts]
      simp [madeOf, made, reaches]
    | succ j ih =>
      intro j_lt
      have j_le := (Nat.lt_of_succ_le j_lt).le
      have last : (stretch j).length ∈ Icc 0 (stretch j).length :=
        ⟨run.length_nonneg j j_le, le_rfl⟩
      obtain ⟨i, next, start_eq⟩ := run.jumps j (Nat.lt_of_succ_le j_lt)
      have orderly := (inRange_run_at sound run inRange j_le last).orderly
      have fall := census_after_le (reach := reaches limits reach stretch (j + 1))
        (orderly.pressed i) next.1 other
      have made_eq : madeOf limits reach stretch v (j + 1) 0 = _ := (made_length _ j).symm
      rw [start_eq, made_eq]
      change _ ≤ _ + C * madeOf limits reach stretch v j (stretch j).length
      rw [madeOf_eq, mul_add]
      have before := ih j_le
      have during := one j j_le _ last
      refine fall.trans (during.trans ?_)
      linarith
  intro j j_le t t_mem
  have first := starts j j_le
  have during := one j j_le t t_mem
  rw [madeOf_eq, mul_add]
  linarith

/-! ### A line of descent -/

/-- **The names and events of the cells that descend** from some cells by `m` divisions, if no cell
changes its strain more than `R` times. A cell divides after up to `R` events. -/
def descendants (R : ℕ) (cells : Set (Name × ℕ)) : ℕ → Set (Name × ℕ)
  | 0 => (fun p : (Name × ℕ) × ℕ => (p.1.1, p.1.2 + p.2)) '' cells ×ˢ Iic R
  | m + 1 => (fun p : ((Name × ℕ) × Bool) × ℕ => (Name.daughter p.1.1.1 p.1.1.2 p.1.2, p.2)) ''
      (descendants R cells m ×ˢ univ) ×ˢ Iic R

/-- Finitely many cells have finitely many descendants after `m` divisions. -/
theorem finite_descendants (R : ℕ) {cells : Set (Name × ℕ)} (finite : cells.Finite) (m : ℕ) :
    (descendants R cells m).Finite := by
  induction m with
  | zero => exact (finite.prod (finite_Iic R)).image _
  | succ m ih => exact ((ih.prod finite_univ).prod (finite_Iic R)).image _

/-- **One factor for all that is inherited** along at most `M` divisions. -/
theorem exists_factor (draws : Draws model.names.Chance) {cells : Set (Name × ℕ)}
    (finite : cells.Finite) (M : ℕ) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ m ≤ M, ∀ p ∈ descendants model.mostLeft cells m, ∀ n s second,
      ∀ q : Fin model.names.species → ℝ, 0 ≤ q s →
        (model.strain n).inherits (draws (p.1, none, p.2)).2 q second s ≤ F * q s := by
  let family : Set (Name × ℕ) := ⋃ m ∈ Finset.range (M + 1), descendants model.mostLeft cells m
  have family_finite : family.Finite :=
    (Finset.range (M + 1)).finite_toSet.biUnion fun m _ => finite_descendants _ finite m
  let factor (x : (Name × ℕ) × Fin model.names.strains × Fin model.names.species × Bool) : ℝ :=
    ((model.strain x.2.1).inheritance x.2.2.1).elim 1 fun factor =>
      factor.sample (drawFor (draws (x.1.1, none, x.1.2)).2 x.2.2.2 (6 + x.2.2.1))
  obtain ⟨F, above⟩ := ((family_finite.prod finite_univ).image factor).bddAbove
  refine ⟨max 1 F, le_max_left _ _, fun m m_le p p_mem n s second q q_nonneg => ?_⟩
  have le := above (mem_image_of_mem factor (show (p, n, s, second) ∈ family ×ˢ univ from
    ⟨mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le m_le)) p_mem, mem_univ _⟩))
  unfold Strain.inherits
  simp only [factor] at le
  cases share : (model.strain n).inheritance s with
  | none => exact le_mul_of_one_le_left q_nonneg (le_max_left _ _)
  | some share' =>
    rw [share] at le
    refine max_le (mul_nonneg (zero_le_one.trans (le_max_left _ _)) q_nonneg) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le.trans (le_max_right _ _)) q_nonneg

/-- A strain that never gives more than it has. -/
theorem inherits_le (lineal : model.isLineal) {n : Fin model.names.strains}
    {s : Fin model.names.species} (never : ¬ model.multiplies n s) (u : ℕ → unitInterval)
    (q : Fin model.names.species → ℝ) (second : Bool) (q_nonneg : 0 ≤ q s) :
    (model.strain n).inherits u q second s ≤ q s := by
  replace never : ¬ model.multipliesNow n s := fun now => by
    simp only [isLineal, Bool.and_eq_true, decide_eq_true_eq] at lineal
    exact never (lineal.2 n s now)
  unfold Strain.inherits
  unfold multipliesNow at never
  cases share : (model.strain n).inheritance s with
  | none => exact le_rfl
  | some factor =>
    rw [share] at never
    simp only [Option.any_some, Bool.not_eq_true', Bool.not_eq_false] at never
    obtain ⟨high, high_eq, high_le⟩ := (Option.any_eq_true _ _).mp never
    have le_one : factor.sample (drawFor u second (6 + s)) ≤ 1 :=
      (Distribution.sample_le_greatest high_eq _).trans
        (by exact_mod_cast of_decide_eq_true high_le)
    exact max_le q_nonneg (mul_le_of_le_one_right q_nonneg le_one)

/-- In a tame model, whatever growth reads in a strain that multiplies a species feeds the species
from outside of its loop. -/
theorem feeds_of_multiplies (tame : model.isTame) {n : Fin model.names.strains}
    {s : Fin model.names.species} (multiplies : model.multiplies n s)
    {t : Monomial (Fin model.names.signals) (Fin model.names.species)}
    (t_mem : t ∈ model.rise n (model.strain n).growth) {w : model.names.Quantity}
    (reads : t w ≠ 0) : w ∈ model.feeders (.species s) ∧ w ∉ model.loop (.species s) := by
  have made : t + of (.species s) ∈ model.production (.species s) := by
    refine List.mem_flatMap.mpr ⟨n, List.mem_finRange n, List.mem_append_right _ ?_⟩
    rw [ite_eq_left multiplies]
    exact List.mem_map_of_mem (f := (· + of (.species s))) t_mem
  refine ⟨by simpa [feeders] using ⟨_, made, by simp [reads]⟩, fun inside => reads ?_⟩
  have total_le : ∑ w ∈ model.loop (.species s), (t w + (of (.species s) : Monomial
      (Fin model.names.signals) (Fin model.names.species)) w) ≤ 1 :=
    of_decide_eq_true tame _ _ made
  have self : (.species s : model.names.Quantity) ∈ model.loop (.species s) :=
    (model.mem_loop).mpr (.inl rfl)
  have one : (1 : WithTop ℚ≥0) ≤ ∑ w ∈ model.loop (.species s),
      (of (.species s) : Monomial _ _) w :=
    (show (1 : WithTop ℚ≥0) ≤ of (.species s) (.species s) by simp [of]).trans
      (Finset.single_le_sum (f := (of (.species s) : Monomial (Fin model.names.signals)
        (Fin model.names.species))) (fun _ _ => zero_le) self)
  have both : t w + 1 ≤ 0 + 1 := by
    rw [zero_add]
    refine le_trans (add_le_add
      (Finset.single_le_sum (f := t) (fun _ _ => zero_le) inside) one) ?_
    rw [← Finset.sum_add_distrib]
    exact total_le
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_right WithTop.one_ne_top).mp both)

/-- **What is known of the species `s` along the lines of descent** at the time `τ`, where `a` is
what a cell would have at most if no division had multiplied it. -/
structure IsKept (s : Fin model.names.species) (cells : Set (Name × ℕ)) (r₀ G T L₀ F τ a : ℝ)
    (state : model.State) : Prop where
  /-- in a strain that multiplies the species, the divisions behind a cell are counted -/
  multiplied : ∀ i, model.multiplies (state.cell i).mark.strain s →
    ∃ m : ℕ, (∀ r ≤ model.changesLeft (state.cell i).mark.strain,
        ((i : Name), (state.cell i).events + r) ∈ descendants model.mostLeft cells m) ∧
      2 * r₀ * m * Real.exp (-(G * T)) + (state.cell i).rest.L * Real.exp (-(G * τ)) ≤ L₀ ∧
      (state.cell i).q s ≤ F ^ m * a
  /-- in any other strain nothing multiplies it -/
  other : ∀ i, ¬ model.multiplies (state.cell i).mark.strain s → (state.cell i).q s ≤ a

variable {s : Fin model.names.species} {cells : Set (Name × ℕ)} {G T L₀ F τ a : ℝ}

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
    (kept : IsKept s cells limits.thinnest G T L₀ F τ a start)
    (solves : model.coupled.IsSolution length start motion) (one_le : 1 ≤ F) (G_nonneg : 0 ≤ G)
    (δ_nonneg : 0 ≤ δ) {t : ℝ} (t_mem : t ∈ Icc 0 length)
    (growth : ∀ i, model.multiplies (start.cell i).mark.strain s → ∀ u ∈ Icc 0 length,
      rateAt motion i u ≤ G)
    (rises : ∀ i, (motion.cell t i).q s ≤ (start.cell i).q s + δ) :
    IsKept s cells limits.thinnest G T L₀ F (τ + t) (a + δ) (postureAt motion t).toState := by
  have mark := solves.mark t t_mem
  refine ⟨fun (i : start.alive) multiplies => ?_, fun (i : start.alive) never => ?_⟩
  · change model.multiplies (motion.cell t i).mark.strain s at multiplies
    rw [mark i] at multiplies
    obtain ⟨m, line, count, q_le⟩ := kept.multiplied i multiplies
    refine ⟨m, ?_, ?_, ?_⟩
    · change ∀ r ≤ model.changesLeft (motion.cell t i).mark.strain,
        ((i : Name), (motion.cell t i).events + r) ∈ _
      rwa [solves.events t t_mem i, mark i]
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
            (growth i multiplies v v_mem) (motion.cell v i).rest.L_pos.le) u_mem
          rw [intervalIntegral.integral_const_mul, solves.cell_start] at this
          change (motion.cell u i).rest.l + 2 * (motion.cell u i).rest.r ≤
            (start.cell i).rest.l + 2 * (start.cell i).rest.r + _
          rw [solves.radius u u_mem i]
          linarith) t t_mem
      have shrunk := mul_le_mul_of_nonneg_right longer (Real.exp_pos (-(G * (τ + t)))).le
      rw [mul_assoc, ← Real.exp_add, show G * t + -(G * (τ + t)) = -(G * τ) by ring] at shrunk
      exact (add_le_add le_rfl shrunk).trans count
    · refine (rises i).trans ?_
      rw [mul_add]
      exact add_le_add q_le (le_mul_of_one_le_left δ_nonneg (one_le_pow₀ one_le))
  · change ¬ model.multiplies (motion.cell t i).mark.strain s at never
    rw [mark i] at never
    exact (rises i).trans (add_le_add (kept.other i never) le_rfl)

/-- **At an event** a daughter has one division more behind it, and is shorter by two caps. -/
theorem IsKept.jump {now : model.Posture} (within : InRange limits reach now.toState)
    (kept : IsKept s cells limits.thinnest G T L₀ F τ a now.toState) (one_le : 1 ≤ F)
    (G_nonneg : 0 ≤ G) (τ_le : τ ≤ T)
    (factor : ∀ m ≤ ⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊,
      ∀ p ∈ descendants model.mostLeft cells m, ∀ n s second,
        ∀ q : Fin model.names.species → ℝ, 0 ≤ q s →
          (model.strain n).inherits (draws (p.1, none, p.2)).2 q second s ≤ F * q s)
    (lineal : model.isLineal) {i : now.alive} (due : ∃ kind, 0 ≤ model.margin now i kind) :
    IsKept s cells limits.thinnest G T L₀ F τ a
      (model.jump now i (draws.ofCondition i (now.cell i))) := by
  have cases := jump_cases (within.orderly.pressed i) (draws.ofCondition i (now.cell i))
  have thin := limits.thinnest_pos
  -- all strains of a line multiply the same species
  have alike : model.multiplies (model.changed now i).mark.strain s =
      model.multiplies (now.cell i).mark.strain s := by
    rcases changed_cases now i with same | becomes
    · rw [same]
    · exact ((lineal_of_becomes lineal becomes).2.2.2 s).symm
  refine ⟨fun j multiplies => ?_, fun j never => ?_⟩
  · rcases cases j with ⟨alive, same⟩ | ⟨own, same⟩ | ⟨second, daughter⟩
    · rw [same] at multiplies ⊢
      exact kept.multiplied ⟨j, alive⟩ multiplies
    · rw [same] at multiplies ⊢
      obtain ⟨m, line, rest⟩ := kept.multiplied i (alike ▸ multiplies)
      refine ⟨m, fun r r_le => ?_, rest⟩
      -- an event that keeps the cell is a change of strain
      have fewer : model.changesLeft (model.changed now i).mark.strain <
          model.changesLeft (now.cell i).mark.strain :=
        changesLeft_nextOf_lt lineal (change_of_kept due own.symm)
      rw [own]
      change r ≤ model.changesLeft (model.changed now i).mark.strain at r_le
      have := line (1 + r) (by omega)
      rwa [← Nat.add_assoc] at this
    rw [daughter.strain_eq, alike] at multiplies
    obtain ⟨m, line, count, q_le⟩ := kept.multiplied i multiplies
    have line' := line 0 (Nat.zero_le _)
    refine ⟨m + 1, fun r r_le => ?_, ?_, ?_⟩
    · rw [daughter.name_eq, daughter.events_eq]
      exact ⟨(((i, (now.cell i).events), second), r), ⟨⟨line', mem_univ _⟩,
        r_le.trans (changesLeft_le _)⟩, by simp⟩
    · have shorter := daughter.L_le
      have thick := within.orderly.thick i
      have later : Real.exp (-(G * T)) ≤ Real.exp (-(G * τ)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left τ_le G_nonneg))
      have caps := mul_le_mul_of_nonneg_left later (show 0 ≤ 2 * limits.thinnest by positivity)
      have less := mul_le_mul_of_nonneg_right
        (show ((model.jump now i (draws.ofCondition i (now.cell i))).cell j).rest.L ≤
          (now.cell i).rest.L - 2 * limits.thinnest by linarith) (Real.exp_pos (-(G * τ))).le
      push_cast
      linarith
    · rw [daughter.q_eq, pow_succ, mul_comm (F ^ m), mul_assoc]
      exact (factor m (le_ceil thin (now.cell i).rest.L_pos.le count) _ line' _ s second _
        (within.species_nonneg i s)).trans
          (mul_le_mul_of_nonneg_left q_le (zero_le_one.trans one_le))
  · rcases cases j with ⟨alive, same⟩ | ⟨_, same⟩ | ⟨second, daughter⟩
    · rw [same] at never ⊢
      exact kept.other ⟨j, alive⟩ never
    · rw [same] at never ⊢
      exact kept.other i (alike ▸ never)
    rw [daughter.strain_eq] at never
    rw [daughter.q_eq]
    exact (inherits_le lineal never _ _ _ (within.species_nonneg i s)).trans
      (kept.other i (alike ▸ never))

/-- **An event that is due** keeps what is known. A random event has no part in it. -/
theorem IsKept.after {now : model.Posture} (within : InRange limits reach now.toState)
    (kept : IsKept s cells limits.thinnest G T L₀ F τ a now.toState) (one_le : 1 ≤ F)
    (G_nonneg : 0 ≤ G) (τ_le : τ ≤ T)
    (factor : ∀ m ≤ ⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊,
      ∀ p ∈ descendants model.mostLeft cells m, ∀ n s second,
        ∀ q : Fin model.names.species → ℝ, 0 ≤ q s →
          (model.strain n).inherits (draws (p.1, none, p.2)).2 q second s ≤ F * q s)
    (lineal : model.isLineal) {i : now.alive} (due : model.events.IsDue draws now i) :
    IsKept s cells limits.thinnest G T L₀ F τ a (model.events.after draws now i) := by
  rcases after_cases due with ⟨some, after_eq⟩ | ⟨_, sort, _, after_eq⟩ <;> rw [after_eq]
  · exact kept.jump within one_le G_nonneg τ_le factor lineal some
  · have struck := model.isStruck_struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)
    have cases := State.cell_strike (state := now.toState) i
      (model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort))
    unfold Model.chance
    refine ⟨fun (j : now.alive) => ?_, fun (j : now.alive) => ?_⟩ <;>
    rcases cases j with ⟨eq, rfl⟩ | eq <;> rw [eq] <;>
    try simp only [struck.q_eq, struck.events_eq]
    exacts [kept.multiplied j, kept.multiplied j, kept.other j, kept.other j]

/-- What is hidden in the production of a quantity, in a tame model, feeds it from outside. -/
theorem within_of_outside (tame : model.isTame) {v : model.names.Quantity}
    {q : model.names.Quantity → ℝ} {K : ℝ}
    (outside : ∀ w ∈ model.feeders v, w ∉ model.loop v → q w ≤ K) :
    Within (model.production v) q K := by
  intro t t_mem w hidden
  refine outside w (by simpa [feeders] using ⟨t, t_mem, by simp [hidden]⟩) fun inside => ?_
  have := (Finset.single_le_sum (f := t) (fun _ _ => zero_le) inside).trans
    (of_decide_eq_true tame v t t_mem)
  rw [hidden] at this
  exact absurd (top_le_iff.mp this) WithTop.one_ne_top

/-- **The level of a species** in a run of at most the time `T` is at most a multiple of its start
and of what the run has made of it. -/
theorem exists_made_le_species (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T : ℝ)
    (s : Fin model.names.species) (K : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (N : ℕ) (stretch : ℕ → model.Stretch),
      model.coupled.IsJoined draws start N stretch →
      beginning (fun j => (stretch j).length) (N + 1) ≤ T →
      (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ w ∈ model.feeders (.species s),
        w ∉ model.loop (.species s) → piece limits reach stretch j t w ≤ K) →
      ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
        piece limits reach stretch j t (.species s) ≤
          A + C * madeOf limits reach stretch (.species s) j t := by
  have tame : model.isTame := isTame_of_isSound sound
  have thin := limits.thinnest_pos
  obtain ⟨C, C_nonneg, bound⟩ := exists_census_le limits sound covered (.species s) K
  obtain ⟨D, D_nonneg, growth⟩ := exists_growth_le limits sound covered K
  choose E E_nonneg reads using fun n =>
    exists_total_le_of_le (model.rise n (model.strain n).growth) K
  set G := D * ∑ n, E n
  have G_nonneg : 0 ≤ G := mul_nonneg D_nonneg (Finset.sum_nonneg fun n _ => E_nonneg n)
  set L₀ := census start reach .length
  set q₀ := census start reach (.species s)
  have q₀_nonneg : 0 ≤ q₀ := inRange.census_nonneg _
  let cells : Set (Name × ℕ) := range fun i : start.alive => ((i : Name), (start.cell i).events)
  set M := ⌈L₀ * Real.exp (G * T) / (2 * limits.thinnest)⌉₊ with M_eq
  obtain ⟨F, one_le, factor⟩ := exists_factor (model := model) draws
    (finite_range _ : cells.Finite) M
  have F_nonneg : 0 ≤ F := zero_le_one.trans one_le
  refine ⟨F ^ M * q₀, F ^ M * C, by positivity, by positivity,
    fun N stretch run short outside => ?_⟩
  set length := fun j => (stretch j).length
  -- in one stretch
  have evolve : ∀ j ≤ N, IsKept s cells limits.thinnest G T L₀ F (beginning length j)
      (q₀ + C * madeOf limits reach stretch (.species s) j 0) (stretch j).start →
      ∀ t ∈ Icc 0 (stretch j).length,
        IsKept s cells limits.thinnest G T L₀ F (beginning length j + t)
          (q₀ + C * madeOf limits reach stretch (.species s) j t)
            (postureAt (stretch j).motion t).toState := by
    intro j j_le kept t t_mem
    have solves := run.solves j j_le
    have within := inRange_run sound run inRange j j_le
    have rises := bound _ _ _ _ solves within
      (fun u u_mem => within_of_outside tame (outside j j_le u u_mem)) t t_mem
    rw [madeOf_eq, mul_add, ← add_assoc]
    refine kept.evolve solves one_le G_nonneg (mul_nonneg C_nonneg ?_) t_mem ?_ rises
    · exact intervalIntegral.integral_nonneg t_mem.1 fun u u_mem => total_nonneg
        (inRange_run_at sound run inRange j_le
          ⟨u_mem.1, u_mem.2.trans t_mem.2⟩).census_nonneg
    · intro i multiplies u u_mem
      have range := inRange_run_at sound run inRange j_le u_mem
      have strain : ((postureAt (stretch j).motion u).cell i).mark.strain =
          ((stretch j).start.cell i).mark.strain := congrArg Mark.strain (solves.mark u u_mem i)
      have read : ∀ t ∈ model.rise ((stretch j).start.cell i).mark.strain
          (model.strain ((stretch j).start.cell i).mark.strain).growth, ∀ w, t w ≠ 0 →
            piece limits reach stretch j u w ≤ K := fun t t_mem w reads =>
        have feeds := feeds_of_multiplies tame multiplies t_mem reads
        outside j j_le u u_mem w feeds.1 feeds.2
      have rate := growth _ _ range (bears solves u_mem) i
      unfold strainOf at rate
      rw [strain] at rate
      have small := rate fun t t_mem w hidden => read t t_mem w (by simp [hidden])
      have total_le := reads _ _ range.census_nonneg read
      exact small.trans (mul_le_mul_of_nonneg_left (total_le.trans
        (Finset.single_le_sum (fun n _ => E_nonneg n) (Finset.mem_univ _))) D_nonneg)
  have starts : ∀ j ≤ N, IsKept s cells limits.thinnest G T L₀ F (beginning length j)
      (q₀ + C * madeOf limits reach stretch (.species s) j 0) (stretch j).start := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [run.starts]
      have none : madeOf limits reach stretch (.species s) 0 0 = 0 := by simp [madeOf, made]
      have q_le (i : start.alive) : (start.cell i).q s ≤ q₀ :=
        (le_abs_self _).trans (norm_le_pi_norm (fun i => (start.cell i).q s) i)
      have L_le (i : start.alive) : (start.cell i).rest.L ≤ L₀ :=
        (le_abs_self _).trans (norm_le_pi_norm (fun i => (start.cell i).rest.L) i)
      rw [none, mul_zero, add_zero]
      exact ⟨fun i _ => ⟨0, fun r r_le =>
        ⟨((i, _), r), ⟨⟨i, rfl⟩, r_le.trans (changesLeft_le _)⟩, rfl⟩,
          by simpa [beginning] using L_le i, by simpa using q_le i⟩,
        fun i _ => q_le i⟩
    | succ j ih =>
      intro j_lt
      have j_le := (Nat.lt_of_succ_le j_lt).le
      have last : (stretch j).length ∈ Icc 0 (stretch j).length :=
        ⟨run.length_nonneg j j_le, le_rfl⟩
      obtain ⟨i, next, start_eq⟩ := run.jumps j (Nat.lt_of_succ_le j_lt)
      have range := inRange_run_at sound run inRange j_le last
      have kept := evolve j j_le (ih j_le) _ last
      have made_eq : madeOf limits reach stretch (.species s) j (stretch j).length =
        madeOf limits reach stretch (.species s) (j + 1) 0 := made_length _ j
      have τ_eq : beginning length j + (stretch j).length = beginning length (j + 1) :=
        (beginning_succ j).symm
      rw [made_eq, τ_eq] at kept
      rw [start_eq]
      exact kept.after range one_le G_nonneg
        ((beginning_le (N := N) run.length_nonneg (Nat.le_succ_of_le j_lt) le_rfl).trans short)
        factor (facts sound).lineal next.1
  intro j j_le t t_mem
  have kept := evolve j j_le (starts j j_le) t t_mem
  have made_nonneg := madeOf_nonneg sound run inRange (.species s) j_le t_mem
  set a := q₀ + C * madeOf limits reach stretch (.species s) j t with a_eq
  have a_nonneg : 0 ≤ a := by positivity
  rw [show F ^ M * q₀ + F ^ M * C * madeOf limits reach stretch (.species s) j t = F ^ M * a by
    rw [a_eq]; ring]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have q_nonneg := (inRange_run_at sound run inRange j_le t_mem).species_nonneg i s
  refine (abs_of_nonneg q_nonneg).trans_le ?_
  by_cases multiplies : model.multiplies
      ((postureAt (stretch j).motion t).cell i).mark.strain s
  · obtain ⟨m, _, count, q_le⟩ := kept.multiplied i multiplies
    exact q_le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le
      (le_ceil thin ((postureAt (stretch j).motion t).cell i).rest.L_pos.le count)) a_nonneg)
  · exact (kept.other i multiplies).trans
      (le_mul_of_one_le_left a_nonneg (one_le_pow₀ one_le))

end Model

end MicroSimulator
