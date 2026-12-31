module

public import MicroSimulator.Coupling.Model.RandomState /- stronglyMeasurable_pi -/
public import MicroSimulator.WellPosedness.Equations.AnsweringFlow /- flowOf -/

/-!
# The colony of a document in motion

What each cell feels of the fluid follows from the flow among all of them and from its place in it,
`Model.feltOf`. With that every rate of the cells is a function of the clock and of what they sense,
`Model.changeAt`. The clock enters by the push of the ports, which may jump, and everything else
varies continuously (`Model.isTimedRate_flowOf`, `Model.isTimedRate_feltOf`).

`Model.moving` puts the rates together to a `MovingColony`. It is where the check of the document is
used: a rate that the check accepts takes nothing from what is not there.
-/

@[expose] public section

open MeasureTheory Set Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach : ℝ}

/-- **What a cell feels of the fluid** in the flow among the cells, between ports that state `P`. -/
noncomputable def feltOf (s : Sensed start) (i : start.alive) (P : model.Settings) : Felt :=
  model.felt (flowOf s P).1 (cellOf s.2 i).pressed

/-- **How fast each number changes** between ports that state `P`, where each cell feels what the
flow has it feel. -/
noncomputable def changeAt (P : model.Settings) (s : Sensed start) : Number start → ℝ :=
  changeOf (fun i => feltOf s i P) s

/-- In a device without end nothing is felt. -/
theorem feltOf_eq_zero (endless : ¬ Bornology.IsBounded model.device.Ω) (s : Sensed start)
    (i : start.alive) (P : model.Settings) : feltOf s i P = 0 := by
  rw [feltOf, flowOf_eq_zero endless]
  exact model.felt_zero _

/-! ### What the cells feel varies continuously -/

/-- **What a rod feels follows the flow and the rod**, in a bounded device. -/
theorem _root_.LocallyLipschitz.felt {X : Type*} [PseudoEMetricSpace X]
    (bounded : Bornology.IsBounded model.device.Ω) {u : X → Lp ℝ³ 2 model.device.volume}
    {rod : X → Rod} (hu : LocallyLipschitz u) (hx : LocallyLipschitz fun a => (rod a).x)
    (hr : LocallyLipschitz fun a => (rod a).r) {least greatest : ℝ} (least_pos : 0 < least)
    (thick : ∀ a, (rod a).r ∈ Icc least greatest) :
    LocallyLipschitz fun a => model.felt (u a) (rod a) := by
  obtain ⟨K, K_nonneg, near⟩ :=
    model.exists_felt_sub_le bounded (greatest := greatest) least_pos
  refine (hu.prodMk (hx.prodMk hr)).of_dist_le_near fun a₀ =>
    ⟨K + K * (‖u a₀‖ + 1) * 2, _, hu.continuous.norm.continuousAt.eventually_lt_const
      (lt_add_one _), fun a _ b (b_mem : ‖u b‖ < ‖u a₀‖ + 1) => ?_⟩
  have flows := (near (u a - u b) (rod a) (rod a) (thick a).1 (thick a).2 (thick a).1
    (thick a).2).1
  have moves := (near (u b) (rod a) (rod b) (thick a).1 (thick a).2 (thick b).1 (thick b).2).2
  rw [model.felt_sub bounded] at flows
  set d := dist (u a, (rod a).x, (rod a).r) (u b, (rod b).x, (rod b).r) with d_eq
  have first : ‖u a - u b‖ ≤ d := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have second : dist (rod a).x (rod b).x ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have third : |(rod a).r - (rod b).r| ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have split : model.felt (u a) (rod a) - model.felt (u b) (rod b) =
      (model.felt (u a) (rod a) - model.felt (u b) (rod a)) +
        (model.felt (u b) (rod a) - model.felt (u b) (rod b)) := by abel
  rw [dist_eq_norm, split]
  calc _ ≤ K * ‖u a - u b‖ + K * ‖u b‖ * (dist (rod a).x (rod b).x + |(rod a).r - (rod b).r|) :=
        norm_add_le_of_le flows moves
    _ ≤ K * d + K * (‖u a₀‖ + 1) * (d + d) := by gcongr
    _ = _ := by ring

section Rates

variable (sound : model.isSound)
include sound

/-- **What the cells feel varies continuously** with the colony, with the push of the ports, and
with what they sense. -/
theorem locallyLipschitz_felt (bounded : Bornology.IsBounded model.device.Ω) :
    LocallyLipschitz fun p : Alike limits reach start × model.Settings × Sensed start =>
      fun i : start.alive => model.felt (flowOf (start := p.1.state) p.2.2 p.2.1).1
        (cellOf (start := p.1.state) p.2.2.2 i).pressed := by
  have flows : LocallyLipschitz fun p : Alike limits reach start × model.Settings × Sensed start =>
      (flowOf (start := p.1.state) p.2.2 p.2.1).1 :=
    (LipschitzWith.subtype_val _).locallyLipschitz.comp (locallyLipschitz_flowOf sound)
  exact locallyLipschitz_pi fun i => .felt bounded flows
    (LocallyLipschitz.at_any (W := model.Settings)
      (locallyLipschitz_toLp fun j => locallyLipschitz_number_alike (i, .place j)))
    (LocallyLipschitz.at_any (W := model.Settings) (locallyLipschitz_r i)) limits.thinnest_pos
    fun p => ⟨p.1.inRange.orderly.thick i,
      (p.1.inRange.greatest_radius i).trans (limits.le_thickest _)⟩

/-- **How fast each number changes varies continuously** where what the cells feel does. -/
theorem locallyLipschitz_changeOf_along
    {w : Alike limits reach start × model.Settings × Sensed start → start.alive → Felt}
    (feels : LocallyLipschitz w) : LocallyLipschitz (β := Number start → ℝ)
      fun p : Alike limits reach start × model.Settings × Sensed start =>
        changeOf (start := p.1.state) (w p) p.2.2 := by
  have senses : LocallyLipschitz fun p : Alike limits reach start × model.Settings × Sensed start =>
      (p.1, w p, p.2.2) :=
    LipschitzWith.prod_fst.locallyLipschitz.prodMk
      (feels.prodMk (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz)
  have rates := locallyLipschitz_changeOf (limits := limits) (reach := reach) (start := start) sound
  exact fun p => rates.comp senses p

variable {now : ℝ → model.Statement} (program : IsProgram now)
include program

omit sound in
/-- **What the ports state is a rate that depends on the time**, whatever the cells sense. -/
theorem isTimedRate_settings : IsTimedRate fun t (_ : Sensed start) => (now t).1 where
  near _ := ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩
  zero_le := by
    obtain ⟨B, -, le⟩ := model.exists_norm_statement_le
    exact ⟨B, fun t => (norm_fst_le _).trans (le _ (program.stated t))⟩
  measurable _ := program.measurable.fst

/-- **The flow among the cells is a rate that depends on the time**, and on what they sense. -/
theorem isTimedRate_flowOf (inRange : InRange limits reach start) :
    IsTimedRate fun t (s : Sensed start) => flowOf s (now t).1 :=
  .through (f := fun p : model.Settings × Sensed start => flowOf p.2 p.1)
    ((locallyLipschitz_flowOf sound).at_self inRange) (isTimedRate_settings program)

/-- **What the cells feel is such a rate too.** -/
theorem isTimedRate_feltOf (inRange : InRange limits reach start) :
    IsTimedRate fun t (s : Sensed start) (i : start.alive) => feltOf s i (now t).1 := by
  by_cases bounded : Bornology.IsBounded model.device.Ω
  · exact .through (f := fun p : model.Settings × Sensed start => fun i : start.alive =>
      model.felt (flowOf p.2 p.1).1 (cellOf p.2.2 i).pressed)
        ((locallyLipschitz_felt sound bounded).at_self inRange) (isTimedRate_settings program)
  · simp only [feltOf_eq_zero bounded]
    exact ⟨fun _ => ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩, ⟨0, fun _ => by simp [Pi.zero_def]⟩,
      fun _ => stronglyMeasurable_const⟩

/-- What the cells feel is bounded for as long as what they sense is continuous. -/
theorem exists_feltOf_le (inRange : InRange limits reach start) {s : ℝ → Sensed start} {T : ℝ}
    (continuous : ContinuousOn s (Icc 0 T)) (a : ℝ) :
    ∃ U : ℝ, ∀ t ∈ Icc 0 T, ∀ i, ‖feltOf (s t) i (now (a + t)).1‖ ≤ U := by
  obtain ⟨R, s_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  have timed := isTimedRate_feltOf sound program inRange
  obtain ⟨L, L_nonneg, near⟩ := timed.near |R|
  obtain ⟨C, zero_le⟩ := timed.zero_le
  refine ⟨C + L * |R|, fun t t_mem i => ?_⟩
  have small := (s_le t t_mem).trans (le_abs_self R)
  have moved := near (a + t) (s t) 0 small (by simp)
  rw [sub_zero] at moved
  have whole := (norm_le_norm_add_norm_sub' (fun i => feltOf (s t) i (now (a + t)).1)
    (fun i => feltOf (0 : Sensed start) i (now (a + t)).1)).trans (add_le_add (zero_le (a + t))
      (moved.trans (mul_le_mul_of_nonneg_left small L_nonneg)))
  exact (norm_le_pi_norm (fun i => feltOf (s t) i (now (a + t)).1) i).trans whole

end Rates

/-! ### The colony that moves -/

/-- **The weights of a colony that moves**, in a device of the volume `μ`: those by which its cells
read the signals, and those by which they cover the space around them, with what the reservoirs are
fed. -/
structure Weights (start : model.State) (μ : Measure ℝ³) where
  /-- the weights by which a cell reads and exchanges signals -/
  near : (Number start → ℝ) → start.alive → Weight μ
  /-- the weights by which it covers the space around it -/
  around : (Number start → ℝ) → start.alive → Weight μ
  /-- they vary with the numbers -/
  near_varies : ∀ i, Weight.Varies fun z => near z i
  /-- so do these -/
  around_varies : ∀ i, Weight.Varies fun z => around z i
  /-- what is made of each signal where a reservoir is fed -/
  feed : Fin model.names.signals → Weight μ

variable (sound : model.isSound)
include sound

/-- A cell without a length gains one. -/
theorem changeOf_length_nonneg (inRange : InRange limits reach start)
    (w : start.alive → Felt) (s : Sensed start)
    (i : start.alive) (gone : s.2 (i, .length) = 0) : 0 ≤ changeOf w s (i, .length) := by
  have grows := mul_nonneg (growthOf_nonneg sound inRange s i) (cellOf s.2 i).rest.L_pos.le
  have no_length : lengthOf s.2 i = 0 := by rw [lengthOf, gone, max_self]
  suffices presses : pressOf s.2 i ≤ 0 from sub_nonneg.mpr (presses.trans grows)
  unfold pressOf
  split_ifs
  · change yieldRate (lengthOf s.2 i) _ _ _ (yieldDelay
      (alongIn _ (lengthOf s.2 i) (start.cell i).rest.r (crowdOf s.2 i))
        (lengthOf s.2 i + 2 * (start.cell i).rest.r) _) ≤ 0
    have delay := delay_nonneg s.2 i
    unfold yieldRate
    rw [no_length] at delay ⊢
    rw [zero_mul, zero_div, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (compressionOf_nonneg _ i)) delay
  · exact le_rfl

omit sound in
/-- A cell without a compression is only pressed shorter. -/
theorem changeOf_compression_nonneg (w : start.alive → Felt) (s : Sensed start) (i : start.alive)
    (gone : s.2 (i, .compression) = 0) : 0 ≤ changeOf w s (i, .compression) := by
  change 0 ≤ pressOf s.2 i
  have none : compressionOf s.2 i = 0 := by
    unfold compressionOf
    rw [gone, max_self, ite_self]
  unfold pressOf
  split_ifs
  · change 0 ≤ yieldRate (lengthOf s.2 i) (compressionOf s.2 i) _ _
      (yieldDelay (alongIn _ (lengthOf s.2 i) _ _) _ _)
    unfold yieldRate
    rw [none, sub_zero]
    exact div_nonneg (div_nonneg (mul_nonneg (lengthOf_nonneg _ i) (load_pushOf_nonneg _ i))
      (Rat.cast_pos.mpr model.mechanics.axialStiffness.2).le) (delay_nonneg s.2 i)
  · exact le_rfl

/-- **The cells of a document under a program**, in a device of the volume `μ`. The numbers change
with what the cells feel of the fluid, which follows what is stated and the numbers. -/
noncomputable def movingBy (inRange : InRange limits reach start) {now : ℝ → model.Statement}
    (program : IsProgram now) {μ : Measure ℝ³} (weights : Weights start μ) :
    MovingColony μ (Fin model.names.signals) start.alive (Number start) where
  near := weights.near
  around := weights.around
  signed j := j.2.IsSigned
  near_varies := weights.near_varies
  around_varies := weights.around_varies
  change t := changeAt (now t).1
  gives := givesOf
  breaks := breaksOf
  feed := weights.feed
  change_timed := .through (f := fun p : (start.alive → Felt) × Sensed start => changeOf p.1 p.2)
    ((locallyLipschitz_changeOf sound).at_self inRange) (isTimedRate_feltOf sound program inRange)
  gives_lipschitz := (locallyLipschitz_givesOf sound).at_self inRange
  breaks_lipschitz := (locallyLipschitz_breaksOf sound).at_self inRange
  change_nonneg t s j unsigned gone := by
    obtain ⟨i, _ | _ | _ | _ | q | _⟩ := j
    · exact absurd trivial unsigned
    · exact absurd trivial unsigned
    · exact changeOf_length_nonneg sound inRange _ s i gone
    · exact changeOf_compression_nonneg _ s i gone
    · refine mul_nonneg (rateOf_nonneg sound inRange (keeps_expression sound _ q) fun _ => ?_)
        (cellOf s.2 i).rest.B_pos.le
      change max (s.2 (i, .species q)) 0 / _ = 0
      rw [gone, max_self, zero_div]
    · exact absurd trivial unsigned
  gives_nonneg s i k gone := by
    refine rateOf_nonneg sound inRange (keeps_exchange sound _ k) fun _ => ?_
    change max (s.1 i k) 0 = 0
    rw [gone, max_self]
  breaks_nonneg s i k := by
    refine mul_nonneg ?_ (cellOf s.2 i).rest.B_pos.le
    rcases exists_degradation (i := i) (k := k) sound with none | ⟨rule, x, rule_eq, x_eq, sign⟩
    · rw [none]
      exact le_rfl
    · rw [rule_eq]
      exact ((readsOf sound i).valueOf (absent := Option.none) (by simp) (fun _ => 0)
        x_eq).nonneg sign (Alike.self inRange, s)

/-- **The cells of a document between events**, under what the document states. -/
noncomputable abbrev moving (inRange : InRange limits reach start) {μ : Measure ℝ³}
    (weights : Weights start μ) :
    MovingColony μ (Fin model.names.signals) start.alive (Number start) :=
  movingBy sound inRange isProgram_statement weights

end MicroSimulator.Model
