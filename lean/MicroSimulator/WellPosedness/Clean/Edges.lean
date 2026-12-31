module

public import MicroSimulator.Foundations.Redraw /- infinitePi_eq_zero_of_update -/
public import MicroSimulator.WellPosedness.Measurability.RandomLeave /- measurable_biomassShare -/

/-!
# Numbers that are drawn fall on no edge

What an event leaves can depend on whether a number that is drawn for it is below another. At a
division a molecule goes to the first daughter if its number is below her share of the biomass. A
particle that a cell sheds is kept if its number is below the room at its place. An event is on an
edge if the two are equal. The other number depends on the cell and on other draws, not on the one
that is compared with it. So this has probability zero, `volume_hits_eq_zero`.

An event is on an edge as well if a direction that is drawn is the axis `p` of the cell, since the
part of it across the axis is then nothing. A direction is `(w cos θ, w sin θ, h)`, for a height `h`
that is drawn, `w = √(1 - h²)`, and an angle `θ`. Almost surely `w` is not zero. If the direction is
along `p`, then `p₀ sin θ = p₁ cos θ`, and `p₀` and `p₁` are not both zero. Few angles satisfy this,
`countable_angles`, so this has probability zero too, `volume_along_eq_zero`.

A daughter can be born longer than where she divides, if this length is drawn from between two
numbers that are far apart. She then divides at once. She is on an edge if she is just as long. Her
own length depends on the share that she gets, and the other is drawn for her alone, so this has
probability zero, `volume_isBornDue_eq_zero`.

For a given cell the numbers of a division, `volume_isHit_eq_zero`, and of a random event,
`Model.volume_isChanceOnEdge_eq_zero`, are thus on no edge, almost surely. One edge is left out. A
lineage that is attached stays with the daughter on whose side of the split it is. If the share of
the daughters is stated, nothing that is drawn keeps the split away from the place of attachment,
`Strain.IsAtSplit`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- The distribution of numbers that are drawn evenly. -/
noncomputable abbrev evenly : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ => (volume : Measure unitInterval)

/-! ### A number that is compared -/

/-- One number that is drawn is not one that is given. -/
theorem volume_val_eq_zero (a : ℝ) : volume {x : unitInterval | (x : ℝ) = a} = 0 :=
  Set.Subsingleton.measure_zero (fun _ x _ y => Subtype.ext (x.trans y.symm)) _

/-- **A number that is drawn does not hit one that does not depend on it.** -/
theorem volume_hits_eq_zero {g : (ℕ → unitInterval) → ℝ} (measurable : Measurable g) (j : ℕ)
    (free : ∀ z x, g (Function.update z j x) = g z) : evenly {z | (z j : ℝ) = g z} = 0 := by
  refine infinitePi_eq_zero_of_update (measurableSet_eq_fun
    (measurable_subtype_coe.comp (measurable_pi_apply j)) measurable) j fun z => ?_
  simp only [mem_ofPred_eq, Function.update_self, free]
  exact volume_val_eq_zero _

/-! ### Directions -/

/-- It is measurable whether a direction is along an axis. -/
private theorem measurableSet_along {Ω : Type*} [MeasurableSpace Ω] {d p : Ω → ℝ³}
    (random : Measurable d) (axis : StronglyMeasurable p) :
    MeasurableSet {ω | d ω - inner ℝ (d ω) (p ω) • p ω = 0} :=
  (random.stronglyMeasurable.sub (StronglyMeasurable.smul (f := fun ω => inner ℝ (d ω) (p ω))
    (random.stronglyMeasurable.inner axis) axis)).measurable (measurableSet_singleton 0)

/-- **Few angles have a given slope.** -/
theorem countable_angles {a b : ℝ} (some : a ≠ 0 ∨ b ≠ 0) :
    {θ : ℝ | a * Real.sin θ = b * Real.cos θ}.Countable := by
  set z : ℂ := ⟨a, b⟩ with z_eq
  have z_ne : z ≠ 0 := fun zero => some.elim (fun a_ne => a_ne (congrArg Complex.re zero))
    fun b_ne => b_ne (congrArg Complex.im zero)
  have cos : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have sin : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  refine (countable_range fun n : ℤ => (n : ℝ) * Real.pi + z.arg).mono fun θ here => ?_
  have zero : ‖z‖ * Real.sin (θ - z.arg) = 0 := by
    rw [Real.sin_sub]
    have here : a * Real.sin θ = b * Real.cos θ := here
    rw [← cos, ← sin] at here
    linarith
  obtain ⟨n, eq⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left
    (norm_ne_zero_iff.mpr z_ne))
  exact ⟨n, by simp only; linarith⟩

/-- **The direction drawn is not the axis**, almost surely. Its angle is drawn at `place 0` and its
height at `place 1`. -/
theorem volume_along_eq_zero (inPlane : Bool) (p : ℝ³) (place : ℕ → ℕ) :
    evenly {z | tumbleDirection inPlane (fun k => z (place k)) -
      inner ℝ (tumbleDirection inPlane fun k => z (place k)) p • p = 0} = 0 := by
  let height (z : ℕ → unitInterval) : ℝ := if inPlane then 0 else 2 * (z (place 1) : ℝ) - 1
  have random_height : Measurable height := by
    unfold height
    cases inPlane
    · exact ((measurable_subtype_coe.comp (measurable_pi_apply _)).const_mul 2).sub_const 1
    · exact measurable_const
  have ends (z : ℕ → unitInterval) (flat : ¬ 0 < 1 - height z ^ 2) :
      (z (place 1) : ℝ) = 0 ∨ (z (place 1) : ℝ) = 1 := by
    unfold height at flat
    cases inPlane
    · simp only [Bool.false_eq_true, ite_false] at flat
      have nonneg := (z (place 1)).2.1
      have le_one := (z (place 1)).2.2
      by_contra! inside
      have low := nonneg.lt_of_ne inside.1.symm
      have high := le_one.lt_of_ne inside.2
      exact flat (by nlinarith [mul_pos low (sub_pos.mpr high)])
    · simp at flat
  have direction : Measurable fun z : ℕ → unitInterval =>
      tumbleDirection inPlane fun k => z (place k) :=
    (measurable_tumbleDirection _).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply _)
  have measurable : MeasurableSet {z : ℕ → unitInterval | 0 < 1 - height z ^ 2 ∧
      tumbleDirection inPlane (fun k => z (place k)) -
        inner ℝ (tumbleDirection inPlane fun k => z (place k)) p • p = 0} :=
    (measurableSet_lt measurable_const (measurable_const.sub (random_height.pow_const 2))).inter
      (measurableSet_along direction stronglyMeasurable_const)
  have steep : evenly {z : ℕ → unitInterval | 0 < 1 - height z ^ 2 ∧
      tumbleDirection inPlane (fun k => z (place k)) -
        inner ℝ (tumbleDirection inPlane fun k => z (place k)) p • p = 0} = 0 := by
    refine infinitePi_eq_zero_of_update measurable (place 0) fun z => ?_
    -- the coordinates of the direction, for the angle that is drawn again
    have parts {x : unitInterval} (here : Function.update z (place 0) x ∈
        {z : ℕ → unitInterval | 0 < 1 - height z ^ 2 ∧
          tumbleDirection inPlane (fun k => z (place k)) -
            inner ℝ (tumbleDirection inPlane fun k => z (place k)) p • p = 0}) :
        ∃ w > 0, ∃ c : ℝ, w * Real.cos (2 * Real.pi * x) = c * p 0 ∧
          w * Real.sin (2 * Real.pi * x) = c * p 1 := by
      obtain ⟨wide, along⟩ := here
      have first := congrArg (fun v : ℝ³ => v 0) along
      have second := congrArg (fun v : ℝ³ => v 1) along
      refine ⟨_, Real.sqrt_pos.mpr wide, inner ℝ (tumbleDirection inPlane fun k =>
        Function.update z (place 0) x (place k)) p, ?_, ?_⟩
      · refine Eq.trans ?_ (sub_eq_zero.mp first)
        simp [tumbleDirection, height]
      · refine Eq.trans ?_ (sub_eq_zero.mp second)
        simp [tumbleDirection, height]
    by_cases slope : p 0 ≠ 0 ∨ p 1 ≠ 0
    · refine measure_mono_null (t := {x : unitInterval |
        p 0 * Real.sin (2 * Real.pi * x) = p 1 * Real.cos (2 * Real.pi * x)}) (fun x here => ?_)
          (Set.Countable.measure_zero ?_ _)
      · obtain ⟨w, w_pos, c, first, second⟩ := parts here
        refine mul_left_cancel₀ w_pos.ne' ?_
        linear_combination p 0 * second - p 1 * first
      · refine (countable_angles slope).preimage_of_injOn
          (f := fun x : unitInterval => 2 * Real.pi * (x : ℝ)) fun x _ y _ same => ?_
        exact Subtype.ext (mul_left_cancel₀ (by positivity) same)
    · push Not at slope
      refine measure_mono_null (fun x here => ?_) measure_empty
      obtain ⟨w, w_pos, c, first, second⟩ := parts here
      rw [slope.1, mul_zero, mul_eq_zero] at first
      rw [slope.2, mul_zero, mul_eq_zero] at second
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * (x : ℝ))
      rw [first.resolve_left w_pos.ne', second.resolve_left w_pos.ne'] at this
      norm_num at this
  refine measure_mono_null (fun z along => ?_) (measure_union_null steep (measure_union_null
    (volume_hits_eq_zero (g := fun _ => 0) measurable_const (place 1) fun _ _ => rfl)
      (volume_hits_eq_zero (g := fun _ => 1) measurable_const (place 1) fun _ _ => rfl)))
  by_cases flat : 0 < 1 - height z ^ 2
  exacts [.inl ⟨flat, along⟩, .inr (ends z flat)]

/-! ### Divisions -/

section Division

open Document

variable {names : Vocabulary} (strain : Strain names)

/-- **A number that is drawn for a division hits an edge**: a direction the axis of the parent, or
the number of a molecule the share of the biomass. -/
def Document.Strain.IsHit (u : ℕ → unitInterval) (parent : names.Cell) : Prop :=
  (strain.divisionAxis = .across ∧ ∃ second, strain.drawnAcross u parent.rest.p second = 0) ∨
    ∃ p ∈ strain.shares, ∃ m < countOf (parent.mark.property p),
      (strain.moleculesFor u p m : ℝ) = strain.biomassShare u parent

/-- **A lineage that is attached is so just at the split** that decides which daughter stays. -/
def Document.Strain.IsAtSplit (u : ℕ → unitInterval) (parent : names.Cell) : Prop :=
  strain.anchors ∧ parent.mark.fixed ∧ strain.pastSplit u parent = 0

/-- These are all edges of a division. -/
theorem Document.Strain.onEdge_iff {u : ℕ → unitInterval} {parent : names.Cell} :
    strain.OnEdge u parent ↔ strain.IsHit u parent ∨ strain.IsAtSplit u parent :=
  or_assoc.symm

/-- The share of the biomass depends on the first number alone. -/
private theorem biomassShare_update (u : ℕ → unitInterval) (parent : names.Cell) {j : ℕ}
    (later : j ≠ 0) (x : unitInterval) :
    strain.biomassShare (Function.update u j x) parent = strain.biomassShare u parent := by
  have share : strain.share (Function.update u j x) = strain.share u := by
    simp only [Strain.share, Function.update_of_ne later.symm]
  simp only [Strain.biomassShare, share]

/-- **Almost surely the numbers of a division hit no edge**, for a given parent. -/
theorem volume_isHit_eq_zero (parent : names.Cell) :
    evenly {u | strain.IsHit u parent} = 0 := by
  refine measure_union_null (measure_mono_null (t := ⋃ second,
    {u | strain.drawnAcross u parent.rest.p second = 0}) (fun u ⟨_, second, zero⟩ =>
      mem_iUnion.mpr ⟨second, zero⟩) (measure_iUnion_null fun second => ?_))
    (measure_mono_null (t := ⋃ p, ⋃ m,
      {u | (strain.moleculesFor u p m : ℝ) = strain.biomassShare u parent})
        (fun u ⟨p, _, m, _, same⟩ => mem_iUnion₂.mpr ⟨p, m, same⟩)
          (measure_iUnion_null fun p => measure_iUnion_null fun m => ?_))
  · exact volume_along_eq_zero (strain.jitter = .xy) parent.rest.p
      fun k => 2 * (4 + k) + second.toNat + 1
  · exact volume_hits_eq_zero (strain.measurable_biomassShare measurable_id
      stronglyMeasurable_const) _ fun u x => biomassShare_update strain u parent (by omega) x

/-- **A daughter is born just as long as where she divides**, though this length is drawn evenly
from between two numbers. -/
def Document.Strain.IsBornDue (u : ℕ → unitInterval) (parent : names.Cell) : Prop :=
  (∃ lower upper, strain.divisionLength = some ⟨.uniform lower upper, none, none⟩ ∧
    lower < upper) ∧ ∃ second, strain.daughterLength u parent second =
      strain.nextDivision (drawFor u second 3) (strain.daughterLength u parent second)

/-- **Almost surely none is**, for a given parent. -/
theorem volume_isBornDue_eq_zero (parent : names.Cell) :
    evenly {u | strain.IsBornDue u parent} = 0 := by
  by_cases even : ∃ lower upper, strain.divisionLength =
      some ⟨.uniform lower upper, none, none⟩ ∧ lower < upper
  swap
  · exact measure_mono_null (fun _ born => even born.1) measure_empty
  obtain ⟨lower, upper, divides, less⟩ := even
  have wide : (0 : ℝ) < upper - lower := sub_pos.mpr (by exact_mod_cast less)
  -- the number that would make her so
  let number (second : Bool) (u : ℕ → unitInterval) : ℝ :=
    ((if strain.addsLength then 0 else strain.daughterLength u parent second) - lower) /
      (upper - lower)
  refine measure_mono_null (t := ⋃ second,
    {u | (u (2 * 3 + second.toNat + 1) : ℝ) = number second u}) (fun u ⟨_, second, same⟩ =>
      mem_iUnion.mpr ⟨second, ?_⟩) (measure_iUnion_null fun second => ?_)
  · unfold Strain.nextDivision at same
    rw [divides] at same
    change _ = _ + ((lower : ℝ) + (upper - lower) * u (2 * 3 + second.toNat + 1)) at same
    refine (eq_div_iff wide.ne').mpr ?_
    split_ifs at same ⊢ <;> linarith
  · refine volume_hits_eq_zero ?_ _ fun u x => ?_
    · refine (Measurable.sub_const ?_ _).div_const _
      split_ifs
      exacts [measurable_const,
        strain.measurable_daughterLength measurable_id stronglyMeasurable_const second]
    · have share : strain.share (Function.update u (2 * 3 + second.toNat + 1) x) =
          strain.share u := by
        simp only [Strain.share, Function.update_of_ne (show 0 ≠ 2 * 3 + second.toNat + 1 by omega)]
      simp only [number, Strain.daughterLength, Strain.part, share]

variable {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℕ → unitInterval} (numbers : Measurable u)
  {parent : Ω → names.Cell} (random : StronglyMeasurable parent)
include numbers random

/-- It is measurable whether one is. -/
theorem measurableSet_isBornDue : MeasurableSet {ω | strain.IsBornDue (u ω) (parent ω)} := by
  refine .inter (.const _) ?_
  change MeasurableSet {ω | ∃ second, strain.daughterLength (u ω) (parent ω) second =
    strain.nextDivision (drawFor (u ω) second 3) (strain.daughterLength (u ω) (parent ω) second)}
  rw [ofPred_exists]
  exact .iUnion fun second => measurableSet_eq_fun
    (strain.measurable_daughterLength numbers random second)
      (strain.measurable_nextDivision numbers random second)

/-- It is measurable whether numbers hit an edge. -/
theorem measurableSet_isHit : MeasurableSet {ω | strain.IsHit (u ω) (parent ω)} := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  have p : StronglyMeasurable fun ω => (parent ω).rest.p := parts.fst.snd.fst
  refine .union (.inter (.const _) ?_) ?_
  · change MeasurableSet {ω | ∃ second, strain.drawnAcross (u ω) (parent ω).rest.p second = 0}
    rw [ofPred_exists]
    refine .iUnion fun second => ?_
    have drawn : Measurable fun ω => strain.drawnAxis (u ω) second :=
      (measurable_tumbleDirection _).comp (measurable_pi_iff.mpr fun _ =>
        (measurable_pi_apply _).comp numbers)
    exact measurableSet_along drawn p
  · have is_open (p : Fin names.properties) (m : ℕ) :
        IsOpen {mark : Mark names | m < countOf (mark.property p)} :=
      isOpen_iff_eventually.mpr fun mark here =>
        (Filter.tendsto_id (x := nhds mark)).mark_kept.mono fun near same => by
          have : near.property = mark.property := congrArg Prod.fst same
          change m < countOf (near.property p)
          rw [this]
          exact here
    change MeasurableSet {ω | ∃ p ∈ strain.shares, ∃ m < countOf ((parent ω).mark.property p),
      (strain.moleculesFor (u ω) p m : ℝ) = strain.biomassShare (u ω) (parent ω)}
    simp only [ofPred_exists, ofPred_and]
    borelize (Mark names)
    refine .iUnion fun p => .inter (.const _) (.iUnion fun m => .inter
      (parts.snd.snd.fst.measurable (is_open p m).measurableSet) (measurableSet_eq_fun
        (measurable_subtype_coe.comp ((measurable_pi_apply
          (2 * (6 + names.species + Nat.pair (strain.partitions.length + p) m) + 0 + 1)).comp
            numbers)) (strain.measurable_biomassShare numbers random)))

end Division

/-! ### Particles that are shed -/

namespace Model

variable (model : Model)

/-- **Almost surely the numbers of a random event are on no edge**, for a given cell. -/
theorem volume_isChanceOnEdge_eq_zero (cell : model.names.Cell) (sort : model.names.Chance) :
    evenly {u | model.IsChanceOnEdge cell sort u} = 0 := by
  cases sort with
  | tumble | react | meet | bind | unbind => exact measure_empty
  | shed m =>
    refine measure_mono_null (t := ⋃ n, {u | shedAcross _ (fun k => u (4 * n + 1 + k))
        cell.pressed.p = 0} ∪ {u | (u (4 * n + 3) : ℝ) = model.room _
          (triedPlace cell.pressed ((model.strain m).radius : ℚ) _ u n)})
      (fun u ⟨n, _, edge⟩ => mem_iUnion.mpr ⟨n, edge⟩)
        (measure_iUnion_null fun n => measure_union_null ?_ ?_)
    · exact volume_along_eq_zero _ cell.pressed.p fun k => 4 * n + 1 + k
    · refine volume_hits_eq_zero ((model.continuous_room _).comp_stronglyMeasurable
        (stronglyMeasurable_shedPlace (rod := fun _ => cell.pressed)
          (u := fun u : ℕ → unitInterval => fun k => u (4 * n + 1 + k)) stronglyMeasurable_const
            stronglyMeasurable_const measurable_const measurable_const _ _
              (measurable_pi_iff.mpr fun k => measurable_pi_apply (4 * n + 1 + k))
                (measurable_pi_apply (4 * n)))).measurable _ fun u x => ?_
      have others (k : ℕ) (other : k ≠ 4 * n + 3) : Function.update u (4 * n + 3) x k = u k :=
        Function.update_of_ne other _ _
      simp only [shedPlace, shedAcross, tumbleDirection, others (4 * n) (by omega),
        others (4 * n + 1 + 0) (by omega), others (4 * n + 1 + 1) (by omega)]

variable {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℕ → unitInterval} (numbers : Measurable u)
  {cell : Ω → model.names.Cell} (random : StronglyMeasurable cell)
include numbers random

/-- It is measurable whether they are. -/
theorem measurableSet_isChanceOnEdge (sort : model.names.Chance) :
    MeasurableSet {ω | model.IsChanceOnEdge (cell ω) sort (u ω)} := by
  cases sort with
  | tumble | react | meet | bind | unbind => exact .const False
  | shed m =>
    have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
    have strains (s) : MeasurableSet {ω | (cell ω).mark.strain = s} :=
      (Mark.continuous_strain.comp_stronglyMeasurable parts.snd.snd.fst).measurable
        (measurableSet_singleton s)
    have number (k : ℕ) : Measurable fun ω => u ω k := (measurable_pi_apply k).comp numbers
    have edge (inPlane : Bool) : MeasurableSet {ω | model.IsShedOnEdge (cell ω).pressed
        ((model.strain m).radius : ℚ) inPlane (u ω)} := by
      simp only [IsShedOnEdge, ofPred_exists, ofPred_and]
      refine .iUnion fun n => .inter (.const _) (.union ?_ ?_)
      · have drawn : Measurable fun ω => tumbleDirection inPlane fun k => u ω (4 * n + 1 + k) :=
          (measurable_tumbleDirection _).comp (measurable_pi_iff.mpr fun k => number _)
        exact measurableSet_along drawn (p := fun ω => (cell ω).pressed.p) parts.fst.snd.fst
      · exact measurableSet_eq_fun (measurable_subtype_coe.comp (number _))
          ((model.continuous_room _).comp_stronglyMeasurable (stronglyMeasurable_shedPlace
            (rod := fun ω => (cell ω).pressed) parts.fst.fst parts.fst.snd.fst
              ((parts.fst.snd.snd.fst.measurable.sub parts.fst.snd.snd.snd.snd.measurable).max
                measurable_const) parts.fst.snd.snd.snd.fst.measurable _ inPlane
                  (measurable_pi_iff.mpr fun k => number _) (number _))).measurable
    have : {ω | model.IsChanceOnEdge (cell ω) (.shed m) (u ω)} =
        ⋃ s, {ω | (cell ω).mark.strain = s} ∩ {ω | model.IsShedOnEdge (cell ω).pressed
          ((model.strain m).radius : ℚ) ((model.strain s).jitter = .xy) (u ω)} := by
      ext ω
      simp [IsChanceOnEdge]
    exact this ▸ .iUnion fun s => (strains s).inter (edge _)

end Model

end MicroSimulator
