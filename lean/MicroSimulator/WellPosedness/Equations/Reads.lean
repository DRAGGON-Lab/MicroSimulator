module

public import MicroSimulator.Document.Meaning.Basic /- scope, growthRate, valueOf -/
public import MicroSimulator.Document.Check.Sound /- holds_of_bound -/
public import MicroSimulator.Document.Check.Valid /- known, growthBound, rates -/
public import Mathlib.Analysis.Real.Pi.Bounds /- 3 < π -/

/-!
# What a cell of a document reads

The check of a document starts from what it takes to be known of a cell: levels are not negative, a
radius is in the range of the strain, a volume is above `6 r³`. `Strain.Reads` says which readings
the check speaks of, those of cells of one strain with one value of each property, between events.
The theorems here prove that what is taken to be known holds of them, and so that the check of a
growth law, a rule, and a rate is right:

* `Strain.Reads.growthRate` for the rate of growth, which may be read by every other rule;
* `Strain.Reads.valueOf` for a rule that does not read how fast the cell gains biomass;
* `Strain.Reads.valueOf_gain` for a rate, which may.

Two things follow for a rate that the check accepts. It is locally Lipschitz,
`locallyLipschitz_valueOf`, and it is not negative where the level that it changes is zero,
`valueOf_nonneg`.
-/

@[expose] public section

namespace MicroSimulator

open Document Monomial Topology

variable {names : Vocabulary} {X : Type*} [PseudoEMetricSpace X]

/-- **The levels of a reading**: of each signal and species, the length at rest, how far the colony
reaches, and the size of each property. No rule reads the biomass of the colony. -/
def levels (reading : names.Reading) (colony : ℝ) : names.Quantity → ℝ
  | .signal k => reading.c k
  | .species s => reading.cell.q s
  | .length => reading.cell.rest.l
  | .biomass => 0
  | .colony => colony
  | .count i => |reading.cell.mark.property i|

/-- **Readings of a strain**, one for each point of `X`: of cells whose levels and radii are in the
range that the check reckons with, in a colony that reaches as far as `colony`. Only events change a
property, so points near each other read cells with the same properties. A cell under a load is
shorter than at rest and grows by the `share` of what it would, and neither happens where cells are
not `pressed`. -/
structure Document.Strain.Reads (strain : Strain names) (range : Range names)
    (reading : X → names.Reading) (colony share : X → ℝ) : Prop where
  /-- a load leaves a cell its radius -/
  radius_eq : ∀ p, (reading p).rod.r = (reading p).cell.rest.r
  /-- a load makes no cell longer -/
  pressed_le : ∀ p, (reading p).rod.l ≤ (reading p).cell.rest.l
  /-- a load neither reverses growth nor speeds it -/
  share_mem : ∀ p, share p ∈ Set.Icc 0 1
  /-- there may be no loads -/
  unpressed : range.pressed = false →
    ∀ p, (reading p).rod.l = (reading p).cell.rest.l ∧ share p = 1
  /-- the cells are of one strain -/
  strain_eq : ∀ p p', (reading p).cell.mark.strain = (reading p').cell.mark.strain
  /-- the cells have one value of each property near a point -/
  property_near : ∀ i p, ∀ᶠ p' in 𝓝 p,
    (reading p').cell.mark.property i = (reading p).cell.mark.property i
  /-- there are finitely many values of a property below any size -/
  property_finite : ∀ i, ∀ K : ℝ,
    {a | ∃ p, |(reading p).cell.mark.property i| ≤ K ∧ (reading p).cell.mark.property i = a}.Finite
  /-- the signals vary continuously -/
  signal_lipschitz : ∀ k, LocallyLipschitz fun p => (reading p).c k
  /-- the species vary continuously -/
  species_lipschitz : ∀ s, LocallyLipschitz fun p => (reading p).cell.q s
  /-- the lengths vary continuously -/
  length_lipschitz : LocallyLipschitz fun p => (reading p).rod.l
  /-- the lengths at rest vary continuously -/
  rest_lipschitz : LocallyLipschitz fun p => (reading p).cell.rest.l
  /-- what a load leaves of growth varies continuously -/
  share_lipschitz : LocallyLipschitz share
  /-- places vary continuously -/
  place_lipschitz : ∀ i, LocallyLipschitz fun p => (reading p).rod.x i
  /-- radii vary continuously -/
  radius_lipschitz : LocallyLipschitz fun p => (reading p).rod.r
  /-- the lengths at which the cells divide vary continuously -/
  divisionLength_lipschitz : LocallyLipschitz fun p => (reading p).cell.mark.divisionLength
  /-- the places where the lineages are attached vary continuously -/
  anchor_lipschitz : ∀ i, LocallyLipschitz fun p => (reading p).cell.mark.anchor i
  /-- no level is negative -/
  levels_nonneg : ∀ p, 0 ≤ levels (reading p) (colony p)
  /-- no cell lies farther out than the colony reaches -/
  place_le : ∀ p i, |(reading p).rod.x i| ≤ colony p
  /-- a length at which a cell divides that has a bound is within the reach of the colony -/
  divisionLength_le : range.holdsLength →
    ∀ p, |(reading p).cell.mark.divisionLength| ≤ colony p
  /-- no lineage is attached farther out than the colony reaches -/
  anchor_le : ∀ p i, |(reading p).cell.mark.anchor i| ≤ colony p
  /-- no cell is thinner than its strain -/
  least_radius : ∀ p, (range.leastRadius : ℝ) ≤ (reading p).rod.r
  /-- no cell is thicker than its strain -/
  greatest_radius : ∀ p, (reading p).rod.r ≤ range.greatestRadius
  /-- no property is below the range of its strain -/
  least_property : ∀ i, ∀ low ∈ range.leastProperty i,
    ∀ p, (low : ℝ) ≤ (reading p).cell.mark.property i
  /-- no property is above the range of its strain -/
  greatest_property : ∀ i, ∀ high ∈ range.greatestProperty i,
    ∀ p, (reading p).cell.mark.property i ≤ high

namespace Document.Strain.Reads

variable {strain : Strain names} {range : Range names} {reading : X → names.Reading}
  {colony share : X → ℝ} (reads : strain.Reads range reading colony share)
  {absent : Option names.Quantity}
include reads

/-- What is known of a level holds. -/
theorem level (v : names.Quantity)
    (lipschitz : LocallyLipschitz fun p => levels (reading p) (colony p) v)
    (gone : ∀ v ∈ absent, ∀ p, levels (reading p) (colony p) v = 0) :
    Holds (fun p => levels (reading p) (colony p)) (Strain.level absent v)
      fun p => levels (reading p) (colony p) v := by
  unfold Strain.level
  split_ifs with is_absent
  · simpa only [gone v is_absent, Rat.cast_zero] using Holds.constant 0
  · refine ⟨lipschitz, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · simpa using fun p => reads.levels_nonneg p v
    · exact fun _ => ⟨1, zero_le_one, fun p _ => by simp [total]⟩
    · exact .of_nonpos fun p => neg_nonpos.mpr (reads.levels_nonneg p v)
    · simp only [List.mem_singleton, forall_eq]
      intro w
      unfold of
      split_ifs <;> simp
    · simpa using ⟨1, one_pos, fun p => (one_mul _).le⟩

/-- What is known of a property holds. -/
theorem property (i : Fin names.properties) :
    Holds (fun p => levels (reading p) (colony p)) (Strain.property range i)
      fun p => (reading p).cell.mark.property i := by
  refine ⟨.of_near fun p => ⟨fun _ => _, .const _, reads.property_near i p⟩,
    reads.least_property i, reads.greatest_property i, fun _ => ⟨1, zero_le_one, fun p _ => ?_⟩,
    fun _ => ⟨1, zero_le_one, fun p _ => ?_⟩, ?_, ?_⟩
  · simpa [Strain.property, total, levels] using le_abs_self _
  · simpa [Strain.property, total, levels] using neg_le_abs _
  · unfold Strain.property
    split_ifs
    · simp only [List.mem_singleton, forall_eq]
      intro w
      unfold of
      split_ifs <;> simp
    · simp
  · unfold Strain.property
    split_ifs with sign
    · obtain ⟨low, low_mem, low_nonneg⟩ := (Option.any_eq_true _ _).mp sign
      have nonneg p : 0 ≤ (reading p).cell.mark.property i :=
        (Rat.cast_nonneg.mpr (of_decide_eq_true low_nonneg)).trans
          (reads.least_property i low low_mem p)
      simpa [levels] using
        ⟨1, one_pos, fun p => ((one_mul _).trans (abs_of_nonneg (nonneg p))).le⟩
    · simp

omit reads in
/-- What is within the reach of the colony grows with it. -/
theorem reach {f : X → ℝ} (lipschitz : LocallyLipschitz f) (within : ∀ p, |f p| ≤ colony p) :
    Holds (fun p => levels (reading p) (colony p)) .reach f :=
  ⟨lipschitz, by simp [Bound.reach], by simp [Bound.reach],
    fun _ => ⟨1, zero_le_one, fun p _ => by
      simpa [Bound.reach, total, levels] using (le_abs_self _).trans (within p)⟩,
    fun _ => ⟨1, zero_le_one, fun p _ => by
      simpa [Bound.reach, total, levels] using (neg_le_abs _).trans (within p)⟩,
    by simp [Bound.reach], by simp [Bound.reach]⟩

omit reads in
/-- What is known of a volume or a surface holds of what is linear in the length. -/
theorem extent {least : ℚ} {f : X → ℝ} (lipschitz : LocallyLipschitz f)
    (above : ∀ p, (least : ℝ) ≤ f p) (f_nonneg : ∀ p, 0 ≤ f p) {a b c : ℝ} (a_nonneg : 0 ≤ a)
    (c_pos : 0 < c) (below : ∀ p, f p ≤ a + b * (reading p).cell.rest.l) {pressed : Bool}
    (floor : pressed = false → ∀ p, c * (reading p).cell.rest.l ≤ f p) :
    Holds (fun p => levels (reading p) (colony p)) (Strain.extent pressed least) f := by
  refine ⟨lipschitz, by simpa [Strain.extent] using above, by simp [Strain.extent], ?_, ?_, ?_, ?_⟩
  · refine fun _ => ⟨max a b, le_max_of_le_left a_nonneg, fun p _ => (below p).trans ?_⟩
    have l_nonneg := (reading p).cell.rest.l_nonneg
    simp only [Strain.extent, total, List.map_cons, value_zero, value_of, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) l_nonneg)
  · exact .of_nonpos fun p => neg_nonpos.mpr (f_nonneg p)
  · cases pressed with
    | true => simp [Strain.extent]
    | false =>
      simp only [Strain.extent, Bool.false_eq_true, ite_false, List.mem_singleton, forall_eq]
      intro w
      unfold of
      split_ifs <;> simp
  · cases pressed with
    | true => simp [Strain.extent]
    | false => simpa [Strain.extent] using ⟨c, c_pos, floor rfl⟩

/-- **What the check takes to be known of a cell holds**, where the rate of growth is as known. -/
theorem known (gone : ∀ v ∈ absent, ∀ p, levels (reading p) (colony p) v = 0)
    {growth : Option names.Bound} {rate gain : X → ℝ}
    (grows : ∀ x ∈ growth,
      Holds (fun p => levels (reading p) (colony p)) x rate) :
    (range.known absent growth).Holds (fun p => levels (reading p) (colony p))
      fun p => scope (reading p) (rate p) (gain p) := by
  have radius_pos : (0 : ℝ) < range.leastRadius := Rat.cast_pos.mpr range.leastRadius_pos
  have pi_gt := Real.pi_gt_three
  have length := reads.length_lipschitz
  have square : LocallyLipschitz fun p => ((reading p).rod.r, (reading p).rod.l) :=
    reads.radius_lipschitz.prodMk length
  have square_rest : LocallyLipschitz fun p => ((reading p).rod.r, (reading p).cell.rest.l) :=
    reads.radius_lipschitz.prodMk reads.rest_lipschitz
  have place (i : Fin 3) := reach (reading := reading) (reads.place_lipschitz i)
    fun p => reads.place_le p i
  refine ⟨fun k => reads.level (.signal k) (reads.signal_lipschitz k) gone,
    fun s => reads.level (.species s) (reads.species_lipschitz s) gone,
    reads.property, fun terminal x x_mem => ?_, reads.property_near, reads.property_finite,
    fun p p' => congrArg (fun s : Fin names.strains => ((s : ℕ) : ℝ)) (reads.strain_eq p p')⟩
  · cases terminal with
    | x => exact Option.some.inj x_mem ▸ place 0
    | y => exact Option.some.inj x_mem ▸ place 1
    | z => exact Option.some.inj x_mem ▸ place 2
    | length =>
      have whole := reads.level (absent := none) .length reads.rest_lipschitz (by simp)
      exact Option.some.inj x_mem ▸ whole.under reads.levels_nonneg reads.length_lipschitz
        (fun p => .inl ⟨(reading p).rod.l_nonneg, reads.pressed_le p⟩)
        fun none p => (reads.unpressed none p).1
    | radius =>
      refine Option.some.inj x_mem ▸ ⟨reads.radius_lipschitz, ?_, ?_,
        .of_le _ reads.greatest_radius,
        .of_nonpos fun p => neg_nonpos.mpr (reading p).rod.r_pos.le, by simp, by simp⟩
      · simpa [scope] using reads.least_radius
      · simpa [scope] using reads.greatest_radius
    | growthRate => exact grows x x_mem
    | strain =>
      have most p : (((reading p).cell.mark.strain : ℕ) : ℝ) ≤ names.strains :=
        Nat.cast_le.mpr (reading p).cell.mark.strain.isLt.le
      refine Option.some.inj x_mem ▸ ⟨.of_near fun p => ⟨fun _ => _, .const _, .of_forall fun p' =>
          congrArg (fun s : Fin names.strains => ((s : ℕ) : ℝ)) (reads.strain_eq p' p)⟩,
        ?_, ?_, .of_le _ most, .of_nonpos fun p => neg_nonpos.mpr (Nat.cast_nonneg _), by simp,
        by simp⟩
      · intro a a_mem p
        obtain rfl := Option.some.inj a_mem
        exact (Rat.cast_zero (α := ℝ)).trans_le (Nat.cast_nonneg _)
      · intro a a_mem p
        obtain rfl := Option.some.inj a_mem
        exact (most p).trans_eq (Rat.cast_natCast _).symm
    | volume =>
      refine Option.some.inj x_mem ▸ ?_
      simp only [scope, Rod.B, ← reads.radius_eq]
      refine extent
        (a := Real.pi * range.greatestRadius ^ 2 * (2 * |(range.greatestRadius : ℝ)|))
        (b := Real.pi * range.greatestRadius ^ 2) (c := Real.pi * range.leastRadius ^ 2)
        (LocallyLipschitz.contDiffAt_comp
          (φ := fun a : ℝ × ℝ => Real.pi * a.1 ^ 2 * (a.2 + 2 * a.1)) square_rest
          fun _ => by fun_prop) (fun p => ?_) (fun p => ?_) (by positivity) (by positivity)
        (fun p => ?_) (fun _ p => ?_)
      all_goals
        have low := reads.least_radius p
        have high := reads.greatest_radius p
        have l_nonneg := (reading p).cell.rest.l_nonneg
        have r_pos := (reading p).rod.r_pos
      · have cube := pow_le_pow_left₀ radius_pos.le low 3
        have cube_pos := pow_pos r_pos 3
        have more : 0 ≤ Real.pi * (reading p).rod.r ^ 2 * (reading p).cell.rest.l := by
          positivity
        push_cast
        nlinarith
      · positivity
      · rw [abs_of_nonneg (r_pos.le.trans high)]
        calc Real.pi * (reading p).rod.r ^ 2 * ((reading p).cell.rest.l + 2 * (reading p).rod.r)
            ≤ Real.pi * range.greatestRadius ^ 2 *
                ((reading p).cell.rest.l + 2 * range.greatestRadius) := by gcongr
          _ = _ := by ring
      · gcongr
        linarith
    | surfaceArea =>
      refine Option.some.inj x_mem ▸ ?_
      refine extent
        (a := 2 * Real.pi * |(range.greatestRadius : ℝ)| * (2 * |(range.greatestRadius : ℝ)|))
        (b := 2 * Real.pi * |(range.greatestRadius : ℝ)|) (c := 2 * Real.pi * range.leastRadius)
        (LocallyLipschitz.contDiffAt_comp
          (φ := fun a : ℝ × ℝ => 2 * Real.pi * a.1 * (a.2 + 2 * a.1)) square
          fun _ => by fun_prop) (fun p => ?_) (fun p => ?_) (by positivity) (by positivity)
        (fun p => ?_) (fun none p => ?_)
      all_goals
        have shorter := reads.pressed_le p
        have low := reads.least_radius p
        have high := reads.greatest_radius p
        have l_nonneg := (reading p).rod.l_nonneg
        have r_pos := (reading p).rod.r_pos
        dsimp only
      · have square := pow_le_pow_left₀ radius_pos.le low 2
        have square_pos := pow_pos r_pos 2
        have more : 0 ≤ Real.pi * (reading p).rod.r * (reading p).rod.l := by positivity
        push_cast
        nlinarith
      · positivity
      · have high_nonneg := r_pos.le.trans high
        rw [abs_of_nonneg high_nonneg]
        calc 2 * Real.pi * (reading p).rod.r * ((reading p).rod.l + 2 * (reading p).rod.r)
            ≤ 2 * Real.pi * range.greatestRadius *
                ((reading p).cell.rest.l + 2 * range.greatestRadius) := by gcongr
          _ = _ := by ring
      · rw [← (reads.unpressed none p).1]
        gcongr
        linarith
    | volumeChangeRate => simp [Range.known] at x_mem
    | anchor i =>
      exact Option.some.inj x_mem ▸ reach (reads.anchor_lipschitz i) (reads.anchor_le · i)
    | divisionLength =>
      simp only [Range.known] at x_mem
      split_ifs at x_mem with bounded
      · exact Option.some.inj x_mem ▸
          reach reads.divisionLength_lipschitz (reads.divisionLength_le bounded)
      · simp at x_mem

omit [PseudoEMetricSpace X] reads in
/-- Growth takes no cell for one of negative length. -/
theorem _root_.MicroSimulator.Document.Strain.lengthSeen_nonneg {l : ℝ} (l_nonneg : 0 ≤ l) :
    0 ≤ strain.lengthSeen l := by
  unfold Strain.lengthSeen
  cases strain.lengthCap with
  | none => exact l_nonneg
  | some cap => exact le_min l_nonneg (NNRat.cast_nonneg cap)

/-- **What the check takes to be known of what growth reads holds.** -/
theorem growthKnown (gone : ∀ v ∈ absent, ∀ p, levels (reading p) (colony p) v = 0) :
    (strain.growthKnown range absent).Holds (fun p => levels (reading p) (colony p))
      fun p => strain.growthScope (reading p) := by
  have whole := reads.known gone (growth := none) (rate := fun _ => 0) (gain := fun _ => 0)
    (by simp)
  unfold Strain.growthKnown
  cases capped : strain.lengthCap with
  | none =>
    refine { whole with cell := fun terminal x x_mem => ?_ }
    cases terminal
    case length | surfaceArea =>
      simpa [Strain.growthScope, Strain.lengthSeen, capped, scope, Rod.L] using whole.cell _ x x_mem
    all_goals exact whole.cell _ x x_mem
  | some cap =>
    have seen_nonneg p := strain.lengthSeen_nonneg (reading p).rod.l_nonneg
    have seen_le p : strain.lengthSeen (reading p).rod.l ≤ (cap : ℝ) := by
      simp only [Strain.lengthSeen, capped, Option.elim]
      exact min_le_right _ _
    have seen : LocallyLipschitz fun p => strain.lengthSeen (reading p).rod.l := by
      simp only [Strain.lengthSeen, capped, Option.elim]
      exact reads.length_lipschitz.min (.const _)
    have radius_pos : (0 : ℝ) < range.leastRadius := Rat.cast_pos.mpr range.leastRadius_pos
    refine { whole with cell := fun terminal x x_mem => ?_ }
    cases terminal
    case length =>
      refine Option.some.inj x_mem ▸ ⟨seen, by simpa [Strain.growthScope] using seen_nonneg,
        by simp,
        .of_le _ seen_le, .of_nonpos fun p => neg_nonpos.mpr (seen_nonneg p), by simp, by simp⟩
    case surfaceArea =>
      have area_nonneg p : 0 ≤ 2 * Real.pi * (reading p).rod.r *
          (strain.lengthSeen (reading p).rod.l + 2 * (reading p).rod.r) := by
        have := seen_nonneg p
        have := (reading p).rod.r_pos
        positivity
      refine Option.some.inj x_mem ▸ ⟨?_, ?_, by simp,
        .of_le (2 * Real.pi * range.greatestRadius * (cap + 2 * range.greatestRadius)) fun p => ?_,
        .of_nonpos fun p => neg_nonpos.mpr (area_nonneg p), by simp, by simp⟩
      · exact LocallyLipschitz.contDiffAt_comp
          (φ := fun a : ℝ × ℝ => 2 * Real.pi * a.1 * (a.2 + 2 * a.1))
          (reads.radius_lipschitz.prodMk seen) fun _ => by fun_prop
      · intro a a_mem p
        obtain rfl := Option.some.inj a_mem
        have low := reads.least_radius p
        have r_pos := (reading p).rod.r_pos
        have square := pow_le_pow_left₀ radius_pos.le low 2
        have square_pos := pow_pos r_pos 2
        have pi_gt := Real.pi_gt_three
        have more : 0 ≤ Real.pi * (reading p).rod.r * strain.lengthSeen (reading p).rod.l := by
          have := seen_nonneg p
          positivity
        simp only [Strain.growthScope]
        push_cast
        nlinarith
      · have high := reads.greatest_radius p
        have := seen_nonneg p
        have := seen_le p
        have r_pos := (reading p).rod.r_pos
        have high_pos := r_pos.trans_le high
        simp only [Strain.growthScope]
        gcongr
    case x => exact whole.cell .x x x_mem
    case y => exact whole.cell .y x x_mem
    case z => exact whole.cell .z x x_mem
    case radius => exact whole.cell .radius x x_mem
    case growthRate => exact whole.cell .growthRate x x_mem
    case strain => exact whole.cell .strain x x_mem
    case volume => exact whole.cell .volume x x_mem
    case volumeChangeRate => exact whole.cell .volumeChangeRate x x_mem
    case divisionLength => exact whole.cell .divisionLength x x_mem
    case anchor i => exact whole.cell (.anchor i) x x_mem

/-- **The rate of growth** is as the check says. -/
theorem growthRate (gone : ∀ v ∈ absent, ∀ p, levels (reading p) (colony p) v = 0)
    {x : names.Bound}
    (bounded : strain.growthBound range absent = some x) :
    Holds (fun p => levels (reading p) (colony p)) x
      fun p => strain.growthRate (reading p) := by
  unfold Strain.growthBound at bounded
  unfold Strain.growthRate
  cases growth : strain.growth with
  | none =>
    rw [growth] at bounded
    obtain rfl := Option.some.inj bounded
    simpa using Holds.constant 0
  | some rule =>
    rw [growth] at bounded
    exact Expression.holds_of_bound reads.levels_nonneg (reads.growthKnown gone) bounded

/-- **A rule** that does not read how fast the cell gains biomass is as the check says. -/
theorem valueOf (gone : ∀ v ∈ absent, ∀ p, levels (reading p) (colony p) v = 0) (gain : X → ℝ)
    {rule : Rule names} {x : names.Bound}
    (bounded : rule.bound (strain.rules range absent) = some x) :
    Holds (fun p => levels (reading p) (colony p)) x
      fun p => strain.valueOf (reading p) (gain p) (some rule) :=
  Expression.holds_of_bound reads.levels_nonneg
    (reads.known gone fun _ mem => reads.growthRate gone mem) bounded

/-- **A rate**, which may read how fast a cell gains biomass under its load, is as the check
says. -/
theorem valueOf_gain (gone : ∀ v ∈ absent, ∀ p, levels (reading p) (colony p) v = 0)
    {rule : Rule names} {x : names.Bound}
    (bounded : rule.bound (strain.rates range absent) = some x) :
    Holds (fun p => levels (reading p) (colony p)) x fun p =>
      strain.valueOf (reading p) (strain.growthRate (reading p) * share p * (reading p).cell.rest.B)
        (some rule) := by
  refine Expression.holds_of_bound reads.levels_nonneg ?_ bounded
  have rules := reads.known gone (rate := fun p => strain.growthRate (reading p))
    (gain := fun p => strain.growthRate (reading p) * share p * (reading p).cell.rest.B)
    fun _ mem => reads.growthRate gone mem
  refine { rules with cell := fun terminal x x_mem => ?_ }
  cases terminal with
  | volumeChangeRate =>
    obtain ⟨growth, growth_mem, rfl⟩ := Option.map_eq_some_iff.mp x_mem
    have rate := reads.growthRate gone growth_mem
    have volume := rules.cell .volume _ rfl
    refine ((rate.mul reads.levels_nonneg volume.tidy).tidy).under reads.levels_nonneg
      (LocallyLipschitz.contDiffAt_comp (φ := fun a : ℝ × ℝ × ℝ => a.1 * a.2.1 * a.2.2)
        (rate.lipschitz.prodMk (reads.share_lipschitz.prodMk volume.lipschitz))
        fun _ => by fun_prop) (fun p => ?_) fun none p => ?_
    · obtain ⟨nonneg, le_one⟩ := reads.share_mem p
      have B_nonneg : 0 ≤ (reading p).cell.rest.B := by
        have r_pos := (reading p).cell.rest.r_pos
        have l_nonneg := (reading p).cell.rest.l_nonneg
        unfold Rod.B
        positivity
      change 0 ≤ strain.growthRate (reading p) * share p * (reading p).cell.rest.B ∧
        strain.growthRate (reading p) * share p * (reading p).cell.rest.B ≤
          strain.growthRate (reading p) * (reading p).cell.rest.B ∨
        strain.growthRate (reading p) * (reading p).cell.rest.B ≤
          strain.growthRate (reading p) * share p * (reading p).cell.rest.B ∧
        strain.growthRate (reading p) * share p * (reading p).cell.rest.B ≤ 0
      rw [mul_right_comm]
      rcases le_total 0 (strain.growthRate (reading p)) with sign | sign
      · have whole := mul_nonneg sign B_nonneg
        exact .inl ⟨mul_nonneg whole nonneg, mul_le_of_le_one_right whole le_one⟩
      · have whole := mul_nonpos_of_nonpos_of_nonneg sign B_nonneg
        exact .inr ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg whole nonneg⟩
    · change strain.growthRate (reading p) * share p * _ = _
      rw [(reads.unpressed none p).2, mul_one]
      rfl
  | _ => exact rules.cell _ x x_mem

/-- **A rate that the check accepts makes no level negative**: it is not negative where the level
is zero. -/
theorem valueOf_nonneg {v : names.Quantity} (gone : ∀ p, levels (reading p) (colony p) v = 0)
    {rule : Option (Rule names)} (keeps : strain.keepsNonneg range rule v) (p : X) :
    0 ≤ strain.valueOf (reading p)
      (strain.growthRate (reading p) * share p * (reading p).cell.rest.B) rule := by
  rcases rule with _ | rule
  · exact le_rfl
  have meets := (Bool.and_eq_true_iff.mp keeps).2
  obtain ⟨x, bounded, sign⟩ := (Option.any_eq_true _ _).mp meets
  exact (reads.valueOf_gain (absent := some v) (by simpa using gone) bounded).nonneg sign p

/-- **A rate that the check accepts is locally Lipschitz** in all that varies between events. -/
theorem locallyLipschitz_valueOf {v : names.Quantity} {rule : Option (Rule names)}
    (keeps : strain.keepsNonneg range rule v) :
    LocallyLipschitz fun p => strain.valueOf (reading p)
      (strain.growthRate (reading p) * share p * (reading p).cell.rest.B) rule := by
  rcases rule with _ | rule
  · exact .const 0
  have meets := (Bool.and_eq_true_iff.mp keeps).1
  obtain ⟨x, bounded, _⟩ := (Option.any_eq_true _ _).mp meets
  exact (reads.valueOf_gain (absent := none) (by simp) bounded).lipschitz

end Document.Strain.Reads

end MicroSimulator
