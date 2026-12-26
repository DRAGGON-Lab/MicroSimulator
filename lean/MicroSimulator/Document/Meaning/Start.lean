module

public import MicroSimulator.Document.Meaning.Counts /- Range.Holds -/
public import MicroSimulator.Document.Meaning.Basic /- Model.State, Mark -/
public import MicroSimulator.Document.Check.Valid /- Model.isSound, rangeOf -/
public import Mathlib.MeasureTheory.Function.LpOrder /- order of L² -/

/-!
# Where a model starts

A document states founders, and some of what they are is drawn: the level of a species, the value of
a property, the length at which a founder divides. `Model.founding` is the state in which a model
starts, for given draws.

A theorem about one state would be too little, since a program may stop a run, change the colony,
and go on. `Model.IsStart` says which states a model may start from, and `Model.starts` is the set
of them: nothing in them is negative, the radii and properties are in the range that the check of
the document reckons with, and no cell has a name that another cell's daughters will be given.
`isStart_founding` proves that the founders of a sound document are such a state, whatever is
drawn.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MicroSimulator

open Document

namespace Model

variable (model : Model)

/-- **States that a model may start from.** -/
structure IsStart (state : model.State) : Prop where
  /-- no cell is thinner than its strain -/
  least_radius : ∀ i,
    ((model.rangeOf (state.cell i).mark.strain).leastRadius : ℝ) ≤ (state.cell i).rest.r
  /-- no cell is thicker than its strain -/
  greatest_radius : ∀ i,
    (state.cell i).rest.r ≤ ((model.rangeOf (state.cell i).mark.strain).greatestRadius : ℝ)
  /-- no cell is shorter than its compression allows -/
  pressed : ∀ i, (state.cell i).IsPressed
  /-- every cell has its length at rest where nothing pushes -/
  unpressed : model.mechanics.enabled = false → ∀ i, (state.cell i).C = 0
  /-- no level of a species is negative -/
  species_nonneg : ∀ i s, 0 ≤ (state.cell i).q s
  /-- the properties of a cell are in the range of its strain -/
  properties : ∀ i, (model.rangeOf (state.cell i).mark.strain).Holds
    (model.strain (state.cell i).mark.strain) (state.cell i).mark.property
  /-- no pole has more links than it has sites -/
  links_le : ∀ i up, (state.cell i).mark.links up ≤ model.environment.adhesion.sites
  /-- no concentration is negative -/
  c_nonneg : ∀ k, 0 ≤ state.c k
  /-- each signal has a greatest concentration -/
  c_bounded : ∀ k, state.c k ∈ boundedFields model.device.volume
  /-- every cell waits for its next event from the start -/
  waited_eq : ∀ i, (state.cell i).waited = 0
  /-- no cell descends from another -/
  apart : ∀ i j : state.alive, ∀ k rest, (j : Name) ≠ (i : Name) ++ k :: rest

/-- **The starts of a model.** -/
def starts : Set model.State :=
  {state | model.IsStart state}

/-! ### Founders -/

/-- The founders of every strain, in the order of the document. -/
def founders : List (Fin model.names.strains × Founder model.names) :=
  (List.finRange _).flatMap fun strain =>
    (model.strain strain).founders.map fun founder => (strain, founder)

/-- **The rod of a founder.** Over a floor it is raised until it clears the floor. -/
noncomputable def founderRod (strain : Strain model.names) (founder : Founder model.names) : Rod :=
  let rod : Rod :=
    { x := WithLp.toLp 2 fun i => (founder.position i : ℝ)
      p := EuclideanSpace.single 0 1
      l := ((founder.length : ℚ) : ℝ)
      r := ((founder.radius.getD strain.radius : ℚ) : ℝ)
      unit_p := by simp
      l_nonneg := by exact_mod_cast founder.length.2
      r_pos := Rat.cast_pos.mpr (founder.radius.getD strain.radius).2 }
  let turned := rod.towards (WithLp.toLp 2 fun i => (founder.direction i : ℝ))
  model.raised turned

/-- A founder has the radius that it or its strain states. -/
theorem r_founderRod (strain : Strain model.names) (founder : Founder model.names) :
    (model.founderRod strain founder).r = ((founder.radius.getD strain.radius : ℚ) : ℝ) :=
  (model.r_raised _).trans rfl

/-- **The place at which a rod is attached**, for the number `u`: evenly from one of its tips to the
other. -/
noncomputable def attachment (rod : Rod) (u : unitInterval) : ℝ³ :=
  rod.x + ((u - 1 / 2 : ℝ) * rod.L) • rod.p

/-- **A founder**, with the numbers `u` drawn for it. -/
noncomputable def founderCell (strain : Fin model.names.strains) (founder : Founder model.names)
    (u : ℕ → unitInterval) :
    model.names.Cell :=
  model.foundedCell strain founder (model.founderRod (model.strain strain) founder)
    (if founder.fixed then attachment (model.founderRod (model.strain strain) founder)
      (u (2 * model.names.species + 1)) else 0) u

/-- The number of a founder is the first of its name. -/
theorem head_lt {n : ℕ} {name : Name} (alive : name ∈ (Finset.range n).image fun i => [i]) :
    name.headI < n := by
  obtain ⟨i, i_mem, rfl⟩ := Finset.mem_image.mp alive
  exact Finset.mem_range.mp i_mem

open Classical in
/-- **A signal that stands at given concentrations.** In a region without end, where that may be an
infinite amount, there is none. -/
noncomputable def fieldOf (device : Device ℕ) (level : ℝ³ → ℝ) : Lp ℝ 2 device.volume :=
  if finite : MemLp level 2 device.volume then finite.toLp else 0

/-- A signal that stands at concentrations that are not negative is not negative. -/
theorem fieldOf_nonneg (device : Device ℕ) {level : ℝ³ → ℝ} (level_nonneg : ∀ x, 0 ≤ level x) :
    0 ≤ fieldOf device level := by
  unfold fieldOf
  split_ifs with finite
  · rw [← Lp.coeFn_nonneg]
    filter_upwards [finite.coeFn_toLp] with x eq
    rw [eq]
    exact level_nonneg x
  · exact le_rfl

/-- A signal that stands at concentrations below a bound is bounded. -/
theorem fieldOf_mem (device : Device ℕ) {level : ℝ³ → ℝ} {B : ℝ} (level_le : ∀ x, |level x| ≤ B) :
    fieldOf device level ∈ boundedFields device.volume := by
  unfold fieldOf
  split_ifs with finite
  · exact ⟨B, finite.coeFn_toLp.mono fun x eq => (congrArg abs eq).le.trans (level_le x)⟩
  · exact zero_mem _

/-- **Where a signal stands at the start**: at the concentration of the medium in the fluid, and at
that of each reservoir where the reservoir is taken to be. -/
noncomputable def startLevel (k : Fin model.names.signals) (x : ℝ³) : ℝ :=
  if ∃ j ∈ model.openTanks, model.mouth j = x then
    ((model.openTanks.filter (model.mouth · = x)).sup fun j =>
      (model.tankOf j).elim 0 fun tank => (tank.initial k : ℝ≥0) : ℝ≥0)
  else ((model.environment.media k).initial : ℚ)

/-- It is nowhere negative. -/
theorem startLevel_nonneg (k : Fin model.names.signals) (x : ℝ³) : 0 ≤ model.startLevel k x := by
  unfold startLevel
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact_mod_cast (model.environment.media k).initial.2

/-- It is nowhere above some number. -/
theorem exists_abs_startLevel_le (k : Fin model.names.signals) :
    ∃ B : ℝ, ∀ x, |model.startLevel k x| ≤ B := by
  set initial : ℕ → ℝ≥0 := fun j => (model.tankOf j).elim 0 fun tank => (tank.initial k : ℝ≥0)
  refine ⟨max (model.openTanks.sup initial : ℝ≥0) ((model.environment.media k).initial : ℚ),
    fun x => ?_⟩
  rw [abs_of_nonneg (model.startLevel_nonneg k x)]
  unfold startLevel
  split_ifs
  · exact (NNReal.coe_le_coe.mpr (Finset.sup_mono (Finset.filter_subset _ _))).trans
      (le_max_left _ _)
  · exact le_max_right _ _

/-- **The state in which a model starts**, for the numbers `u n` drawn for founder `n`, whose name
is `[n]`. -/
noncomputable def founding (u : ℕ → ℕ → unitInterval) : model.State where
  t := 0
  alive := (Finset.range model.founders.length).image fun n => [n]
  cell i :=
    let founder := model.founders[(i : Name).headI]'(head_lt i.2)
    model.founderCell founder.1 founder.2 (u (i : Name).headI)
  c k := fieldOf model.device (model.startLevel k)

/-! ### Founders are a start -/

/-- The least of a list is below each of it. -/
private theorem foldl_min_le (list : List ℚ) (a : ℚ) :
    list.foldl min a ≤ a ∧ ∀ b ∈ list, list.foldl min a ≤ b := by
  induction list generalizing a with
  | nil => simp
  | cons c list step =>
    obtain ⟨first, rest⟩ := step (min a c)
    refine ⟨first.trans (min_le_left _ _), fun b b_mem => ?_⟩
    rcases List.mem_cons.mp b_mem with rfl | b_mem
    · exact first.trans (min_le_right _ _)
    · exact rest b b_mem

/-- The greatest of a list is above each of it. -/
private theorem le_foldl_max (list : List ℚ) (a : ℚ) :
    a ≤ list.foldl max a ∧ ∀ b ∈ list, b ≤ list.foldl max a := by
  induction list generalizing a with
  | nil => simp
  | cons c list step =>
    obtain ⟨first, rest⟩ := step (max a c)
    refine ⟨(le_max_left _ _).trans first, fun b b_mem => ?_⟩
    rcases List.mem_cons.mp b_mem with rfl | b_mem
    · exact (le_max_right _ _).trans first
    · exact rest b b_mem

/-- Where a list of bounds has a least, each of them is a number and is above it. -/
private theorem foldl_least_le (list : List (Option ℚ)) (a : Option ℚ) {low : ℚ}
    (least : list.foldl (fun a b => a.bind fun a => b.map (min a)) a = some low) :
    (∃ v, a = some v ∧ low ≤ v) ∧ ∀ b ∈ list, ∃ v, b = some v ∧ low ≤ v := by
  induction list generalizing a with
  | nil => exact ⟨⟨low, least, le_rfl⟩, by simp⟩
  | cons c list step =>
    obtain ⟨⟨v, v_eq, low_le⟩, rest⟩ := step _ least
    rcases a with _ | a
    · simp at v_eq
    rcases c with _ | c
    · simp at v_eq
    obtain rfl : min a c = v := Option.some.inj v_eq
    refine ⟨⟨a, rfl, low_le.trans (min_le_left _ _)⟩, fun b b_mem => ?_⟩
    rcases List.mem_cons.mp b_mem with rfl | b_mem
    · exact ⟨c, rfl, low_le.trans (min_le_right _ _)⟩
    · exact rest b b_mem

/-- Where a list of bounds has a greatest, each of them is a number and is below it. -/
private theorem le_foldl_greatest (list : List (Option ℚ)) (a : Option ℚ) {high : ℚ}
    (greatest : list.foldl (fun a b => a.bind fun a => b.map (max a)) a = some high) :
    (∃ v, a = some v ∧ v ≤ high) ∧ ∀ b ∈ list, ∃ v, b = some v ∧ v ≤ high := by
  induction list generalizing a with
  | nil => exact ⟨⟨high, greatest, le_rfl⟩, by simp⟩
  | cons c list step =>
    obtain ⟨⟨v, v_eq, le_high⟩, rest⟩ := step _ greatest
    rcases a with _ | a
    · simp at v_eq
    rcases c with _ | c
    · simp at v_eq
    obtain rfl : max a c = v := Option.some.inj v_eq
    refine ⟨⟨a, rfl, (le_max_left _ _).trans le_high⟩, fun b b_mem => ?_⟩
    rcases List.mem_cons.mp b_mem with rfl | b_mem
    · exact ⟨c, rfl, (le_max_right _ _).trans le_high⟩
    · exact rest b b_mem

variable {model}

/-- A founder of the document is a founder of its strain. -/
theorem mem_founders {strain : Fin model.names.strains} {founder : Founder model.names}
    (mem : (strain, founder) ∈ model.founders) : founder ∈ (model.strain strain).founders := by
  simp only [founders, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at mem
  obtain ⟨_, _, _, founder_mem, rfl, rfl⟩ := mem
  exact founder_mem

/-- A sound strain draws no negative level. -/
theorem initialSpecies_nonneg (sound : model.isSound) (strain : Fin model.names.strains)
    (s : Fin model.names.species) :
    Strain.hasNonneg ((model.strain strain).initialSpecies s) :=
  (Strain.facts ((facts sound).strain strain)).initialSpecies s

/-- The founders of a strain are in its range. -/
theorem founded_within (sound : model.isSound) (s : Fin model.names.strains) :
    ((model.strain s).founded model.mechanics.enabled model.counts).IsWithin (model.rangeOf s) := by
  have lineal := (facts sound).lineal
  simp only [isLineal, Bool.and_eq_true, decide_eq_true_eq] at lineal
  exact .of_within (lineal.1.1.1 s)

/-- What a cell that a strain founds has of a property is at most the greatest of the founders,
rounded up where it counts molecules. -/
private theorem property_le (strain : Fin model.names.strains) {founder : Founder model.names}
    (mem : founder ∈ (model.strain strain).founds) (rod : Rod) (anchor : ℝ³)
    (u : ℕ → unitInterval)
    {p : Fin model.names.properties} {most : ℚ}
    (greatest : (model.strain strain).mostFounded model.counts p = some most) :
    (model.foundedCell strain founder rod anchor u).mark.property p ≤ (⌈most⌉₊ : ℕ) ∧
      (p ∉ (model.strain strain).shares →
        (model.foundedCell strain founder rod anchor u).mark.property p ≤ most) := by
  unfold Strain.mostFounded at greatest
  split_ifs at greatest with counted
  have uncounted : ¬ (model.strain strain).counts p := fun own =>
    counted (decide_eq_true ⟨strain, own⟩)
  obtain ⟨v, v_eq, le_most⟩ := (le_foldl_greatest _ _ greatest).2 _ (List.mem_map_of_mem mem)
  have drawn := (Distribution.sample_le_greatest v_eq (u (2 * p + 2))).trans
    (Rat.cast_le.mpr le_most)
  have rounded : (most : ℝ) ≤ (⌈most⌉₊ : ℕ) := by exact_mod_cast Nat.le_ceil most
  change (if p ∈ (model.strain strain).shares ∨ (model.strain strain).counts p then _ else _) ≤
    _ ∧ (_ → (if p ∈ (model.strain strain).shares ∨ (model.strain strain).counts p then _
      else _) ≤ _)
  simp only [or_iff_left uncounted]
  split_ifs with shared
  · exact ⟨by exact_mod_cast countOf_le (drawn.trans rounded), fun none => absurd shared none⟩
  · exact ⟨drawn.trans rounded, fun _ => drawn⟩

/-- **The properties of a cell that a sound strain founds** are in the range of the strain. -/
theorem holds_foundedCell (sound : model.isSound) (strain : Fin model.names.strains)
    {founder : Founder model.names} (mem : founder ∈ (model.strain strain).founds) (rod : Rod)
    (anchor : ℝ³) (u : ℕ → unitInterval) :
    (model.rangeOf strain).Holds (model.strain strain)
      (model.foundedCell strain founder rod anchor u).mark.property := by
  have at_most {p} {most} := property_le (most := most) (p := p) _ mem rod anchor u
  have within := founded_within sound strain
  refine .of_most (model.greatestProperty_rangeOf _) (fun p low least => ?_)
    (fun p high most => ?_) fun p high most shared => ?_
  · obtain ⟨own, own_eq, low_own⟩ := exists_of_isAtLeast (within.leastProperty p) least
    obtain ⟨v, v_eq, own_le⟩ := (foldl_least_le _ _ own_eq).2 _ (List.mem_map_of_mem mem)
    change (low : ℝ) ≤ if p ∈ _ ∨ _ then _ else _
    split_ifs
    · exact (Rat.cast_nonpos.mpr (Range.leastProperty_nonpos _ p low least)).trans
        (Nat.cast_nonneg _)
    · exact (Rat.cast_le.mpr (low_own.trans own_le)).trans (Distribution.least_le_sample v_eq _)
  · obtain ⟨own, own_eq, own_le⟩ := exists_of_isAtMost (within.most p) most
    exact (at_most own_eq).1.trans (by exact_mod_cast Nat.ceil_mono own_le)
  · obtain ⟨own, own_eq, own_le⟩ := exists_of_isAtMost (within.most p) most
    exact ((at_most own_eq).2 shared).trans (Rat.cast_le.mpr own_le)

/-- **A cell that a sound strain founds** has no negative level. -/
theorem foundedCell_nonneg (sound : model.isSound) (strain : Fin model.names.strains)
    (founder : Founder model.names) (rod : Rod) (anchor : ℝ³) (u : ℕ → unitInterval)
    (s : Fin model.names.species) :
    0 ≤ (model.foundedCell strain founder rod anchor u).q s := by
  change 0 ≤ (Strain.founderSpecies _ _ s).sample _
  unfold Strain.founderSpecies
  split
  · next level _ =>
    change (0 : ℝ) ≤ ((level : ℚ) : ℝ)
    exact_mod_cast level.2
  · have drawn := initialSpecies_nonneg sound strain s
    rcases stated : (model.strain strain).initialSpecies s with _ | distribution
    · simp [Distribution.sample, Spread.sample]
    · rw [stated] at drawn
      simp only [Strain.hasNonneg, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at drawn
      obtain ⟨low, least, low_nonneg⟩ := drawn
      exact (Rat.cast_nonneg.mpr low_nonneg).trans (Distribution.least_le_sample least _)

/-- **What cells shed is matrix**: its line sheds nothing, multiplies no species, and adds to no
pool. -/
theorem matrix_of_shedding (sound : model.isSound) {s m : Fin model.names.strains}
    (sheds : ((model.strain s).shedding m).isSome) :
    model.isMatrix m := by
  have matrix := (facts sound).matrix
  simp only [holdsMatrix, Bool.and_eq_true, decide_eq_true_eq] at matrix
  exact matrix.2 s m sheds

/-- The strains of a line are all said to shed, or none is. -/
theorem sheds_of_becomes (sound : model.isSound) {s other : Fin model.names.strains}
    (becomes : model.becomes s other) : model.sheds s = model.sheds other := by
  have matrix := (facts sound).matrix
  simp only [holdsMatrix, Bool.and_eq_true, decide_eq_true_eq] at matrix
  exact matrix.1.1 s other becomes

/-- Cells that shed are of a line that does. -/
theorem sheds_of_shedsNow (sound : model.isSound) {s : Fin model.names.strains}
    (sheds : model.shedsNow s) : model.sheds s := by
  have matrix := (facts sound).matrix
  simp only [holdsMatrix, Bool.and_eq_true, decide_eq_true_eq] at matrix
  exact matrix.1.2 s sheds

/-- **All particles of matrix have the same properties**, since these are not left to chance. -/
theorem property_particle {m : Fin model.names.strains} (matrix : model.isMatrix m) (x : ℝ³)
    (u : ℕ → unitInterval) :
    (model.particle m x u).mark.property = (model.particle m 0 0).mark.property := by
  simp only [isMatrix, Bool.and_eq_true, decide_eq_true_eq] at matrix
  have same (p) (a b : unitInterval) : ((model.strain m).founderProperty .particle p).sample a =
      ((model.strain m).founderProperty .particle p).sample b := by
    change (((model.strain m).initialProperties p).getD _).sample a =
      (((model.strain m).initialProperties p).getD _).sample b
    cases stated : (model.strain m).initialProperties p with
    | none => simp [Distribution.sample, Spread.sample]
    | some value =>
      have fixed := matrix.2 p
      rw [stated] at fixed
      simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at fixed
      obtain ⟨low, least⟩ := Option.isSome_iff_exists.mp fixed.1
      have greatest := fixed.2.symm.trans least
      exact (le_antisymm (Distribution.sample_le_greatest greatest a)
        (Distribution.least_le_sample least a)).trans (le_antisymm
          (Distribution.sample_le_greatest greatest b) (Distribution.least_le_sample least b)).symm
  funext p
  change (if _ then _ else _) = if _ then _ else _
  rw [same p]

/-- **There is a most that a particle of matrix has** of a species. -/
theorem exists_particle_le {m : Fin model.names.strains} (matrix : model.isMatrix m)
    (s : Fin model.names.species) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x u, (model.particle m x u).q s ≤ A := by
  simp only [isMatrix, Bool.and_eq_true, decide_eq_true_eq] at matrix
  have most := matrix.1.2 s
  change ∃ A : ℝ, 0 ≤ A ∧ ∀ (_ : ℝ³) (u : ℕ → unitInterval),
    (((model.strain m).initialSpecies s).getD _).sample (u _) ≤ A
  cases stated : (model.strain m).initialSpecies s with
  | none => exact ⟨0, le_rfl, by simp [Distribution.sample, Spread.sample]⟩
  | some distribution =>
    rw [stated] at most
    obtain ⟨high, greatest⟩ := Option.isSome_iff_exists.mp (Option.all_some ▸ most)
    exact ⟨max (high : ℝ) 0, le_max_right _ _, fun _ u =>
      (Distribution.sample_le_greatest greatest _).trans (le_max_left _ _)⟩

/-- The properties of a particle are in the range of its strain. -/
theorem holds_particle (sound : model.isSound) (m : Fin model.names.strains) (x : ℝ³)
    (u : ℕ → unitInterval) :
    (model.rangeOf m).Holds (model.strain m) (model.particle m x u).mark.property :=
  holds_foundedCell sound m List.mem_cons_self (model.particleRod m x) 0 fun k => u (32 + k)

/-- **A particle of a sound strain** is as thick as cells of the strain may be. -/
theorem r_particle (sound : model.isSound) (m : Fin model.names.strains) :
    ((model.rangeOf m).leastRadius : ℝ) ≤ ((model.strain m).radius : ℚ) ∧
      (((model.strain m).radius : ℚ) : ℝ) ≤ (model.rangeOf m).greatestRadius := by
  have within := founded_within sound m
  constructor <;> rw [Rat.cast_le]
  · exact within.leastRadius.trans (foldl_min_le _ _).1
  · exact (le_foldl_max _ _).1.trans within.greatestRadius

/-- **The founders of a sound document are a start**, whatever is drawn for them. -/
theorem isStart_founding (sound : model.isSound) (u : ℕ → ℕ → unitInterval) :
    model.IsStart (model.founding u) := by
  have founder_mem : ∀ i : (model.founding u).alive,
      (model.founders[(i : Name).headI]'(head_lt i.2)).2 ∈
        (model.strain (model.founders[(i : Name).headI]'(head_lt i.2)).1).founders :=
    fun i => mem_founders (List.getElem_mem _)
  constructor
  · intro i
    refine (Rat.cast_le.mpr ?_).trans_eq (model.r_founderRod _ _).symm
    refine (founded_within sound _).leastRadius.trans ?_
    exact (foldl_min_le _ _).2 _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (founder_mem i)))
  · intro i
    refine (model.r_founderRod _ _).trans_le (Rat.cast_le.mpr ?_)
    refine le_trans ?_ (founded_within sound _).greatestRadius
    exact (le_foldl_max _ _).2 _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (founder_mem i)))
  · exact fun _ => Cell.isPressed_of_eq rfl
  · exact fun _ _ => rfl
  · exact fun i s => foundedCell_nonneg sound _ _ _ _ _ s
  · exact fun i => holds_foundedCell sound _ (List.mem_cons_of_mem _ (founder_mem i)) _ _ _
  · exact fun _ _ => Nat.zero_le _
  · exact fun k => fieldOf_nonneg _ (model.startLevel_nonneg k)
  · exact fun k => fieldOf_mem _ (model.exists_abs_startLevel_le k).choose_spec
  · exact fun _ => rfl
  · intro i j k rest descends
    obtain ⟨n, _, n_eq⟩ := Finset.mem_image.mp i.2
    obtain ⟨m, _, m_eq⟩ := Finset.mem_image.mp j.2
    rw [← n_eq, ← m_eq] at descends
    simp at descends

end Model

end MicroSimulator
