module

public import MicroSimulator.Coupling.MovingColony /- MovingColony, Senses -/
public import MicroSimulator.Document.Production /- InRange, isSound_strain -/

/-!
# The colony of a document as numbers

Between events the cells of a covered document stay where they are. What changes of a cell is its
length `l`, and the amount `q B` of each species in it, for its biomass `B`. These are its
*numbers*, and `Model.cellOf` is the cell that has them. The amounts are used, and not the
concentrations `q`, since only the chemistry of the cell changes an amount, while growth dilutes a
concentration.

The rates of a document are functions of the numbers and of what each cell reads. `Model.still` puts
them together to a `MovingColony`. It is where the check of the document is used: a rate that the
check accepts is locally Lipschitz and takes nothing from what is not there.

Starts with the same cells may differ in where the cells lie and in their radii. `Alike` is the
space of these starts, and the rates vary continuously over it as well as with what is sensed.

A rate is stated for any numbers, and those of a solution are not negative. Where a number is, the
cell has zero in its place, so that every rate is defined everywhere.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document

/-! ### Functions that are locally Lipschitz -/

/-- Several functions at once. -/
theorem locallyLipschitz_pi {X ι : Type*} [PseudoEMetricSpace X] [Fintype ι] {F : ι → Type*}
    [∀ i, PseudoEMetricSpace (F i)] {f : X → ∀ i, F i}
    (hf : ∀ i, LocallyLipschitz fun x => f x i) : LocallyLipschitz f := by
  intro x
  choose K t t_mem near using fun i => hf i x
  refine ⟨Finset.univ.sup K, ⋂ i, t i, Filter.iInter_mem.mpr t_mem, fun y y_mem z z_mem => ?_⟩
  refine edist_pi_le_iff.mpr fun i => (near i (mem_iInter.mp y_mem i) (mem_iInter.mp z_mem i)).trans
    ?_
  gcongr
  exact Finset.le_sup (Finset.mem_univ i)

/-- The product of two. -/
theorem locallyLipschitz_mul {X : Type*} [PseudoEMetricSpace X] {f g : X → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz fun x => f x * g x :=
  LocallyLipschitz.contDiffAt_comp (φ := fun a : ℝ × ℝ => a.1 * a.2) (hf.prodMk hg)
    fun _ => by fun_prop

/-- What is not negative of one. -/
theorem locallyLipschitz_max_zero {X : Type*} [PseudoEMetricSpace X] {f : X → ℝ}
    (hf : LocallyLipschitz f) : LocallyLipschitz fun x => max (f x) 0 :=
  hf.max_const 0

/-! ### Readings along a change -/

namespace Document.Strain.Reads

variable {names : Vocabulary} {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
  {strain : Strain names} {pressed : Bool} {reading : X → names.Reading}
  {colony share : X → ℝ}

/-- Readings along what varies continuously. -/
theorem comp (reads : strain.Reads pressed reading colony share) {f : Y → X}
    (hf : LocallyLipschitz f) :
    strain.Reads pressed (reading ∘ f) (colony ∘ f) (share ∘ f) where
  radius_eq _ := reads.radius_eq _
  pressed_le _ := reads.pressed_le _
  share_mem _ := reads.share_mem _
  unpressed none _ := reads.unpressed none _
  strain_eq _ _ := reads.strain_eq _ _
  property_eq i _ _ := reads.property_eq i _ _
  signal_lipschitz k := (reads.signal_lipschitz k).comp hf
  species_lipschitz s := (reads.species_lipschitz s).comp hf
  length_lipschitz := reads.length_lipschitz.comp hf
  rest_lipschitz := reads.rest_lipschitz.comp hf
  share_lipschitz := reads.share_lipschitz.comp hf
  place_lipschitz i := (reads.place_lipschitz i).comp hf
  radius_lipschitz := reads.radius_lipschitz.comp hf
  divisionLength_lipschitz := reads.divisionLength_lipschitz.comp hf
  levels_nonneg _ := reads.levels_nonneg _
  place_le _ := reads.place_le _
  divisionLength_le bounded _ := reads.divisionLength_le bounded _
  least_radius _ := reads.least_radius _
  greatest_radius _ := reads.greatest_radius _
  least_property i low low_mem _ := reads.least_property i low low_mem _
  greatest_property i high high_mem _ := reads.greatest_property i high high_mem _

end Document.Strain.Reads

namespace Model

variable {model : Model} (start : model.State)

/-- **The numbers of the cells**: for each its length, and the amount of each species. -/
abbrev Number := start.alive × Option (Fin model.names.species)

/-- What the cells of a document sense. -/
abbrev Sensed := Senses (Fin model.names.signals) start.alive (Number start)

variable {start}

/-! ### The cells that have given numbers -/

/-- The rod of a cell when its length is `l`. -/
def rodOf (i : start.alive) (l : ℝ) : Rod :=
  { (start.cell i).rest with
    l := max l 0
    l_nonneg := le_max_right _ _ }

/-- **The cell that has the numbers** `z`. -/
noncomputable def cellOf (z : Number start → ℝ) (i : start.alive) :
    Cell (Fin model.names.species) (Mark model.names) :=
  { start.cell i with
    rest := rodOf i (z (i, none))
    q := fun s => max (z (i, some s)) 0 / (rodOf i (z (i, none))).B }

/-- **What a cell with these numbers reads** where it senses `s`. -/
noncomputable def readingOf (s : Sensed start) (i : start.alive) : model.names.Reading where
  t := start.t
  c k := max (s.1 i k) 0
  cell := cellOf s.2 i
  rod := (cellOf s.2 i).rest

/-- The strain of a cell. -/
abbrev strainAt (i : start.alive) : Strain model.names :=
  model.strain (start.cell i).mark.strain

/-- How fast the cell grows. -/
noncomputable def growthOf (s : Sensed start) (i : start.alive) : ℝ :=
  (strainAt i).growthRate (readingOf s i)

/-- The value of a rate for the cell. -/
noncomputable def rateOf (s : Sensed start) (i : start.alive) (rule : Option (Rule model.names)) :
    ℝ :=
  (strainAt i).valueOf (readingOf s i) (growthOf s i * (cellOf s.2 i).rest.B) rule

/-- **How fast each number changes**: growth lengthens a cell, and its chemistry changes the
amounts. -/
noncomputable def changeOf (s : Sensed start) : Number start → ℝ
  | (i, none) => growthOf s i * (cellOf s.2 i).rest.L
  | (i, some species) => rateOf s i ((strainAt i).expression species) * (cellOf s.2 i).rest.B

/-- **What each cell gives** of each signal. -/
noncomputable def givesOf (s : Sensed start) (i : start.alive) (k : Fin model.names.signals) : ℝ :=
  rateOf s i ((strainAt i).exchange k)

/-- **How fast each cell breaks each signal down.** -/
noncomputable def breaksOf (s : Sensed start) (i : start.alive) (k : Fin model.names.signals) :
    ℝ :=
  (strainAt i).valueOf (readingOf s i) 0 ((strainAt i).degradation k) * (cellOf s.2 i).rest.B

/-- The biomass of a cell is positive. -/
theorem _root_.MicroSimulator.Rod.B_pos (rod : Rod) : 0 < rod.B := by
  have r_pos := rod.r_pos
  have l_nonneg := rod.l_nonneg
  unfold Rod.B
  positivity

/-! ### They vary continuously -/

/-- One number of the cells. -/
theorem locallyLipschitz_number (j : Number start) :
    LocallyLipschitz fun s : Sensed start => s.2 j :=
  ((LipschitzWith.eval j).comp LipschitzWith.prod_snd).locallyLipschitz

/-- **Colonies alike**: states of the cells that `start` has, each of the same strain and with the
same properties, in the range of the check. They differ in where the cells lie, in their radii and
division lengths, and in all that the numbers of the cells and the signals say. -/
structure Alike (limits : model.Limits) (reach : ℝ) (start : model.State) where
  /-- the time -/
  t : ℝ
  /-- the cells -/
  cell : start.alive → Cell (Fin model.names.species) (Mark model.names)
  /-- the signals -/
  c : Fin model.names.signals → Lp ℝ 2 model.device.volume
  /-- the cells have the same strains -/
  strain_eq : ∀ i, (cell i).mark.strain = (start.cell i).mark.strain
  /-- the cells have the same properties -/
  property_eq : ∀ i, (cell i).mark.property = (start.cell i).mark.property
  /-- the state is in range -/
  inRange : InRange limits reach ⟨t, start.alive, cell, c⟩

variable {limits : model.Limits} {reach : ℝ}

namespace Alike

/-- The state that a colony alike is in. -/
abbrev state (alike : Alike limits reach start) : model.State :=
  ⟨alike.t, start.alive, alike.cell, alike.c⟩

/-- A colony is alike itself. -/
def self (inRange : InRange limits reach start) : Alike limits reach start :=
  ⟨start.t, start.cell, start.c, fun _ => rfl, fun _ => rfl, inRange⟩

/-- What the rates of the cells depend on, beside what they sense: for each cell its place, its
radius, and its division length. -/
def coordinates (alike : Alike limits reach start) : start.alive → (Fin 3 → ℝ) × ℝ × ℝ :=
  fun i => (fun j => (alike.cell i).rest.x j, (alike.cell i).rest.r,
    (alike.cell i).mark.divisionLength)

/-- Colonies alike are close where these are. -/
noncomputable instance : PseudoMetricSpace (Alike limits reach start) :=
  .induced coordinates inferInstance

/-- What the rates depend on varies continuously. -/
theorem lipschitz_coordinates (i : start.alive) :
    LipschitzWith 1 fun p : Alike limits reach start × Sensed start => p.1.coordinates i :=
  (LipschitzWith.eval i).comp
    ((LipschitzWith.of_edist_le fun _ _ => le_rfl : LipschitzWith 1 coordinates).comp
      LipschitzWith.prod_fst) |>.weaken (by simp)

end Alike

/-- One number of the cells, in any colony alike. -/
theorem locallyLipschitz_number_alike (j : Number start) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start => p.2.2 j :=
  (locallyLipschitz_number j).comp LipschitzWith.prod_snd.locallyLipschitz

/-- The radius of a cell. -/
theorem locallyLipschitz_r (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start => (p.1.cell i).rest.r :=
  ((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).comp
    (Alike.lipschitz_coordinates i)).locallyLipschitz

/-- The biomass of a cell. -/
theorem locallyLipschitz_B (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      (cellOf (start := p.1.state) p.2.2 i).rest.B :=
  LocallyLipschitz.contDiffAt_comp
    (φ := fun a : ℝ × ℝ => Real.pi * a.1 ^ 2 * (a.2 + 2 * a.1))
    ((locallyLipschitz_r i).prodMk
      (locallyLipschitz_max_zero (locallyLipschitz_number_alike (i, none))))
    fun _ => by fun_prop

/-- **What a cell sees** at any numbers, in a colony alike. -/
noncomputable def sightOf (i : start.alive) (p : Alike limits reach start × Sensed start) :
    Sight (strainAt i) model.mechanics.enabled (start.cell i).mark.strain
      (start.cell i).mark.property where
  reading := readingOf (start := p.1.state) p.2 i
  colony := reach
  share := 1
  radius_eq := rfl
  pressed_le := le_rfl
  share_mem := ⟨zero_le_one, le_rfl⟩
  unpressed _ := ⟨rfl, rfl⟩
  strain_eq := p.1.strain_eq i
  property_eq := p.1.property_eq i
  levels_nonneg v := by
    cases v with
    | signal k => exact le_max_right _ _
    | species q =>
      exact div_nonneg (le_max_right _ _) (cellOf (start := p.1.state) p.2.2 i).rest.B_pos.le
    | length => exact le_max_right _ _
    | colony => exact p.1.inRange.reach_nonneg
  least_radius := by
    have least := p.1.inRange.least_radius i
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i] at least
  greatest_radius := by
    have greatest := p.1.inRange.greatest_radius i
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i] at greatest
  place_le j := by
    have far := p.1.inRange.place_le i
    have L_pos := (p.1.cell i).rest.L_pos
    have longest := limits.longest_nonneg
    have coordinate : |(p.1.cell i).rest.x j| ≤ ‖(p.1.cell i).rest.x‖ :=
      PiLp.norm_apply_le (p.1.cell i).rest.x j
    change |(p.1.cell i).rest.x j| ≤ reach
    change ‖(p.1.cell i).rest.x‖ + (p.1.cell i).rest.L + limits.longest ≤ reach at far
    linarith
  divisionLength_le bounded := by
    refine p.1.inRange.divisionLength_le i ?_
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i]

/-- It varies continuously. -/
theorem locallyLipschitz_sightOf (i : start.alive) :
    LocallyLipschitz (sightOf (limits := limits) (reach := reach) i) := by
  have length : LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      max (p.2.2 (i, none)) 0 := locallyLipschitz_max_zero (locallyLipschitz_number_alike (i, none))
  have parts := Alike.lipschitz_coordinates (limits := limits) (reach := reach) i
  have coordinates : LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      (sightOf i p).coordinates := by
    refine .prodMk (locallyLipschitz_pi fun k => ?_) (.prodMk (locallyLipschitz_pi fun q => ?_)
      (.prodMk (LipschitzWith.prod_fst.comp parts).locallyLipschitz (.prodMk ?_
        (.prodMk (locallyLipschitz_r i)
          ((LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).comp parts).locallyLipschitz))))
    · have read : LipschitzWith 1 fun s : Sensed start => s.1 i k :=
        ((LipschitzWith.eval k).comp ((LipschitzWith.eval i).comp LipschitzWith.prod_fst)).weaken
          (by simp)
      exact locallyLipschitz_max_zero
        (read.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz)
    · refine LocallyLipschitz.contDiffAt_comp (φ := fun a : ℝ × ℝ => a.1 / a.2)
        ((locallyLipschitz_max_zero (locallyLipschitz_number_alike (i, some q))).prodMk
          (locallyLipschitz_B i)) fun p => ?_
      exact contDiffAt_fst.div contDiffAt_snd (cellOf (start := p.1.state) p.2.2 i).rest.B_pos.ne'
    · exact length.prodMk (length.prodMk (.const 1))
  exact coordinates

/-- The strain of a cell in a colony alike. -/
theorem strainAt_alike (alike : Alike limits reach start) (i : start.alive) :
    strainAt (start := alike.state) i = strainAt i :=
  congrArg model.strain (alike.strain_eq i)

/-- The growth of a cell in a colony alike. -/
theorem growthOf_alike (alike : Alike limits reach start) (s : Sensed start) (i : start.alive) :
    growthOf (start := alike.state) s i =
      (strainAt i).growthRate (readingOf (start := alike.state) s i) := by
  unfold growthOf
  rw [strainAt_alike]

variable (inRange : InRange limits reach start)
include inRange

/-- **The cells of all colonies alike read** as their strain does. -/
theorem readsOf (i : start.alive) :
    (strainAt i).Reads model.mechanics.enabled (fun p : Alike limits reach start × Sensed start =>
      readingOf (start := p.1.state) p.2 i) (fun _ => reach) fun _ => 1 :=
  (Sight.reads (limits.least_property _ (inRange.mark_mem i))
    (limits.greatest_property _ (inRange.mark_mem i))).comp (locallyLipschitz_sightOf i)

/-- **What a rate that the check accepts takes of a level** is nothing where the level is zero. -/
theorem rateOf_nonneg {i : start.alive} {rule : Option (Rule model.names)}
    {v : model.names.Quantity} (keeps : (strainAt i).keepsNonneg model.mechanics.enabled rule v)
    {s : Sensed start} (gone : levels (readingOf s i) reach v = 0) : 0 ≤ rateOf s i rule :=
  (((readsOf inRange i).comp (f := fun _ : Unit => (Alike.self inRange, s))
    (.const _)).valueOf_nonneg (fun _ => gone) keeps ()).trans_eq (by
      rw [Function.comp_apply, Function.comp_apply, mul_one]
      rfl)

variable (sound : model.isSound)
include sound

omit inRange in
/-- The conditions of the check on a rule of expression. -/
theorem keeps_expression (n : Fin model.names.strains) (q : Fin model.names.species) :
    (model.strain n).keepsNonneg model.mechanics.enabled ((model.strain n).expression q)
      (.species q) := by
  have strain := isSound_strain sound n
  simp only [Strain.isSound, Bool.and_eq_true] at strain
  exact of_decide_eq_true strain.1.1.1.1.1.2 q

omit inRange in
/-- The conditions of the check on a rule of exchange. -/
theorem keeps_exchange (n : Fin model.names.strains) (k : Fin model.names.signals) :
    (model.strain n).keepsNonneg model.mechanics.enabled ((model.strain n).exchange k)
      (.signal k) := by
  have strain := isSound_strain sound n
  simp only [Strain.isSound, Bool.and_eq_true] at strain
  exact of_decide_eq_true strain.1.1.1.1.2 k

omit inRange in
/-- The growth of a cell has a bound that is not negative. -/
theorem exists_growthBound (n : Fin model.names.strains) :
    ∃ x, (model.strain n).growthBound model.mechanics.enabled none = some x ∧ x.isNonneg := by
  have strain := isSound_strain sound n
  simp only [Strain.isSound, Bool.and_eq_true] at strain
  exact (Option.any_eq_true _ _).mp strain.1.1.1.1.1.1

omit inRange in
/-- The degradation of a signal has a bound that is not negative. -/
theorem exists_degradation {i : start.alive} {k : Fin model.names.signals} :
    (strainAt i).degradation k = none ∨ ∃ rule x, (strainAt i).degradation k = some rule ∧
      rule.bound ((strainAt i).rules model.mechanics.enabled none) = some x ∧ x.isNonneg := by
  have strain := isSound_strain sound (start.cell i).mark.strain
  simp only [Strain.isSound, Bool.and_eq_true] at strain
  have meets := of_decide_eq_true strain.1.1.1.2 k
  cases rule : (strainAt i).degradation k with
  | none => exact .inl rfl
  | some rule' =>
    rw [rule] at meets
    obtain ⟨x, x_eq, sign⟩ := (Option.any_eq_true _ _).mp meets
    exact .inr ⟨rule', x, rfl, x_eq, sign⟩

/-- **Cells grow at a rate that varies continuously.** -/
theorem locallyLipschitz_growthOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      growthOf (start := p.1.state) p.2 i := by
  obtain ⟨x, x_eq, _⟩ := exists_growthBound sound (start.cell i).mark.strain
  simp only [growthOf_alike]
  exact ((readsOf inRange i).growthRate (absent := none) (by simp) x_eq).lipschitz

/-- No cell shrinks. -/
theorem growthOf_nonneg (s : Sensed start) (i : start.alive) : 0 ≤ growthOf s i := by
  obtain ⟨x, x_eq, sign⟩ := exists_growthBound sound (start.cell i).mark.strain
  exact ((readsOf inRange i).growthRate (absent := none) (by simp) x_eq).nonneg sign
    (Alike.self inRange, s)

omit sound in
/-- A rate that the check accepts varies continuously. -/
theorem locallyLipschitz_rateOf {i : start.alive}
    {rule : Strain model.names → Option (Rule model.names)} {v : model.names.Quantity}
    (keeps : (strainAt i).keepsNonneg model.mechanics.enabled (rule (strainAt i)) v) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      rateOf (start := p.1.state) p.2 i (rule (strainAt (start := p.1.state) i)) := by
  unfold rateOf
  simp only [growthOf_alike, strainAt_alike]
  have steady := (readsOf inRange i).locallyLipschitz_valueOf keeps
  simp only [mul_one] at steady
  exact steady

/-- **The numbers change at rates that vary continuously**, with the colony and with what it
senses. -/
theorem locallyLipschitz_changeOf :
    LocallyLipschitz (β := Number start → ℝ)
      fun p : Alike limits reach start × Sensed start => changeOf (start := p.1.state) p.2 :=
  locallyLipschitz_pi fun
    | (i, none) => locallyLipschitz_mul (locallyLipschitz_growthOf inRange sound i)
        ((locallyLipschitz_max_zero (locallyLipschitz_number_alike (i, none))).add
          (locallyLipschitz_mul (.const 2) (locallyLipschitz_r i)))
    | (i, some q) => locallyLipschitz_mul (locallyLipschitz_rateOf inRange
        (rule := fun strain => strain.expression q) (keeps_expression sound _ q))
          (locallyLipschitz_B i)

/-- **What the cells give varies continuously.** -/
theorem locallyLipschitz_givesOf :
    LocallyLipschitz (β := start.alive → Fin model.names.signals → ℝ)
      fun p : Alike limits reach start × Sensed start => givesOf (start := p.1.state) p.2 :=
  locallyLipschitz_pi fun _ => locallyLipschitz_pi fun k => locallyLipschitz_rateOf inRange
    (rule := fun strain => strain.exchange k) (keeps_exchange sound _ k)

/-- **What the cells break down varies continuously.** -/
theorem locallyLipschitz_breaksOf :
    LocallyLipschitz (β := start.alive → Fin model.names.signals → ℝ)
      fun p : Alike limits reach start × Sensed start => breaksOf (start := p.1.state) p.2 := by
  refine locallyLipschitz_pi fun i => locallyLipschitz_pi fun k => ?_
  unfold breaksOf
  refine locallyLipschitz_mul ?_ (locallyLipschitz_B i)
  simp only [strainAt_alike]
  rcases exists_degradation (i := i) (k := k) sound with none | ⟨rule, x, rule_eq, x_eq, _⟩
  · rw [none]
    exact .const 0
  · rw [rule_eq]
    exact ((readsOf inRange i).valueOf (absent := Option.none) (by simp) (fun _ => 0)
      x_eq).lipschitz

omit inRange sound in
/-- What varies continuously in all colonies alike does so in one. -/
theorem _root_.LocallyLipschitz.at_self {F : Type*} [PseudoEMetricSpace F]
    {f : Alike limits reach start × Sensed start → F} (hf : LocallyLipschitz f)
    (inRange : InRange limits reach start) :
    LocallyLipschitz fun s => f (Alike.self inRange, s) :=
  hf.comp (LocallyLipschitz.const _ |>.prodMk .id)

/-- **The cells of a document between events**, in a device of the volume `μ`, with the weights by
which they read the signals and cover the space around them. -/
noncomputable def still {μ : Measure ℝ³} (near around : start.alive → Weight μ) :
    MovingColony μ (Fin model.names.signals) start.alive (Number start) where
  near _ := near
  around _ := around
  signed _ := False
  near_varies i := .const (near i)
  around_varies i := .const (around i)
  change := changeOf
  gives := givesOf
  breaks := breaksOf
  change_lipschitz := (locallyLipschitz_changeOf inRange sound).at_self inRange
  gives_lipschitz := (locallyLipschitz_givesOf inRange sound).at_self inRange
  breaks_lipschitz := (locallyLipschitz_breaksOf inRange sound).at_self inRange
  change_nonneg s j _ gone := by
    obtain ⟨i, _ | q⟩ := j
    · exact mul_nonneg (growthOf_nonneg inRange sound s i) (cellOf s.2 i).rest.L_pos.le
    · refine mul_nonneg (rateOf_nonneg inRange (keeps_expression sound _ q) ?_)
        (cellOf s.2 i).rest.B_pos.le
      change max (s.2 (i, some q)) 0 / _ = 0
      rw [gone, max_self, zero_div]
  gives_nonneg s i k gone := by
    refine rateOf_nonneg inRange (keeps_exchange sound _ k) ?_
    change max (s.1 i k) 0 = 0
    rw [gone, max_self]
  breaks_nonneg s i k := by
    refine mul_nonneg ?_ (cellOf s.2 i).rest.B_pos.le
    rcases exists_degradation (i := i) (k := k) sound with none | ⟨rule, x, rule_eq, x_eq, sign⟩
    · rw [none]
      exact le_rfl
    · rw [rule_eq]
      exact ((readsOf inRange i).valueOf (absent := Option.none) (by simp) (fun _ => 0)
        x_eq).nonneg sign (Alike.self inRange, s)

end Model

end MicroSimulator
