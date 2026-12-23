module

public import MicroSimulator.Coupling.StillColony /- StillColony, Senses -/
public import MicroSimulator.Document.Production /- InRange, isSound_strain -/

/-!
# The colony of a document as numbers

Between events the cells of a covered document stay where they are. What changes of a cell is its
length `l`, and the amount `q B` of each species in it, for its biomass `B`. These are its
*numbers*, and `Model.cellOf` is the cell that has them. The amounts are used, and not the
concentrations `q`, since only the chemistry of the cell changes an amount, while growth dilutes a
concentration.

The rates of a document are functions of the numbers and of what each cell reads. `Model.still` puts
them together to a `StillColony`. It is where the check of the document is used: a rate that the
check accepts is locally Lipschitz and takes nothing from what is not there.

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
  {strain : Strain names} {reading : X → names.Reading} {colony : X → ℝ}

/-- Readings along what varies continuously. -/
theorem comp (reads : strain.Reads reading colony) {f : Y → X} (hf : LocallyLipschitz f) :
    strain.Reads (reading ∘ f) (colony ∘ f) where
  rod_eq _ := reads.rod_eq _
  strain_eq _ _ := reads.strain_eq _ _
  property_eq i _ _ := reads.property_eq i _ _
  signal_lipschitz k := (reads.signal_lipschitz k).comp hf
  species_lipschitz s := (reads.species_lipschitz s).comp hf
  length_lipschitz := reads.length_lipschitz.comp hf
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

/-- The biomass of a cell. -/
theorem locallyLipschitz_B (i : start.alive) :
    LocallyLipschitz fun s : Sensed start => (cellOf s.2 i).rest.B :=
  LocallyLipschitz.contDiffAt_comp
    (φ := fun l => Real.pi * (start.cell i).rest.r ^ 2 * (l + 2 * (start.cell i).rest.r))
    (locallyLipschitz_max_zero (locallyLipschitz_number (i, none))) fun _ => by fun_prop

variable {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start)

/-- **What a cell sees** at any numbers. -/
noncomputable def sightOf (i : start.alive) (s : Sensed start) :
    Sight (strainAt i) (start.cell i).mark.strain (start.cell i).mark.property where
  reading := readingOf s i
  colony := reach
  rod_eq := rfl
  strain_eq := rfl
  property_eq := rfl
  levels_nonneg v := by
    cases v with
    | signal k => exact le_max_right _ _
    | species q => exact div_nonneg (le_max_right _ _) (cellOf s.2 i).rest.B_pos.le
    | length => exact le_max_right _ _
    | colony => exact inRange.reach_nonneg
  least_radius := inRange.least_radius i
  greatest_radius := inRange.greatest_radius i
  place_le j := by
    have far := inRange.place_le i
    have L_pos := (start.cell i).rest.L_pos
    have longest := limits.longest_nonneg
    have coordinate : |(start.cell i).rest.x j| ≤ ‖(start.cell i).rest.x‖ :=
      PiLp.norm_apply_le (start.cell i).rest.x j
    change |(start.cell i).rest.x j| ≤ reach
    linarith
  divisionLength_le bounded := inRange.divisionLength_le i bounded

/-- It varies continuously. -/
theorem locallyLipschitz_sightOf (i : start.alive) : LocallyLipschitz (sightOf inRange i) := by
  have coordinates : LocallyLipschitz fun s => (sightOf inRange i s).coordinates := by
    refine .prodMk (locallyLipschitz_pi fun k => ?_) (.prodMk (locallyLipschitz_pi fun q => ?_)
      (.prodMk (.const fun j => (start.cell i).rest.x j) (.prodMk ?_
        (.prodMk (.const (start.cell i).rest.r) (.const (start.cell i).mark.divisionLength)))))
    · exact locallyLipschitz_max_zero ((LipschitzWith.eval k).comp
        ((LipschitzWith.eval i).comp LipschitzWith.prod_fst)).locallyLipschitz
    · refine LocallyLipschitz.contDiffAt_comp (φ := fun a : ℝ × ℝ => a.1 / a.2)
        ((locallyLipschitz_max_zero (locallyLipschitz_number (i, some q))).prodMk
          (locallyLipschitz_B i)) fun s => ?_
      exact contDiffAt_fst.div contDiffAt_snd (cellOf s.2 i).rest.B_pos.ne'
    · exact locallyLipschitz_max_zero (locallyLipschitz_number (i, none))
  exact coordinates

include inRange

/-- **The cell reads** as its strain does. -/
theorem readsOf (i : start.alive) :
    (strainAt i).Reads (fun s : Sensed start => readingOf s i) fun _ => reach :=
  (Sight.reads (limits.least_property _ (inRange.mark_mem i))
    (limits.greatest_property _ (inRange.mark_mem i))).comp (locallyLipschitz_sightOf inRange i)

/-- **What a rate that the check accepts takes of a level** is nothing where the level is zero. -/
theorem rateOf_nonneg {i : start.alive} {rule : Option (Rule model.names)}
    {v : model.names.Quantity} (keeps : (strainAt i).keepsNonneg rule v) {s : Sensed start}
    (gone : levels (readingOf s i) reach v = 0) : 0 ≤ rateOf s i rule :=
  ((readsOf inRange i).comp (f := fun _ : Unit => s) (.const _)).valueOf_nonneg
    (fun _ => gone) keeps ()

variable (sound : model.isSound)
include sound

omit inRange in
/-- The conditions of the check on a rule of expression. -/
theorem keeps_expression (n : Fin model.names.strains) (q : Fin model.names.species) :
    (model.strain n).keepsNonneg ((model.strain n).expression q) (.species q) := by
  have strain := isSound_strain sound n
  simp only [Strain.isSound, Bool.and_eq_true] at strain
  exact of_decide_eq_true strain.1.1.1.1.1.2 q

omit inRange in
/-- The conditions of the check on a rule of exchange. -/
theorem keeps_exchange (n : Fin model.names.strains) (k : Fin model.names.signals) :
    (model.strain n).keepsNonneg ((model.strain n).exchange k) (.signal k) := by
  have strain := isSound_strain sound n
  simp only [Strain.isSound, Bool.and_eq_true] at strain
  exact of_decide_eq_true strain.1.1.1.1.2 k

omit inRange in
/-- The growth of a cell has a bound that is not negative. -/
theorem exists_growthBound (n : Fin model.names.strains) :
    ∃ x, (model.strain n).growthBound none = some x ∧ x.isNonneg := by
  have strain := isSound_strain sound n
  simp only [Strain.isSound, Bool.and_eq_true] at strain
  exact (Option.any_eq_true _ _).mp strain.1.1.1.1.1.1

omit inRange in
/-- The degradation of a signal has a bound that is not negative. -/
theorem exists_degradation {i : start.alive} {k : Fin model.names.signals} :
    (strainAt i).degradation k = none ∨ ∃ rule x, (strainAt i).degradation k = some rule ∧
      rule.bound ((strainAt i).rules none) = some x ∧ x.isNonneg := by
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
    LocallyLipschitz fun s : Sensed start => growthOf s i := by
  obtain ⟨x, x_eq, _⟩ := exists_growthBound sound (start.cell i).mark.strain
  exact ((readsOf inRange i).growthRate (absent := none) (by simp) x_eq).lipschitz

/-- No cell shrinks. -/
theorem growthOf_nonneg (s : Sensed start) (i : start.alive) : 0 ≤ growthOf s i := by
  obtain ⟨x, x_eq, sign⟩ := exists_growthBound sound (start.cell i).mark.strain
  exact ((readsOf inRange i).growthRate (absent := none) (by simp) x_eq).nonneg sign s

/-- **The cells of a document between events**, in a device of the volume `μ`, with the weights by
which they read the signals and cover the space around them. -/
noncomputable def still {μ : Measure ℝ³} (near around : start.alive → Weight μ) :
    StillColony μ (Fin model.names.signals) start.alive (Number start) where
  near := near
  around := around
  change := changeOf
  gives := givesOf
  breaks := breaksOf
  change_lipschitz := locallyLipschitz_pi fun
    | (i, none) => locallyLipschitz_mul (locallyLipschitz_growthOf inRange sound i)
        ((locallyLipschitz_max_zero (locallyLipschitz_number (i, none))).add
          (.const (2 * (start.cell i).rest.r)))
    | (i, some q) => locallyLipschitz_mul ((readsOf inRange i).locallyLipschitz_valueOf
        (keeps_expression sound _ q)) (locallyLipschitz_B i)
  gives_lipschitz := locallyLipschitz_pi fun i => locallyLipschitz_pi fun k =>
    (readsOf inRange i).locallyLipschitz_valueOf (keeps_exchange sound _ k)
  breaks_lipschitz := locallyLipschitz_pi fun i => locallyLipschitz_pi fun k => by
    refine locallyLipschitz_mul ?_ (locallyLipschitz_B i)
    rcases exists_degradation (i := i) (k := k) sound with none | ⟨rule, x, rule_eq, x_eq, _⟩
    · rw [none]
      exact .const 0
    · rw [rule_eq]
      exact ((readsOf inRange i).valueOf (absent := Option.none) (by simp) (fun _ => 0)
        x_eq).lipschitz
  change_nonneg s j gone := by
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
        x_eq).nonneg sign s

end Model

end MicroSimulator
