module

public import MicroSimulator.Document.Check.Bounded /- production, rise, value_le -/
public import MicroSimulator.WellPosedness.Equations.Reads /- Strain.Reads -/

/-!
# How fast the cells of a document can grow and make things

`Strain.Reads` proves what the check says of a rule, for a family of readings. Here the family is
all the readings that a cell of a strain can have, `Sight`, so that one constant holds for all of
them: what a rule gives is at most a multiple of the monomials that the check lists for it. The
constant depends on the strain, on which values the properties may have, and on a bound of whatever
a monomial hides.

The levels of the cell may be exchanged for larger ones, such as those of the whole colony.
-/

@[expose] public section

namespace MicroSimulator

open Document Monomial Topology

/-! ### The analysis with more known -/

/-- **The analysis finds the same** when more is known of the cell. -/
theorem Expression.bound_mono {κ ξ π : Type*} [DecidableEq κ] [DecidableEq ξ] [DecidableEq π]
    [Fintype κ] [Fintype ξ] [Fintype π] {less more : Known κ ξ π}
    (signal : more.signal = less.signal)
    (species : more.species = less.species) (property : more.property = less.property)
    (cell : ∀ terminal x, less.cell terminal = some x → more.cell terminal = some x)
    {e : Expression κ ξ π} {x : Bound κ ξ π} (bounded : e.bound less = some x) :
    e.bound more = some x := by
  induction e generalizing x with
  | constant => exact bounded
  | signal k => simpa only [bound, signal] using bounded
  | species s => simpa only [bound, species] using bounded
  | property i => simpa only [bound, property] using bounded
  | cell terminal =>
    obtain ⟨y, y_eq, rfl⟩ := Option.map_eq_some_iff.mp bounded
    exact Option.map_eq_some_iff.mpr ⟨y, cell _ _ y_eq, rfl⟩
  | unary op e step =>
    obtain ⟨y, y_eq, rest⟩ := Option.bind_eq_some_iff.mp bounded
    exact Option.bind_eq_some_iff.mpr ⟨y, step y_eq, rest⟩
  | binary op e f step step' =>
    obtain ⟨y, y_eq, rest⟩ := Option.bind_eq_some_iff.mp bounded
    obtain ⟨z, z_eq, rest⟩ := Option.bind_eq_some_iff.mp rest
    exact Option.bind_eq_some_iff.mpr
      ⟨y, step y_eq, Option.bind_eq_some_iff.mpr ⟨z, step' z_eq, rest⟩⟩
  | select c e f stepc step step' =>
    simp only [bound] at bounded ⊢
    split_ifs at bounded with sure
    obtain ⟨steady, some_c⟩ := Bool.and_eq_true_iff.mp sure
    obtain ⟨w, w_eq⟩ := Option.isSome_iff_exists.mp some_c
    obtain ⟨y, y_eq, rest⟩ := Option.bind_eq_some_iff.mp bounded
    obtain ⟨z, z_eq, rest⟩ := Option.map_eq_some_iff.mp rest
    rw [ite_eq_left (by simp [steady, stepc w_eq])]
    exact Option.bind_eq_some_iff.mpr
      ⟨y, step y_eq, Option.map_eq_some_iff.mpr ⟨z, step' z_eq, rest⟩⟩

/-! ### All that a cell can read -/

/-- **What a cell of a strain can read**, with one of the `values` of each property, in a colony
that reaches as far as `colony`. -/
structure Sight {names : Vocabulary} (strain : Strain names) (range : Range names)
    (number : Fin names.strains) (values : Fin names.properties → Set ℝ) where
  /-- the reading -/
  reading : names.Reading
  /-- how far the colony reaches -/
  colony : ℝ
  /-- what a load leaves of the growth of the cell -/
  share : ℝ
  /-- a load leaves the cell its radius -/
  radius_eq : reading.rod.r = reading.cell.rest.r
  /-- a load does not make the cell longer -/
  pressed_le : reading.rod.l ≤ reading.cell.rest.l
  /-- a load neither reverses growth nor speeds it -/
  share_mem : share ∈ Set.Icc 0 1
  /-- there may be no loads -/
  unpressed : range.pressed = false → reading.rod.l = reading.cell.rest.l ∧ share = 1
  /-- the cell is of the strain with this number -/
  strain_eq : reading.cell.mark.strain = number
  /-- each property has one of the values -/
  property_mem : ∀ i, reading.cell.mark.property i ∈ values i
  /-- no property is below the range of the strain -/
  least_property : ∀ i, ∀ low ∈ range.leastProperty i,
    (low : ℝ) ≤ reading.cell.mark.property i
  /-- no property is above the range of the strain -/
  greatest_property : ∀ i, ∀ high ∈ range.greatestProperty i,
    reading.cell.mark.property i ≤ high
  /-- no level is negative -/
  levels_nonneg : 0 ≤ levels reading colony
  /-- the cell is not thinner than its strain -/
  least_radius : (range.leastRadius : ℝ) ≤ reading.rod.r
  /-- the cell is not thicker than its strain -/
  greatest_radius : reading.rod.r ≤ range.greatestRadius
  /-- the cell lies no farther out than the colony reaches -/
  place_le : ∀ i, |reading.rod.x i| ≤ colony
  /-- a length at which the cell divides that has a bound is within the reach of the colony -/
  divisionLength_le : range.holdsLength → |reading.cell.mark.divisionLength| ≤ colony
  /-- its lineage is attached no farther out than the colony reaches -/
  anchor_le : ∀ i, |reading.cell.mark.anchor i| ≤ colony

namespace Sight

variable {names : Vocabulary} {strain : Strain names} {range : Range names}
  {number : Fin names.strains} {values : Fin names.properties → Set ℝ}

/-- What varies in what a cell reads, as a point of a product of spaces. -/
def coordinates (sight : Sight strain range number values) :
    (Fin names.signals → ℝ) × (Fin names.species → ℝ) × (Fin 3 → ℝ) × (ℝ × ℝ × ℝ) ×
      ℝ × ℝ × (Fin 3 → ℝ) :=
  (sight.reading.c, sight.reading.cell.q, fun i => sight.reading.rod.x i,
    (sight.reading.rod.l, sight.reading.cell.rest.l, sight.share),
    sight.reading.rod.r, sight.reading.cell.mark.divisionLength,
    fun i => sight.reading.cell.mark.anchor i)

open Classical in
/-- What cells read is close where all that varies in it is, and is nowhere near where a property
differs. -/
noncomputable instance : PseudoEMetricSpace (Sight strain range number values) where
  edist a b := if a.reading.cell.mark.property = b.reading.cell.mark.property then
    edist a.coordinates b.coordinates else ⊤
  edist_self a := by simp
  edist_comm a b := by simp only [eq_comm, edist_comm a.coordinates]
  edist_triangle a b c := by
    by_cases first : a.reading.cell.mark.property = b.reading.cell.mark.property
    · by_cases second : b.reading.cell.mark.property = c.reading.cell.mark.property
      · simpa only [first, second, ite_true] using
          edist_triangle a.coordinates b.coordinates c.coordinates
      · simp [second]
    · simp [first]

/-- Cells that read nearly the same have the same properties. -/
theorem property_near (sight : Sight strain range number values) :
    ∀ᶠ near in 𝓝 sight, near.reading.cell.mark.property = sight.reading.cell.mark.property := by
  filter_upwards [Metric.eball_mem_nhds sight one_pos] with near close
  by_contra differs
  rw [Metric.mem_eball, show edist near sight = ⊤ from ite_eq_right differs] at close
  exact absurd close (not_lt.mpr le_top)

/-- The coordinates of what a cell reads vary continuously with it. -/
theorem lipschitz_coordinates :
    LipschitzWith 1 (coordinates (strain := strain) (range := range) (number := number)
      (values := values)) := by
  refine .of_edist_le fun a b => ?_
  change _ ≤ ite _ _ _
  split_ifs
  exacts [le_rfl, le_top]

/-- The lengths of a cell, and what a load leaves of its growth, vary continuously with what it
reads. -/
theorem lipschitz_lengths : LipschitzWith (1 * (1 * (1 * (1 * 1))))
    fun sight : Sight strain range number values =>
      (sight.reading.rod.l, sight.reading.cell.rest.l, sight.share) :=
  LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp lipschitz_coordinates)))

/-- The length at which a cell divides, and the place where its lineage is attached, vary
continuously with what it reads. -/
theorem lipschitz_marks : LipschitzWith (1 * (1 * (1 * (1 * (1 * 1)))))
    fun sight : Sight strain range number values => (sight.reading.cell.mark.divisionLength,
      (fun i => sight.reading.cell.mark.anchor i : Fin 3 → ℝ)) :=
  LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp lipschitz_coordinates))))

/-- **All that a cell can read** is a family of readings of its strain, if there are finitely many
values of a property below any size. -/
theorem reads (finite : ∀ i, ∀ K : ℝ, {a | a ∈ values i ∧ |a| ≤ K}.Finite) :
    strain.Reads range (fun sight : Sight strain range number values => sight.reading)
      (fun sight => sight.colony) fun sight => sight.share where
  radius_eq sight := sight.radius_eq
  pressed_le sight := sight.pressed_le
  share_mem sight := sight.share_mem
  unpressed none sight := sight.unpressed none
  strain_eq a b := a.strain_eq.trans b.strain_eq.symm
  property_near i sight := sight.property_near.mono fun _ same => congrFun same i
  property_finite i K := (finite i K).subset fun _ ⟨sight, small, eq⟩ =>
    eq ▸ ⟨sight.property_mem i, small⟩
  signal_lipschitz k := ((LipschitzWith.eval k).comp
    (LipschitzWith.prod_fst.comp lipschitz_coordinates)).locallyLipschitz
  species_lipschitz s := ((LipschitzWith.eval s).comp (LipschitzWith.prod_fst.comp
    (LipschitzWith.prod_snd.comp lipschitz_coordinates))).locallyLipschitz
  length_lipschitz := (LipschitzWith.prod_fst.comp lipschitz_lengths).locallyLipschitz
  rest_lipschitz := (LipschitzWith.prod_fst.comp
    (LipschitzWith.prod_snd.comp lipschitz_lengths)).locallyLipschitz
  share_lipschitz := (LipschitzWith.prod_snd.comp
    (LipschitzWith.prod_snd.comp lipschitz_lengths)).locallyLipschitz
  place_lipschitz i := ((LipschitzWith.eval i).comp (LipschitzWith.prod_fst.comp
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
      lipschitz_coordinates)))).locallyLipschitz
  radius_lipschitz := (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
      lipschitz_coordinates))))).locallyLipschitz
  divisionLength_lipschitz := (LipschitzWith.prod_fst.comp lipschitz_marks).locallyLipschitz
  anchor_lipschitz i := ((LipschitzWith.eval i).comp
    (LipschitzWith.prod_snd.comp lipschitz_marks)).locallyLipschitz
  levels_nonneg sight := sight.levels_nonneg
  least_radius sight := sight.least_radius
  greatest_radius sight := sight.greatest_radius
  least_property i low low_mem sight := sight.least_property i low low_mem
  greatest_property i high high_mem sight := sight.greatest_property i high high_mem
  place_le sight := sight.place_le
  divisionLength_le bounded sight := sight.divisionLength_le bounded
  anchor_le sight := sight.anchor_le

end Sight

/-! ### One constant for all readings -/

/-- **Larger levels** have larger monomials, up to a multiple. -/
theorem Monomial.exists_total_le {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π] (W : ℝ)
    (list : List (Monomial κ ξ π)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ q y : Document.Quantity κ ξ π → ℝ, 0 ≤ q →
      (∀ v, q v ≤ W * y v) → 0 ≤ y → total list q ≤ D * total list y := by
  let weight (t : Monomial κ ξ π) : ℝ := ∏ v, max 1 W ^ (((t v).untopD 0 : ℚ≥0) : ℝ)
  have weight_nonneg t : 0 ≤ weight t := Finset.prod_nonneg fun v _ =>
    Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨(list.map weight).sum, List.sum_nonneg fun a a_mem => ?_, fun q y q_nonneg below
    y_nonneg => ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp a_mem
    exact weight_nonneg t
  rw [← List.sum_map_mul_right]
  refine List.sum_le_sum fun t t_mem => ?_
  have one : t.value q ≤ weight t * t.value y := by
    unfold value
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ => Real.rpow_nonneg (q_nonneg v) _) fun v _ => ?_
    rw [← Real.mul_rpow (zero_le_one.trans (le_max_left _ _)) (y_nonneg v)]
    exact Real.rpow_le_rpow (q_nonneg v) ((below v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (y_nonneg v))) (NNRat.cast_nonneg _)
  exact one.trans (mul_le_mul_of_nonneg_left (value_le_total y_nonneg t_mem) (weight_nonneg t))

namespace Model

variable {model : Model} {s : Fin model.names.strains}
  {values : Fin model.names.properties → Set ℝ}

/-- A growth with a bound has one for the analysis of rates as well. -/
theorem rise_growth {x : model.names.Bound}
    (bounded : (model.strain s).growthBound (model.rangeOf s) none = some x) :
    (model.strain s).growth = none ∨ model.rise s (model.strain s).growth = x.rise := by
  cases growth : (model.strain s).growth with
  | none => exact .inl rfl
  | some rule =>
    refine .inr ?_
    have found :
        rule.bound ((model.rangeOf s).known none none) = some x := by
      simpa [Strain.growthBound, growth] using bounded
    have more : rule.bound ((model.strain s).rates (model.rangeOf s) none) = some x := by
      refine Expression.bound_mono
        (less := (model.rangeOf s).known none none)
        (more := (model.strain s).rates (model.rangeOf s) none)
        rfl rfl rfl (fun terminal y y_mem => ?_) found
      cases terminal <;> simp_all [Strain.rates, Strain.rules, Range.known]
    simp [rise, more]

/-- **One constant for the growth** of all cells of a strain, whatever they count. -/
theorem exists_growthRate_le
    (sound : (model.strain s).isSound (model.rangeOf s))
    (finite : ∀ i, ∀ K : ℝ, {a | a ∈ values i ∧ |a| ≤ K}.Finite) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) (model.rangeOf s) s values,
      Within (model.rise s (model.strain s).growth) (levels sight.reading sight.colony) K →
        0 ≤ (model.strain s).growthRate sight.reading ∧
        (model.strain s).growthRate sight.reading ≤
          C * total (model.rise s (model.strain s).growth) (levels sight.reading sight.colony) := by
  have bounded : ((model.strain s).growthBound (model.rangeOf s) none).any
      Bound.isNonneg := (Strain.facts sound).growth
  obtain ⟨x, x_eq, sign⟩ := (Option.any_eq_true _ _).mp bounded
  have holds := (Sight.reads (number := s) finite).growthRate (absent := none)
    (by simp) x_eq
  obtain ⟨C, C_nonneg, bound⟩ := holds.rise K
  refine ⟨C, C_nonneg, fun sight within => ⟨holds.nonneg sign sight, ?_⟩⟩
  rcases rise_growth x_eq with none | same
  · simp [Strain.growthRate, none, rise, total]
  · rw [same] at within ⊢
    exact bound sight within

/-- **One constant for a rate** of all cells of a strain, whatever they count. -/
theorem exists_valueOf_le {rule : Option (Rule model.names)} {v : model.names.Quantity}
    (keeps : (model.strain s).keepsNonneg (model.rangeOf s) rule v)
    (finite : ∀ i, ∀ K : ℝ, {a | a ∈ values i ∧ |a| ≤ K}.Finite) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) (model.rangeOf s) s values,
      Within (model.rise s rule) (levels sight.reading sight.colony) K →
        (model.strain s).valueOf sight.reading
            ((model.strain s).growthRate sight.reading * sight.share *
              sight.reading.cell.rest.B) rule ≤
          C * total (model.rise s rule) (levels sight.reading sight.colony) := by
  rcases rule with _ | rule
  · exact ⟨0, le_rfl, fun sight _ => by simp [Strain.valueOf]⟩
  obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp keeps).1
  have holds := (Sight.reads (number := s) finite).valueOf_gain (absent := none)
    (by simp) x_eq
  have same : model.rise s (some rule) = x.rise := by simp [rise, x_eq]
  rw [same]
  obtain ⟨C, C_nonneg, bound⟩ := holds.rise K
  exact ⟨C, C_nonneg, bound⟩

/-- A rule that does not read how fast the cell gains biomass has the same bound among rates. -/
theorem bound_rates {rule : Rule model.names}
    {x : model.names.Bound}
    (bounded : rule.bound ((model.strain s).rules (model.rangeOf s) none) = some x) :
    rule.bound ((model.strain s).rates (model.rangeOf s) none) = some x := by
  refine Expression.bound_mono
    (less := (model.strain s).rules (model.rangeOf s) none)
    (more := (model.strain s).rates (model.rangeOf s) none)
    rfl rfl rfl (fun terminal y y_mem => ?_) bounded
  cases terminal <;> simp_all [Strain.rates, Strain.rules, Range.known]

/-- **One constant for what a rule states** in all cells of a strain, whatever they count. -/
theorem exists_rule_le {rule : Option (Rule model.names)}
    (meets : Strain.meets rule ((model.strain s).rules (model.rangeOf s) none) fun _ => true)
    (finite : ∀ i, ∀ K : ℝ, {a | a ∈ values i ∧ |a| ≤ K}.Finite) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) (model.rangeOf s) s values,
      Within (model.rise s rule) (levels sight.reading sight.colony) K →
        (model.strain s).valueOf sight.reading 0 rule ≤
          C * total (model.rise s rule) (levels sight.reading sight.colony) := by
  cases rule with
  | none => exact ⟨0, le_rfl, fun sight _ => by simp [Strain.valueOf]⟩
  | some rule =>
    obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp meets
    have holds := (Sight.reads (number := s) finite).valueOf (absent := none)
      (by simp) (fun _ => 0) x_eq
    rw [show model.rise s (some rule) = x.rise by simp [rise, bound_rates x_eq]]
    obtain ⟨C, C_nonneg, bound⟩ := holds.rise K
    exact ⟨C, C_nonneg, bound⟩

/-- **One constant for the size of what a rule states** in all cells of a strain, whatever they
count. -/
theorem exists_abs_valueOf_le {rule : Option (Rule model.names)}
    (meets : Strain.meets rule ((model.strain s).rules (model.rangeOf s) none) fun _ => true)
    (finite : ∀ i, ∀ K : ℝ, {a | a ∈ values i ∧ |a| ≤ K}.Finite) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) (model.rangeOf s) s values,
      Within (model.rise s rule ++ model.fall s rule) (levels sight.reading sight.colony) K →
        |(model.strain s).valueOf sight.reading 0 rule| ≤
          C * total (model.rise s rule ++ model.fall s rule)
            (levels sight.reading sight.colony) := by
  cases rule with
  | none => exact ⟨0, le_rfl, fun sight _ => by simp [Strain.valueOf]⟩
  | some rule =>
    obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp meets
    have holds := (Sight.reads (number := s) finite).valueOf (absent := none)
      (by simp) (fun _ => 0) x_eq
    have rise_eq : model.rise s (some rule) = x.rise := by simp [rise, bound_rates x_eq]
    have fall_eq : model.fall s (some rule) = x.fall := by simp [fall, bound_rates x_eq]
    rw [rise_eq, fall_eq]
    obtain ⟨C, C_nonneg, bound⟩ := holds.abs_le (fun sight => sight.levels_nonneg) K
    exact ⟨C, C_nonneg, bound⟩

/-- **One constant for the size of a rate** in all cells of a strain, whatever they count. -/
theorem exists_abs_rate_le {rule : Option (Rule model.names)} {v : model.names.Quantity}
    (keeps : (model.strain s).keepsNonneg (model.rangeOf s) rule v)
    (finite : ∀ i, ∀ K : ℝ, {a | a ∈ values i ∧ |a| ≤ K}.Finite) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) (model.rangeOf s) s values,
      Within (model.rise s rule ++ model.fall s rule) (levels sight.reading sight.colony) K →
        |(model.strain s).valueOf sight.reading
            ((model.strain s).growthRate sight.reading * sight.share *
              sight.reading.cell.rest.B) rule| ≤
          C * total (model.rise s rule ++ model.fall s rule)
            (levels sight.reading sight.colony) := by
  rcases rule with _ | rule
  · exact ⟨0, le_rfl, fun sight _ => by simp [Strain.valueOf]⟩
  obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp keeps).1
  have holds := (Sight.reads (number := s) finite).valueOf_gain (absent := none)
    (by simp) x_eq
  rw [show model.rise s (some rule) = x.rise by simp [rise, x_eq],
    show model.fall s (some rule) = x.fall by simp [fall, x_eq]]
  obtain ⟨C, C_nonneg, bound⟩ := holds.abs_le (fun sight => sight.levels_nonneg) K
  exact ⟨C, C_nonneg, bound⟩

end Model

end MicroSimulator
