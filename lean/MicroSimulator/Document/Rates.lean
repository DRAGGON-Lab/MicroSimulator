module

public import MicroSimulator.Document.Bounded /- production, rise, value_le -/
public import MicroSimulator.Document.Reads /- Strain.Reads -/

/-!
# How fast the cells of a document can grow and make things

`Strain.Reads` proves what the check says of a rule, for a family of readings. Here the family is
all the readings that a cell of a strain can have, `Sight`, so that one constant holds for all of
them: what a rule gives is at most a multiple of the monomials that the check lists for it. The
constant depends on the strain and on the values of the properties, and on a bound of whatever a
monomial hides.

The levels of the cell may be exchanged for larger ones, such as those of the whole colony.
-/

@[expose] public section

namespace MicroSimulator

open Document Monomial

/-! ### The analysis with more known -/

/-- **The analysis finds the same** when more is known of the cell. -/
theorem Expression.bound_mono {κ ξ π : Type*} [DecidableEq κ] [DecidableEq ξ] [Fintype κ]
    [Fintype ξ] {less more : Known κ ξ π} (signal : more.signal = less.signal)
    (species : more.species = less.species) (property : more.property = less.property)
    (cell : ∀ terminal x, less.cell terminal = some x → more.cell terminal = some x)
    {e : Expression κ ξ π} {x : Bound κ ξ} (bounded : e.bound less = some x) :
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

/-- **What a cell of a strain can read**, with one value of each property, in a colony that reaches
as far as `colony`. -/
structure Sight {names : Vocabulary} (strain : Strain names) (pressed : Bool)
    (number : Fin names.strains) (property : Fin names.properties → ℝ) where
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
  unpressed : pressed = false → reading.rod.l = reading.cell.rest.l ∧ share = 1
  /-- the cell is of the strain with this number -/
  strain_eq : reading.cell.mark.strain = number
  /-- the cell has these properties -/
  property_eq : reading.cell.mark.property = property
  /-- no level is negative -/
  levels_nonneg : 0 ≤ levels reading colony
  /-- the cell is not thinner than its strain -/
  least_radius : (strain.leastRadius : ℝ) ≤ reading.rod.r
  /-- the cell is not thicker than its strain -/
  greatest_radius : reading.rod.r ≤ strain.greatestRadius
  /-- the cell lies no farther out than the colony reaches -/
  place_le : ∀ i, |reading.rod.x i| ≤ colony
  /-- a length at which the cell divides that has a bound is within the reach of the colony -/
  divisionLength_le : strain.HoldsDivisionLength → |reading.cell.mark.divisionLength| ≤ colony

namespace Sight

variable {names : Vocabulary} {strain : Strain names} {pressed : Bool}
  {number : Fin names.strains} {property : Fin names.properties → ℝ}

/-- What varies in what a cell reads, as a point of a product of spaces. -/
def coordinates (sight : Sight strain pressed number property) :
    (Fin names.signals → ℝ) × (Fin names.species → ℝ) × (Fin 3 → ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ :=
  (sight.reading.c, sight.reading.cell.q, fun i => sight.reading.rod.x i,
    (sight.reading.rod.l, sight.reading.cell.rest.l, sight.share),
    sight.reading.rod.r, sight.reading.cell.mark.divisionLength)

/-- What cells read is close where all that varies in it is. -/
noncomputable instance : PseudoEMetricSpace (Sight strain pressed number property) :=
  .induced coordinates inferInstance

/-- The coordinates of what a cell reads vary continuously with it. -/
theorem lipschitz_coordinates :
    LipschitzWith 1 (coordinates (strain := strain) (pressed := pressed) (number := number)
      (property := property)) :=
  .of_edist_le fun _ _ => le_rfl

/-- The lengths of a cell, and what a load leaves of its growth, vary continuously with what it
reads. -/
theorem lipschitz_lengths : LipschitzWith (1 * (1 * (1 * (1 * 1))))
    fun sight : Sight strain pressed number property =>
      (sight.reading.rod.l, sight.reading.cell.rest.l, sight.share) :=
  LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp lipschitz_coordinates)))

/-- **All that a cell can read** is a family of readings of its strain. -/
theorem reads (least : ∀ i, ∀ low ∈ strain.leastProperty i, (low : ℝ) ≤ property i)
    (greatest : ∀ i, ∀ high ∈ strain.greatestProperty i, property i ≤ high) :
    strain.Reads pressed (fun sight : Sight strain pressed number property => sight.reading)
      (fun sight => sight.colony) fun sight => sight.share where
  radius_eq sight := sight.radius_eq
  pressed_le sight := sight.pressed_le
  share_mem sight := sight.share_mem
  unpressed none sight := sight.unpressed none
  strain_eq a b := a.strain_eq.trans b.strain_eq.symm
  property_eq i a b := by rw [a.property_eq, b.property_eq]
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
  divisionLength_lipschitz := (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
      lipschitz_coordinates))))).locallyLipschitz
  levels_nonneg sight := sight.levels_nonneg
  least_radius sight := sight.least_radius
  greatest_radius sight := sight.greatest_radius
  least_property i low low_mem sight := by
    rw [sight.property_eq]
    exact least i low low_mem
  greatest_property i high high_mem sight := by
    rw [sight.property_eq]
    exact greatest i high high_mem
  place_le sight := sight.place_le
  divisionLength_le bounded sight := sight.divisionLength_le bounded

end Sight

/-! ### One constant for all readings -/

/-- **Larger levels** have larger monomials, up to a multiple. -/
theorem Monomial.exists_total_le {κ ξ : Type*} [Fintype κ] [Fintype ξ] (W : ℝ)
    (list : List (Monomial κ ξ)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ q y : Document.Quantity κ ξ → ℝ, 0 ≤ q →
      (∀ v, q v ≤ W * y v) → 0 ≤ y → total list q ≤ D * total list y := by
  let weight (t : Monomial κ ξ) : ℝ := ∏ v, max 1 W ^ (((t v).untopD 0 : ℚ≥0) : ℝ)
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

variable {model : Model} {s : Fin model.names.strains} {property : Fin model.names.properties → ℝ}

/-- A growth with a bound has one for the analysis of rates as well. -/
theorem rise_growth {x : Bound (Fin model.names.signals) (Fin model.names.species)}
    (bounded : (model.strain s).growthBound model.mechanics.enabled none = some x) :
    (model.strain s).growth = none ∨ model.rise s (model.strain s).growth = x.rise := by
  cases growth : (model.strain s).growth with
  | none => exact .inl rfl
  | some rule =>
    refine .inr ?_
    have found :
        rule.bound ((model.strain s).known model.mechanics.enabled none none) = some x := by
      simpa [Strain.growthBound, growth] using bounded
    have more : rule.bound ((model.strain s).rates model.mechanics.enabled none) = some x := by
      refine Expression.bound_mono
        (less := (model.strain s).known model.mechanics.enabled none none)
        (more := (model.strain s).rates model.mechanics.enabled none)
        rfl rfl rfl (fun terminal y y_mem => ?_) found
      cases terminal <;> simp_all [Strain.rates, Strain.rules, Strain.known]
    simp [rise, more]

/-- **One constant for the growth** of all cells of a strain with the same properties. -/
theorem exists_growthRate_le
    (sound : (model.strain s).isSound model.mechanics.enabled model.environment.removal)
    (least : ∀ i, ∀ low ∈ (model.strain s).leastProperty i, (low : ℝ) ≤ property i)
    (greatest : ∀ i, ∀ high ∈ (model.strain s).greatestProperty i, property i ≤ high) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) model.mechanics.enabled s property,
      Within (model.rise s (model.strain s).growth) (levels sight.reading sight.colony) K →
        0 ≤ (model.strain s).growthRate sight.reading ∧
        (model.strain s).growthRate sight.reading ≤
          C * total (model.rise s (model.strain s).growth) (levels sight.reading sight.colony) := by
  have bounded : ((model.strain s).growthBound model.mechanics.enabled none).any
      Bound.isNonneg := by
    simp only [Strain.isSound, Bool.and_eq_true] at sound
    exact sound.1.1.1.1.1.1.1
  obtain ⟨x, x_eq, sign⟩ := (Option.any_eq_true _ _).mp bounded
  have holds := (Sight.reads (number := s) least greatest).growthRate (absent := none)
    (by simp) x_eq
  obtain ⟨C, C_nonneg, bound⟩ := holds.rise K
  refine ⟨C, C_nonneg, fun sight within => ⟨holds.nonneg sign sight, ?_⟩⟩
  rcases rise_growth x_eq with none | same
  · simp [Strain.growthRate, none, rise, total]
  · rw [same] at within ⊢
    exact bound sight within

/-- **One constant for a rate** of all cells of a strain with the same properties. -/
theorem exists_valueOf_le {rule : Option (Rule model.names)} {v : model.names.Quantity}
    (keeps : (model.strain s).keepsNonneg model.mechanics.enabled rule v)
    (least : ∀ i, ∀ low ∈ (model.strain s).leastProperty i, (low : ℝ) ≤ property i)
    (greatest : ∀ i, ∀ high ∈ (model.strain s).greatestProperty i, property i ≤ high) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) model.mechanics.enabled s property,
      Within (model.rise s rule) (levels sight.reading sight.colony) K →
        (model.strain s).valueOf sight.reading
            ((model.strain s).growthRate sight.reading * sight.share *
              sight.reading.cell.rest.B) rule ≤
          C * total (model.rise s rule) (levels sight.reading sight.colony) := by
  rcases rule with _ | rule
  · exact ⟨0, le_rfl, fun sight _ => by simp [Strain.valueOf]⟩
  obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp keeps).1
  have holds := (Sight.reads (number := s) least greatest).valueOf_gain (absent := none)
    (by simp) x_eq
  have same : model.rise s (some rule) = x.rise := by simp [rise, x_eq]
  rw [same]
  obtain ⟨C, C_nonneg, bound⟩ := holds.rise K
  exact ⟨C, C_nonneg, bound⟩

/-- A rule that does not read how fast the cell gains biomass has the same bound among rates. -/
theorem bound_rates {rule : Rule model.names}
    {x : Bound (Fin model.names.signals) (Fin model.names.species)}
    (bounded : rule.bound ((model.strain s).rules model.mechanics.enabled none) = some x) :
    rule.bound ((model.strain s).rates model.mechanics.enabled none) = some x := by
  refine Expression.bound_mono
    (less := (model.strain s).rules model.mechanics.enabled none)
    (more := (model.strain s).rates model.mechanics.enabled none)
    rfl rfl rfl (fun terminal y y_mem => ?_) bounded
  cases terminal <;> simp_all [Strain.rates, Strain.rules, Strain.known]

/-- **The rules of motion of a sound strain have bounds**: the speed at which its cells swim, and
the rate at which they tumble. -/
theorem _root_.MicroSimulator.Document.Strain.meets_motility
    (sound : (model.strain s).isSound model.mechanics.enabled model.environment.removal) :
    Strain.meets (model.strain s).swimming
        ((model.strain s).rules model.mechanics.enabled none) (fun _ => true) ∧
      Strain.meets (model.strain s).tumbling
        ((model.strain s).rules model.mechanics.enabled none) fun _ => true := by
  simp only [Strain.isSound, Bool.and_eq_true, List.all_cons, List.all_nil] at sound
  exact ⟨sound.2.1, sound.2.2.1⟩

/-- **One constant for the size of what a rule states** in cells of a strain with the same
properties. -/
theorem exists_abs_valueOf_le {rule : Option (Rule model.names)}
    (meets : Strain.meets rule ((model.strain s).rules model.mechanics.enabled none) fun _ => true)
    (least : ∀ i, ∀ low ∈ (model.strain s).leastProperty i, (low : ℝ) ≤ property i)
    (greatest : ∀ i, ∀ high ∈ (model.strain s).greatestProperty i, property i ≤ high) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ sight : Sight (model.strain s) model.mechanics.enabled s property,
      Within (model.rise s rule ++ model.fall s rule) (levels sight.reading sight.colony) K →
        |(model.strain s).valueOf sight.reading 0 rule| ≤
          C * total (model.rise s rule ++ model.fall s rule)
            (levels sight.reading sight.colony) := by
  cases rule with
  | none => exact ⟨0, le_rfl, fun sight _ => by simp [Strain.valueOf]⟩
  | some rule =>
    obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp meets
    have holds := (Sight.reads (number := s) least greatest).valueOf (absent := none)
      (by simp) (fun _ => 0) x_eq
    have rise_eq : model.rise s (some rule) = x.rise := by simp [rise, bound_rates x_eq]
    have fall_eq : model.fall s (some rule) = x.fall := by simp [fall, bound_rates x_eq]
    rw [rise_eq, fall_eq]
    obtain ⟨C, C_nonneg, forward⟩ := holds.rise K
    obtain ⟨D, D_nonneg, backward⟩ := holds.fall K
    refine ⟨C + D, add_nonneg C_nonneg D_nonneg, fun sight within => ?_⟩
    have ahead := forward sight fun t t_mem => within t (List.mem_append_left _ t_mem)
    have behind := backward sight fun t t_mem => within t (List.mem_append_right _ t_mem)
    have rises := total_nonneg (list := x.rise) sight.levels_nonneg
    have falls := total_nonneg (list := x.fall) sight.levels_nonneg
    have split : total (x.rise ++ x.fall) (levels sight.reading sight.colony) =
        total x.rise (levels sight.reading sight.colony) +
          total x.fall (levels sight.reading sight.colony) := by
      simp [total]
    rw [split]
    have := mul_nonneg C_nonneg rises
    have := mul_nonneg C_nonneg falls
    have := mul_nonneg D_nonneg rises
    have := mul_nonneg D_nonneg falls
    exact abs_le'.mpr ⟨by linarith, by linarith⟩

end Model

end MicroSimulator
