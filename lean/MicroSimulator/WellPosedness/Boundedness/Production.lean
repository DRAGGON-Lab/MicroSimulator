module

public import MicroSimulator.Mechanics.PushedColony /- Contacts.exists_norm_drift_le -/
public import MicroSimulator.WellPosedness.Boundedness.Quantities /- quantities -/
public import MicroSimulator.WellPosedness.Equations.AnsweringFlow /- standing, solves_iff -/
public import MicroSimulator.WellPosedness.Equations.Moves /- drifting, swimmingOf -/

/-!
# What a colony produces at an instant

For each quantity there is one inequality: what the colony produces of it at an instant
is at most a multiple of the monomials that `Model.production` lists for it, taken of the
quantities themselves.

* A cell of rate `g` lengthens by `g L`: `exists_length_le`.
* The colony gains the biomass `∑ g B`: `exists_gain_le`.
* Its cells swim at the speed `w`, and spread it by at most `|w|`: `exists_swimming_le`.
* The rule of a species gives `e`: `exists_expression_le`.
* The cells release `∑ max(e, 0)` of a signal: `exists_release_le`.
* The reactions `j` in a cell add `νⱼ` to a pool at the rates `aⱼ`, so `∑ νⱼ aⱼ` on average:
  `exists_reacting_le`.
* Its cells are pushed and carried at the speeds `v`: `exists_drifting_le`.

Each holds with one constant for all colonies in range, and for a bound `K` of what the monomials
hide.

A colony that pushes spreads. The force on a cell is at most a multiple of one more than how far out
the colony lies and how many cells it has, and both are at most a multiple of its reach. A cell that
swims adds at most three times the speed at which it does. These are the speeds that `Model.spread`
counts. The fluid adds at most three times its own speed. Where the ports alone drive it, that has a
bound. Where it answers the cells, each cell pushes it by at most its drag times such a speed, and
the drag is at most a multiple of the biomass. So the reach grows no faster than a multiple of these
speeds, and of their product with the biomass where the flow answers. That is what
`Model.production` counts for a model with mechanics, and `Model.exists_drifting_le` proves it.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator

open Document Monomial

/-- Finitely many constants have one above them all. -/
private theorem exists_constant {α : Type*} {S : Set α} (finite : S.Finite) {P : α → ℝ → Prop}
    (each : ∀ a ∈ S, ∃ C : ℝ, 0 ≤ C ∧ P a C) (mono : ∀ a C D, C ≤ D → P a C → P a D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ S, P a C := by
  classical
  choose! C C_nonneg holds using each
  refine ⟨∑ a ∈ finite.toFinset, C a, Finset.sum_nonneg fun a a_mem =>
    C_nonneg a (finite.mem_toFinset.mp a_mem), fun a a_mem => mono a _ _ ?_ (holds a a_mem)⟩
  exact Finset.single_le_sum (fun b b_mem => C_nonneg b (finite.mem_toFinset.mp b_mem))
    (finite.mem_toFinset.mpr a_mem)

namespace Model

variable {model : Model} {limits : model.Limits} {reach : ℝ} {now : model.Posture}

variable (limits)

/-- **One constant for all cells in range.** What a cell has of its reading, and of what a load
leaves of its growth, is at most a multiple of monomials of the quantities, if it is one of the
same monomials of what the cell reads. Of the counts it is the cell's own that matter. -/
private theorem exists_value_le_of_cell (sound : model.isSound)
    (value : Fin model.names.strains → model.names.Reading → ℝ → ℝ)
    (list : Fin model.names.strains →
      List model.names.Monomial)
    (each : ∀ K : ℝ, ∀ s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ sight : Sight (model.strain s) (model.rangeOf s) s limits.values,
        Within (list s) (levels sight.reading sight.colony) K →
          value s sight.reading sight.share ≤
            C * total (list s) (levels sight.reading sight.colony)) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now) (i : now.alive),
      Within (list (now.cell i).mark.strain) (quantitiesOf now.toState reach i) K →
        value (now.cell i).mark.strain (model.reading now i) (model.shareOf now i) ≤
          C * total (list (now.cell i).mark.strain) (quantitiesOf now.toState reach i) := by
  obtain ⟨W, one_le, read_le⟩ := exists_read_le sound limits
  have W_nonneg : 0 ≤ W := zero_le_one.trans one_le
  obtain ⟨C, C_nonneg, bound⟩ := exists_constant (Set.finite_univ (α := Fin model.names.strains))
    (P := fun s C => ∀ sight : Sight (model.strain s) (model.rangeOf s) s limits.values,
      Within (list s) (levels sight.reading sight.colony) (W * K) →
        value s sight.reading sight.share ≤
          C * total (list s) (levels sight.reading sight.colony))
    (fun s _ => each (W * K) s)
    (fun s C D le holds sight within => (holds sight within).trans
      (mul_le_mul_of_nonneg_right le (total_nonneg sight.levels_nonneg)))
  obtain ⟨D, D_nonneg, larger⟩ := exists_constant (Set.finite_univ (α := Fin model.names.strains))
    (P := fun s D => ∀ q y : model.names.Quantity → ℝ, 0 ≤ q → (∀ v, q v ≤ W * y v) → 0 ≤ y →
      total (list s) q ≤ D * total (list s) y)
    (fun s _ => exists_total_le W _)
    (fun s C D le holds q y q_nonneg below y_nonneg => (holds q y q_nonneg below y_nonneg).trans
      (mul_le_mul_of_nonneg_right le (total_nonneg y_nonneg)))
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun reach now range bears i within => ?_⟩
  have below := range.levels_le bears one_le read_le i
  refine (bound _ trivial (range.sight bears i) fun t t_mem v hidden =>
    (below v).trans (mul_le_mul_of_nonneg_left (within t t_mem v hidden) W_nonneg)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (larger _ trivial _ _ (range.sight bears i).levels_nonneg
    below (range.quantitiesOf_nonneg i)) C_nonneg

/-- **One constant for all cells in range**, for the quantities of the colony. -/
private theorem exists_value_le (sound : model.isSound)
    (value : Fin model.names.strains → model.names.Reading → ℝ → ℝ)
    (list : Fin model.names.strains →
      List model.names.Monomial)
    (each : ∀ K : ℝ, ∀ s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ sight : Sight (model.strain s) (model.rangeOf s) s limits.values,
        Within (list s) (levels sight.reading sight.colony) K →
          value s sight.reading sight.share ≤
            C * total (list s) (levels sight.reading sight.colony)) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now) (i : now.alive),
      Within (list (now.cell i).mark.strain) (quantities now.toState reach) K →
        value (now.cell i).mark.strain (model.reading now i) (model.shareOf now i) ≤
          C * total (list (now.cell i).mark.strain) (quantities now.toState reach) := by
  obtain ⟨C, C_nonneg, bound⟩ := exists_value_le_of_cell limits sound value list each K
  refine ⟨C, C_nonneg, fun reach now range bears i within =>
    (bound reach now range bears i fun t t_mem v hidden =>
      (quantitiesOf_le _ _ i v).trans (within t t_mem v hidden)).trans
        (mul_le_mul_of_nonneg_left (total_mono _ (range.quantitiesOf_nonneg i)
          (quantitiesOf_le _ _ i)) C_nonneg)⟩

/-- **One constant for the growth of all cells in range**, for what each cell sees. -/
theorem exists_growth_le_of_cell (sound : model.isSound) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now)
      (i : now.alive),
      Within (model.growthRise (now.cell i).mark.strain)
          (quantitiesOf now.toState reach i) K →
        model.growing now i ≤
          C * total (model.growthRise (now.cell i).mark.strain)
            (quantitiesOf now.toState reach i) :=
  exists_value_le_of_cell limits sound
    (fun s reading share => (model.strain s).growthRate reading * share)
    (fun s => model.growthRise s) (fun K s => by
      obtain ⟨C, C_nonneg, bound⟩ := exists_growthRate_le (isSound_strain sound s)
        limits.finite K
      refine ⟨C, C_nonneg, fun sight within => ?_⟩
      obtain ⟨nonneg, le⟩ := bound sight within
      exact (mul_le_of_le_one_right nonneg sight.share_mem.2).trans le) K

/-- **One constant for the growth of all cells in range.** -/
theorem exists_growth_le (sound : model.isSound) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now)
      (i : now.alive),
      Within (model.growthRise (now.cell i).mark.strain)
          (quantities now.toState reach) K →
        model.growing now i ≤
          C * total (model.growthRise (now.cell i).mark.strain)
            (quantities now.toState reach) :=
  exists_value_le limits sound
    (fun s reading share => (model.strain s).growthRate reading * share)
    (fun s => model.growthRise s) (fun K s => by
      obtain ⟨C, C_nonneg, bound⟩ := exists_growthRate_le (isSound_strain sound s)
        limits.finite K
      refine ⟨C, C_nonneg, fun sight within => ?_⟩
      obtain ⟨nonneg, le⟩ := bound sight within
      exact (mul_le_of_le_one_right nonneg sight.share_mem.2).trans le) K

/-- **One constant for a rate of all cells in range.** -/
theorem exists_rate_le (sound : model.isSound)
    (rule : Fin model.names.strains → Option (Rule model.names)) (v : model.names.Quantity)
    (keeps : ∀ s, (model.strain s).keepsNonneg (model.rangeOf s) (rule s) v) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now)
      (i : now.alive),
      Within (model.rise (now.cell i).mark.strain (rule (now.cell i).mark.strain))
          (quantities now.toState reach) K →
        (model.strainOf now i).valueOf (model.reading now i)
            (model.growing now i * (now.cell i).rest.B)
            (rule (now.cell i).mark.strain) ≤
          C * total (model.rise (now.cell i).mark.strain (rule (now.cell i).mark.strain))
            (quantities now.toState reach) :=
  exists_value_le limits sound
    (fun s reading share => (model.strain s).valueOf reading
      ((model.strain s).growthRate reading * share * reading.cell.rest.B) (rule s))
    (fun s => model.rise s (rule s)) (fun K s => exists_valueOf_le (keeps s) limits.finite K) K

/-! ### The inequalities -/

/-- What a strain adds to a production, times a quantity, is at most a multiple of the
production. -/
private theorem exists_part_le (list : Fin model.names.strains →
      List model.names.Monomial)
    (v w : model.names.Quantity) (subset : ∀ s, (list s).map (· + of w) ⊆ model.production v)
    (K : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s, ∀ q, 0 ≤ q → Within (model.production v) q K →
      total (list s) q * q w ≤ D * total (model.production v) q := by
  obtain ⟨D, D_nonneg, bound⟩ := exists_constant (Set.finite_univ (α := Fin model.names.strains))
    (P := fun s D => ∀ q, 0 ≤ q → Within (model.production v) q K →
      total (list s) q * q w ≤ D * total (model.production v) q)
    (fun s _ => by
      obtain ⟨C, C_nonneg, product⟩ := exists_total_mul_le (list s) w K
      obtain ⟨D, D_nonneg, longer⟩ := exists_total_le_of_subset (subset s)
      refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun q q_nonneg within => ?_⟩
      rw [mul_assoc]
      exact (product q q_nonneg (within.of_subset (subset s))).trans
        (mul_le_mul_of_nonneg_left (longer q q_nonneg) C_nonneg))
    (fun s C D le holds q q_nonneg within => (holds q q_nonneg within).trans
      (mul_le_mul_of_nonneg_right le (total_nonneg q_nonneg)))
  exact ⟨D, D_nonneg, fun s => bound s trivial⟩

/-- A list that hides something hides it in the products with a quantity. -/
private theorem within_of_map {list : List model.names.Monomial} {v w : model.names.Quantity}
    (subset : list.map (· + of w) ⊆ model.production v) {q : model.names.Quantity → ℝ} {K : ℝ}
    (within : Within (model.production v) q K) : Within list q K :=
  fun t t_mem u hidden => within _ (subset (List.mem_map_of_mem t_mem)) u
    (by rw [Pi.add_apply, hidden, WithTop.top_add])

/-- **The cells lengthen** no faster than the check says. -/
theorem exists_length_le (sound : model.isSound) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .length) (quantities now.toState reach) K → ∀ i : now.alive,
        model.growing now i * (now.cell i).rest.L ≤
          C * total (model.production .length) (quantities now.toState reach) := by
  obtain ⟨C, C_nonneg, growth⟩ := exists_growth_le limits sound K
  have subset s : (model.growthRise s).map (· + of .length) ⊆
      model.production .length := fun t t_mem =>
    List.mem_flatMap.mpr ⟨s, List.mem_finRange s, t_mem⟩
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ .length .length subset K
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun reach now range bears within i => ?_⟩
  have L_le : (now.cell i).rest.L ≤ quantities now.toState reach .length :=
    (le_abs_self _).trans (norm_le_pi_norm (fun i => (now.cell i).rest.L) i)
  have rate := growth reach now range bears i (within_of_map (subset _) within)
  calc _ ≤ C * total _ (quantities now.toState reach) * quantities now.toState reach .length :=
        mul_le_mul rate L_le (now.cell i).rest.L_pos.le
          (mul_nonneg C_nonneg (total_nonneg range.quantities_nonneg))
    _ = C * (total _ (quantities now.toState reach) * quantities now.toState reach .length) :=
        mul_assoc _ _ _
    _ ≤ C * (D * _) := mul_le_mul_of_nonneg_left
        (part _ _ range.quantities_nonneg within) C_nonneg
    _ = _ := (mul_assoc _ _ _).symm

/-- What the biomass grows with is part of what the reach grows with. -/
theorem increase_subset : model.production .biomass ⊆ model.production .colony :=
  List.subset_append_left _ _

/-- So the reach grows with no less. -/
theorem total_increase_le {q : model.names.Quantity → ℝ} (q_nonneg : 0 ≤ q) :
    total (model.production .biomass) q ≤ total (model.production .colony) q := by
  change total model.increase q ≤ total (model.increase ++ _) q
  unfold total
  rw [List.map_append, List.sum_append]
  exact le_add_of_nonneg_right (total_nonneg q_nonneg)

/-- **The colony gains biomass** no faster than the check says. -/
theorem exists_gain_le (sound : model.isSound) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .biomass) (quantities now.toState reach) K →
        ∑ i, model.growing now i * (now.cell i).rest.B ≤
          C * total (model.production .biomass) (quantities now.toState reach) := by
  obtain ⟨C, C_nonneg, growth⟩ := exists_growth_le limits sound K
  have subset s : (model.growthRise s).map (· + of .biomass) ⊆
      model.production .biomass := fun t t_mem =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, t_mem⟩)
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ .biomass .biomass subset K
  refine ⟨C * (model.names.strains * D), by positivity, fun reach now range bears within => ?_⟩
  set y := quantities now.toState reach
  have y_nonneg : 0 ≤ y := range.quantities_nonneg
  let sum := ∑ s, total (model.growthRise s) y
  have each (i : now.alive) : model.growing now i ≤ C * sum :=
    (growth reach now range bears i (within_of_map (subset _) within)).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun s => total (model.growthRise s) y)
        (fun s _ => total_nonneg y_nonneg) (Finset.mem_univ _)) C_nonneg)
  have parts : sum * now.biomass ≤
      model.names.strains * (D * total (model.production .biomass) y) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => part s y y_nonneg within).trans_eq ?_
    simp
  calc _ ≤ ∑ i, C * sum * (now.cell i).rest.B := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (each i) (now.cell i).rest.B_pos.le
    _ = C * (sum * now.biomass) := by
        rw [← Finset.mul_sum, mul_assoc]
        rfl
    _ ≤ C * (model.names.strains * (D * total (model.production .biomass) y)) :=
        mul_le_mul_of_nonneg_left parts C_nonneg
    _ = _ := by ring

/-- **Cells swim** no faster than the check says. -/
theorem exists_swimming_le (sound : model.isSound) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within model.spread (quantities now.toState reach) K → ∀ i : now.alive,
        |swimmingOf now i| ≤ C * total model.spread (quantities now.toState reach) := by
  let list (s : Fin model.names.strains) := model.rise s (model.strain s).swimming ++
    model.fall s (model.strain s).swimming
  obtain ⟨C, C_nonneg, speed⟩ := exists_value_le limits sound
    (fun s reading _ => |(model.strain s).valueOf reading 0 (model.strain s).swimming|) list
    (fun K s => exists_abs_valueOf_le (Strain.facts (isSound_strain sound s)).swimming
      limits.finite K) K
  have subset s : list s ⊆ model.spread := fun t t_mem =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, t_mem⟩)
  obtain ⟨D, D_nonneg, part⟩ := exists_constant (Set.finite_univ (α := Fin model.names.strains))
    (P := fun s D => ∀ q, 0 ≤ q → total (list s) q ≤ D * total model.spread q)
    (fun s _ => exists_total_le_of_subset (subset s))
    (fun s C D le holds q q_nonneg => (holds q q_nonneg).trans
      (mul_le_mul_of_nonneg_right le (total_nonneg q_nonneg)))
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun reach now range bears within i => ?_⟩
  rw [mul_assoc]
  exact (speed reach now range bears i (within.of_subset (subset _))).trans
    (mul_le_mul_of_nonneg_left (part _ trivial _ range.quantities_nonneg) C_nonneg)

/-- A particle has a biomass of at least that of a sphere of the least radius. -/
theorem le_B_particleRod (m : Fin model.names.strains) (x : ℝ³) :
    2 * Real.pi * limits.thinnest ^ 3 ≤ (model.particleRod m x).B :=
  Rod.le_B _ limits.thinnest_pos.le
    ((limits.thinnest_le_radius m).trans_eq (model.r_particleRod m x).symm)

/-- A cell has at most the biomass of its colony. -/
theorem B_le_biomass {state : model.State} (i : state.alive) :
    (state.cell i).rest.B ≤ state.biomass :=
  Finset.single_le_sum (f := fun i => (state.cell i).rest.B)
    (fun i _ => (state.cell i).rest.B_pos.le) (Finset.mem_univ i)

/-- **Cells shed** no faster than the check says. -/
theorem exists_shedding_le (sound : model.isSound)
    (m : Fin model.names.strains) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .biomass) (quantities now.toState reach) K → ∀ i : now.alive,
        model.shedding now i m ≤
          C * total (model.production .biomass) (quantities now.toState reach) := by
  obtain ⟨C, C_nonneg, rate⟩ := exists_value_le limits sound
    (fun s reading _ => (model.strain s).valueOf reading 0 ((model.strain s).shedding m))
    (fun s => model.rise s ((model.strain s).shedding m))
    (fun K s => exists_rule_le ((Strain.facts (isSound_strain sound s)).shedding m)
      limits.finite K) K
  have subset s : (model.rise s ((model.strain s).shedding m)).map (· + of .biomass) ⊆
      model.production .biomass := fun t t_mem =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
      List.mem_flatMap.mpr ⟨m, List.mem_finRange m, t_mem⟩⟩)
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ .biomass .biomass subset K
  have thin := limits.thinnest_pos
  set B₀ := 2 * Real.pi * limits.thinnest ^ 3
  have B₀_pos : 0 < B₀ := by positivity
  refine ⟨C * D / B₀, by positivity, fun reach now range bears within i => ?_⟩
  set y := quantities now.toState reach
  have y_nonneg : 0 ≤ y := range.quantities_nonneg
  set T := total (model.rise (now.cell i).mark.strain
    ((model.strain (now.cell i).mark.strain).shedding m)) y
  have T_nonneg : 0 ≤ T := total_nonneg y_nonneg
  have value : max ((model.strainOf now i).valueOf (model.reading now i) 0
      ((model.strainOf now i).shedding m)) 0 ≤ C * T :=
    max_le (rate reach now range bears i (within_of_map (subset _) within)) (by positivity)
  have share : (now.cell i).rest.B / (model.particleRod m 0).B ≤ now.biomass / B₀ :=
    div_le_div₀ (y_nonneg .biomass) (B_le_biomass i) B₀_pos (le_B_particleRod limits m 0)
  have product : T * now.biomass ≤ D * total (model.production .biomass) y :=
    part _ y y_nonneg within
  calc _ ≤ C * T * (now.biomass / B₀) := mul_le_mul value share
        (div_nonneg (now.cell i).rest.B_pos.le (model.particleRod m 0).B_pos.le) (by positivity)
    _ = C / B₀ * (T * now.biomass) := by ring
    _ ≤ C / B₀ * (D * total (model.production .biomass) y) :=
        mul_le_mul_of_nonneg_left product (by positivity)
    _ = _ := by ring

/-- A quantity whose monomials read only what is at most `K` is bounded. -/
theorem exists_total_le_of_le {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π]
    (list : List (Monomial κ ξ π)) (K : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : Document.Quantity κ ξ π → ℝ, 0 ≤ q →
      (∀ t ∈ list, ∀ w, t w ≠ 0 → q w ≤ K) → total list q ≤ D := by
  let bound (t : Monomial κ ξ π) : ℝ := ∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)
  have bound_nonneg t : 0 ≤ bound t := Finset.prod_nonneg fun w _ =>
    Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨(list.map bound).sum, List.sum_nonneg (by simpa using fun t _ => bound_nonneg t),
    fun q q_nonneg le => List.sum_le_sum fun t t_mem => ?_⟩
  refine Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg (q_nonneg w) _) fun w _ => ?_
  by_cases absent : t w = 0
  · simp [absent]
  · exact Real.rpow_le_rpow (q_nonneg w) ((le t t_mem w absent).trans (le_max_right _ _))
      (NNRat.cast_nonneg _)

/-- **One bound for all cells** of a colony whose quantities are at most `K`, where a multiple of
monomials bounds each. -/
private theorem exists_size_le_of (sound : model.isSound)
    (value : Fin model.names.strains → model.names.Reading → ℝ → ℝ)
    (list : Fin model.names.strains → List model.names.Monomial)
    (each : ∀ K : ℝ, ∀ s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ sight : Sight (model.strain s) (model.rangeOf s) s limits.values,
        Within (list s) (levels sight.reading sight.colony) K →
          value s sight.reading sight.share ≤
            C * total (list s) (levels sight.reading sight.colony)) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      (∀ v, quantities now.toState reach v ≤ K) → ∀ i,
        value (now.cell i).mark.strain (model.reading now i) (model.shareOf now i) ≤ Λ := by
  obtain ⟨C, C_nonneg, rate⟩ := exists_value_le limits sound value list each K
  choose D D_nonneg small using fun s => exists_total_le_of_le (list s) K
  refine ⟨C * ∑ s, D s, mul_nonneg C_nonneg (Finset.sum_nonneg fun s _ => D_nonneg s),
    fun reach now range bears le i => ?_⟩
  refine (rate reach now range bears i fun _ _ v _ => le v).trans
    (mul_le_mul_of_nonneg_left ?_ C_nonneg)
  exact (small _ _ range.quantities_nonneg fun _ _ w _ => le w).trans
    (Finset.single_le_sum (fun s _ => D_nonneg s) (Finset.mem_univ _))

/-- **One bound for what a rule states** in all cells of a colony whose quantities are at most
`K`. -/
private theorem exists_size_le (sound : model.isSound)
    (rule : Fin model.names.strains → Option (Rule model.names))
    (meets : ∀ s, Strain.meets (rule s) ((model.strain s).rules (model.rangeOf s) none)
      fun _ => true) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      (∀ v, quantities now.toState reach v ≤ K) → ∀ i,
        (model.strainOf now i).valueOf (model.reading now i) 0
          (rule (now.cell i).mark.strain) ≤ Λ :=
  exists_size_le_of limits sound (fun s reading _ => (model.strain s).valueOf reading 0 (rule s))
    (fun s => model.rise s (rule s)) (fun K s => exists_rule_le (meets s) limits.finite K) K

/-- **One bound for how fast cells grow and make or lose a species**, for all cells of a colony
whose quantities are at most `K`. -/
theorem exists_making_le (sound : model.isSound) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      (∀ v, quantities now.toState reach v ≤ K) → ∀ i, model.growing now i ≤ Λ ∧
        ∀ s, |(model.strainOf now i).valueOf (model.reading now i)
          (model.growing now i * (now.cell i).rest.B)
            ((model.strainOf now i).expression s)| ≤ Λ := by
  obtain ⟨G, G_nonneg, grows⟩ := exists_size_le_of limits sound
    (fun s reading share => (model.strain s).growthRate reading * share)
    (fun s => model.growthRise s) (fun K s => by
      obtain ⟨C, C_nonneg, bound⟩ := exists_growthRate_le (isSound_strain sound s)
        limits.finite K
      refine ⟨C, C_nonneg, fun sight within => ?_⟩
      obtain ⟨nonneg, le⟩ := bound sight within
      exact (mul_le_of_le_one_right nonneg sight.share_mem.2).trans le) K
  choose E E_nonneg makes using fun s => exists_size_le_of limits sound
    (fun n reading share => |(model.strain n).valueOf reading
      ((model.strain n).growthRate reading * share * reading.cell.rest.B)
        ((model.strain n).expression s)|)
    (fun n => model.rise n ((model.strain n).expression s) ++
      model.fall n ((model.strain n).expression s))
    (fun K n => exists_abs_rate_le ((Strain.facts (isSound_strain sound n)).expression s)
      limits.finite K) K
  have sum_nonneg : 0 ≤ ∑ s, E s := Finset.sum_nonneg fun s _ => E_nonneg s
  refine ⟨G + ∑ s, E s, add_nonneg G_nonneg sum_nonneg, fun reach now range bears le i =>
    ⟨(grows reach now range bears le i).trans (le_add_of_nonneg_right sum_nonneg), fun s => ?_⟩⟩
  exact ((makes s reach now range bears le i).trans (Finset.single_le_sum
    (fun s _ => E_nonneg s) (Finset.mem_univ s))).trans (le_add_of_nonneg_left G_nonneg)

/-- A rule whose bound meets some condition has a bound. -/
private theorem meets_weaker {rule : Option (Rule model.names)} {known : model.names.Known}
    {condition : model.names.Bound → Bool} (meets : Strain.meets rule known condition) :
    Strain.meets rule known fun _ => true := by
  cases rule with
  | none => rfl
  | some rule =>
    obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp meets
    exact (Option.any_eq_true _ _).mpr ⟨x, x_eq, rfl⟩

/-- **One bound for what a cell does to the signals**: how much it gives or takes of each, and how
fast each unit of its biomass breaks each down. -/
theorem exists_handling_le (sound : model.isSound) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      (∀ v, quantities now.toState reach v ≤ K) → ∀ i k,
        |(model.strainOf now i).valueOf (model.reading now i)
          (model.growing now i * (now.cell i).rest.B) ((model.strainOf now i).exchange k)| ≤ Λ ∧
        |(model.strainOf now i).valueOf (model.reading now i) 0
          ((model.strainOf now i).degradation k)| ≤ Λ := by
  choose E E_nonneg gives using fun k => exists_size_le_of limits sound
    (fun n reading share => |(model.strain n).valueOf reading
      ((model.strain n).growthRate reading * share * reading.cell.rest.B)
        ((model.strain n).exchange k)|)
    (fun n => model.rise n ((model.strain n).exchange k) ++
      model.fall n ((model.strain n).exchange k))
    (fun K n => exists_abs_rate_le ((Strain.facts (isSound_strain sound n)).exchange k)
      limits.finite K) K
  choose B B_nonneg breaks using fun k => exists_size_le_of limits sound
    (fun n reading _ => |(model.strain n).valueOf reading 0 ((model.strain n).degradation k)|)
    (fun n => model.rise n ((model.strain n).degradation k) ++
      model.fall n ((model.strain n).degradation k))
    (fun K n => exists_abs_valueOf_le (meets_weaker
      ((Strain.facts (isSound_strain sound n)).degradation k)) limits.finite K) K
  have first : 0 ≤ ∑ k, E k := Finset.sum_nonneg fun k _ => E_nonneg k
  have second : 0 ≤ ∑ k, B k := Finset.sum_nonneg fun k _ => B_nonneg k
  refine ⟨∑ k, E k + ∑ k, B k, add_nonneg first second,
    fun reach now range bears le i k => ⟨?_, ?_⟩⟩
  · exact ((gives k reach now range bears le i).trans (Finset.single_le_sum
      (fun k _ => E_nonneg k) (Finset.mem_univ k))).trans (le_add_of_nonneg_right second)
  · exact ((breaks k reach now range bears le i).trans (Finset.single_le_sum
      (fun k _ => B_nonneg k) (Finset.mem_univ k))).trans (le_add_of_nonneg_left first)

/-- The propensity of the reaction of number `j` of each strain. -/
private def propensityOf (model : Model) (j : Fin model.names.reactions)
    (s : Fin model.names.strains) : Option (Rule model.names) :=
  ((model.strain s).reactions j).map (·.propensity)

/-- A propensity has a bound that the analysis finds. -/
private theorem meets_propensityOf (sound : model.isSound) (j : Fin model.names.reactions)
    (s : Fin model.names.strains) : Strain.meets (propensityOf model j s)
      ((model.strain s).rules (model.rangeOf s) none) fun _ => true := by
  unfold propensityOf
  cases stated : (model.strain s).reactions j with
  | none => rfl
  | some reaction => exact (Strain.facts (isSound_strain sound s)).propensity j reaction stated

/-- **One rate for the random events** of all cells of a colony whose quantities are at most `K`. -/
theorem exists_hazard_le (sound : model.isSound) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      (∀ v, quantities now.toState reach v ≤ K) → ∀ i sort, model.hazard now i sort ≤ Λ := by
  obtain ⟨Λ, Λ_nonneg, slow⟩ := exists_size_le limits sound
    (fun s => (model.strain s).tumbling)
    (fun s => (Strain.facts (isSound_strain sound s)).tumbling) K
  choose Λ' Λ'_nonneg slow' using fun j => exists_size_le limits sound
    (propensityOf model j) (meets_propensityOf sound j) K
  choose Χ Χ_nonneg shed using fun m => exists_size_le limits sound
    (fun s => (model.strain s).shedding m)
    (fun s => (Strain.facts (isSound_strain sound s)).shedding m) K
  have sum_nonneg : 0 ≤ ∑ j, Λ' j := Finset.sum_nonneg fun j _ => Λ'_nonneg j
  have thin := limits.thinnest_pos
  -- what the neighbors of a cell bring about, for as many as a colony of this size may have
  set each : ℝ := ∑ s, (((model.strain s).each : ℚ) : ℝ)
  have each_nonneg (s) : 0 ≤ (((model.strain s).each : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (model.strain s).each.2
  have all_nonneg : 0 ≤ each := Finset.sum_nonneg fun s _ => each_nonneg s
  set Μ : ℝ := each * (|K| / (2 * limits.thinnest))
  have Μ_nonneg : 0 ≤ Μ := by positivity
  -- what a cell sheds, for as much biomass as a colony of this size may have
  set Ν : ℝ := (∑ m, Χ m) * (Real.pi * limits.thinnest ^ 2 * |K| /
    (2 * Real.pi * limits.thinnest ^ 3))
  have all_shed : 0 ≤ ∑ m, Χ m := Finset.sum_nonneg fun m _ => Χ_nonneg m
  have Ν_nonneg : 0 ≤ Ν := by positivity
  -- what the links of a cell do, of which it has as many as its poles have sites
  set sites : ℝ := ((model.environment.adhesion.sites : ℕ) : ℝ)
  have k_nonneg : (0 : ℝ) ≤ (model.environment.adhesion.bindingRate : ℚ) := by
    exact_mod_cast model.environment.adhesion.bindingRate.2
  have k₀_nonneg : (0 : ℝ) ≤ (model.environment.adhesion.unbindingRate : ℚ) := by
    exact_mod_cast model.environment.adhesion.unbindingRate.2
  have scale_nonneg : (0 : ℝ) ≤ (model.environment.adhesion.forceScale : ℚ) := by
    exact_mod_cast model.environment.adhesion.forceScale.2
  set Ρ : ℝ := (model.environment.adhesion.bindingRate : ℚ) * 1 * sites +
    sites * bellRate (model.environment.adhesion.unbindingRate : ℚ)
      (model.environment.adhesion.forceScale : ℚ) model.linkLaw.strength
  have bell_nonneg (f : ℝ) : 0 ≤ bellRate ((model.environment.adhesion.unbindingRate : ℚ) : ℝ)
      ((model.environment.adhesion.forceScale : ℚ) : ℝ) f :=
    mul_nonneg k₀_nonneg (Real.exp_pos _).le
  have sites_nonneg : 0 ≤ sites := Nat.cast_nonneg _
  have binds_nonneg : 0 ≤ ((model.environment.adhesion.bindingRate : ℚ) : ℝ) * 1 * sites := by
    positivity
  have lets_nonneg := mul_nonneg sites_nonneg (bell_nonneg model.linkLaw.strength)
  have Ρ_nonneg : 0 ≤ Ρ := add_nonneg binds_nonneg lets_nonneg
  suffices bound : ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
      (_ : model.Bears now), (∀ v, quantities now.toState reach v ≤ K) → ∀ i sort,
        model.hazard now i sort ≤ Λ + ∑ j, Λ' j ∨ model.hazard now i sort ≤ Μ ∨
          model.hazard now i sort ≤ Ν ∨ model.hazard now i sort ≤ Ρ by
    refine ⟨Λ + ∑ j, Λ' j + Μ + Ν + Ρ, by positivity, fun reach now range bears le i sort => ?_⟩
    rcases bound reach now range bears le i sort with le | le | le | le <;>
      linarith
  intro reach now range bears le i sort
  cases sort with
  | bind up =>
    refine .inr (.inr (.inr (le_trans ?_ (le_add_of_nonneg_right lets_nonneg))))
    change model.binding now i up ≤ _
    unfold binding
    split_ifs
    · exact binds_nonneg
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (Contacts.touch_mem _ _ _ _).2 k_nonneg)
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _) (by positivity)
  | unbind up =>
    refine .inr (.inr (.inr (le_trans ?_ (le_add_of_nonneg_left binds_nonneg))))
    exact mul_le_mul (Nat.cast_le.mpr (range.links_le i up)) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (LinkLaw.norm_force_le _ _ _)
        scale_nonneg)) k₀_nonneg) (bell_nonneg _) sites_nonneg
  | meet target =>
    refine .inr (.inl ((Strain.meeting_le _ target _ _ i).trans (mul_le_mul
      (Finset.single_le_sum (fun s _ => each_nonneg s) (Finset.mem_univ _)) ?_
        (Nat.cast_nonneg _) all_nonneg)))
    rw [Fintype.card_coe, le_div_iff₀ (by positivity)]
    have mass := (range.orderly.card_le thin).trans range.biomass_le
    have reach_le : reach ≤ |K| := (le .colony).trans (le_abs_self K)
    have pos : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
    refine le_trans (le_of_mul_le_mul_left ?_ pos) reach_le
    linarith
  | shed m =>
    have reach_le : reach ≤ |K| := (le .colony).trans (le_abs_self K)
    have value := (shed m reach now range bears le i).trans
      (Finset.single_le_sum (fun m _ => Χ_nonneg m) (Finset.mem_univ m))
    refine .inr (.inr (.inl (mul_le_mul (max_le value all_shed) ?_
      (div_nonneg (now.cell i).rest.B_pos.le (model.particleRod m 0).B_pos.le) all_shed)))
    exact div_le_div₀ (by positivity) ((B_le_biomass i).trans (range.biomass_le.trans
      (mul_le_mul_of_nonneg_left reach_le (by positivity)))) (by positivity)
        (le_B_particleRod limits m 0)
  | tumble =>
    refine .inl ?_
    change model.tumbling now i ≤ _
    unfold tumbling
    split_ifs
    · positivity
    · exact max_le ((slow reach now range bears le i).trans (le_add_of_nonneg_right sum_nonneg))
        (by positivity)
  | react s j =>
    refine .inl ?_
    change model.reacting now i s j ≤ _
    have one := slow' j reach now range bears le i
    unfold reacting
    unfold propensityOf at one
    cases stated : (model.strain s).reactions j with
    | none => exact add_nonneg Λ_nonneg sum_nonneg
    | some reaction =>
      simp only [Option.elim_some]
      split_ifs with own
      · obtain ⟨rfl, _⟩ := own
        rw [stated] at one
        exact max_le (one.trans ((Finset.single_le_sum (fun j _ => Λ'_nonneg j)
          (Finset.mem_univ j)).trans (le_add_of_nonneg_left Λ_nonneg)))
            (add_nonneg Λ_nonneg sum_nonneg)
      · exact add_nonneg Λ_nonneg sum_nonneg

/-- **Reactions add to a pool** no faster than the check says. -/
theorem exists_reacting_le_of_cell (sound : model.isSound)
    (p : Fin model.names.properties) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now) (i : now.alive),
      Within (model.raising p) (quantitiesOf now.toState reach i) K →
        ∑ sort, model.gainOf p sort * model.hazard now i sort ≤
          C * total (model.raising p) (quantitiesOf now.toState reach i) := by
  -- one reaction of each strain, where it adds to the pool
  let rule (j : Fin model.names.reactions) (s : Fin model.names.strains) :
      Option (Rule model.names) := ((model.strain s).reactions j).bind fun reaction =>
    if 0 < model.gain p reaction then some reaction.propensity else none
  have meets j s : Strain.meets (rule j s) ((model.strain s).rules (model.rangeOf s) none)
      fun _ => true := by
    simp only [rule]
    cases stated : (model.strain s).reactions j with
    | none => rfl
    | some reaction =>
      simp only [Option.bind_some]
      split_ifs
      exacts [(Strain.facts (isSound_strain sound s)).propensity j reaction stated, rfl]
  have subset j s : model.rise s (rule j s) ⊆ model.raising p := fun t t_mem => by
    refine List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
    simp only [rule] at t_mem
    cases stated : (model.strain s).reactions j with
    | none => simp [stated, rise] at t_mem
    | some reaction =>
      rw [stated] at t_mem
      simp only [Option.bind_some, Option.elim_some] at t_mem ⊢
      split_ifs at t_mem ⊢ with adds
      · exact t_mem
      · simp [rise] at t_mem
  have each (sort : model.names.Chance) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now) (i : now.alive),
      Within (model.raising p) (quantitiesOf now.toState reach i) K →
        model.gainOf p sort * model.hazard now i sort ≤
          C * total (model.raising p) (quantitiesOf now.toState reach i) := by
    cases sort with
    | tumble | meet | shed | bind | unbind => exact ⟨0, le_rfl, fun _ _ _ _ _ _ => by simp [gainOf]⟩
    | react s j =>
      obtain ⟨C, C_nonneg, rate⟩ := exists_value_le_of_cell limits sound
        (fun s reading _ => (model.strain s).valueOf reading 0 (rule j s))
        (fun s => model.rise s (rule j s))
        (fun K s => exists_rule_le (meets j s) limits.finite K) K
      obtain ⟨D, D_nonneg, longer⟩ := exists_total_le_of_subset (subset j s)
      refine ⟨model.gainOf p (.react s j) * (C * D), by positivity,
        fun reach now range bears i within => ?_⟩
      have total_nonneg :=
        total_nonneg (list := model.raising p) (range.quantitiesOf_nonneg i)
      rw [mul_assoc]
      by_cases adds : model.gainOf p (.react s j) = 0
      · simp [adds]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      change model.reacting now i s j ≤ _
      have made_nonneg : 0 ≤ C * D * total (model.raising p)
        (quantitiesOf now.toState reach i) := by positivity
      simp only [gainOf] at adds
      unfold reacting
      cases stated : (model.strain s).reactions j with
      | none => exact made_nonneg
      | some reaction =>
        rw [stated] at adds
        simp only [Option.elim_some] at adds ⊢
        split_ifs with own
        · obtain ⟨rfl, _⟩ := own
          have one := rate reach now range bears i (within.of_subset (subset j _))
          have states : rule j (now.cell i).mark.strain = some reaction.propensity := by
            simp only [rule, stated, Option.bind_some]
            exact ite_eq_left (by omega)
          rw [states] at one longer
          refine max_le (one.trans ?_) made_nonneg
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (longer _ (range.quantitiesOf_nonneg i)) C_nonneg
        · exact made_nonneg
  choose C C_nonneg bound using each
  refine ⟨∑ sort, C sort, Finset.sum_nonneg fun sort _ => C_nonneg sort,
    fun reach now range bears i within => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun sort _ => bound sort reach now range bears i within

/-- **What reactions add to a pool**, for the quantities of the colony. -/
theorem exists_reacting_le (sound : model.isSound)
    (p : Fin model.names.properties) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.raising p) (quantities now.toState reach) K → ∀ i : now.alive,
        ∑ sort, model.gainOf p sort * model.hazard now i sort ≤
          C * total (model.raising p) (quantities now.toState reach) := by
  obtain ⟨C, C_nonneg, bound⟩ := exists_reacting_le_of_cell limits sound p K
  exact ⟨C, C_nonneg, fun reach now range bears within i =>
    (bound reach now range bears i fun t t_mem v hidden =>
      (quantitiesOf_le _ _ i v).trans (within t t_mem v hidden)).trans
        (mul_le_mul_of_nonneg_left (total_mono _ (range.quantitiesOf_nonneg i)
          (quantitiesOf_le _ _ i)) C_nonneg)⟩

/-- **A cell makes a species** no faster than the check says. -/
theorem exists_expression_le (sound : model.isSound)
    (s : Fin model.names.species) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production (.species s)) (quantities now.toState reach) K → ∀ i : now.alive,
        (model.strainOf now i).valueOf (model.reading now i)
            (model.growing now i * (now.cell i).rest.B)
            ((model.strainOf now i).expression s) ≤
          C * total (model.production (.species s)) (quantities now.toState reach) := by
  have keeps n : (model.strain n).keepsNonneg (model.rangeOf n)
      ((model.strain n).expression s) (.species s) :=
    (Strain.facts (isSound_strain sound n)).expression s
  obtain ⟨C, C_nonneg, rate⟩ := exists_rate_le limits sound
    (fun n => (model.strain n).expression s) (.species s) keeps K
  have subset n : model.rise n ((model.strain n).expression s) ⊆
      model.production (.species s) := fun t t_mem =>
    List.mem_flatMap.mpr ⟨n, List.mem_finRange n, List.mem_append_left _ t_mem⟩
  obtain ⟨D, D_nonneg, part⟩ := exists_constant (Set.finite_univ (α := Fin model.names.strains))
    (P := fun n D => ∀ q, 0 ≤ q → total (model.rise n ((model.strain n).expression s)) q ≤
      D * total (model.production (.species s)) q)
    (fun n _ => exists_total_le_of_subset (subset n))
    (fun n C D le holds q q_nonneg => (holds q q_nonneg).trans
      (mul_le_mul_of_nonneg_right le (total_nonneg q_nonneg)))
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun reach now range bears within i => ?_⟩
  rw [mul_assoc]
  exact (rate reach now range bears i (within.of_subset (subset _))).trans
    (mul_le_mul_of_nonneg_left (part _ trivial _ range.quantities_nonneg) C_nonneg)

/-- **The cells release a signal** no faster than the check says. -/
theorem exists_release_le (sound : model.isSound)
    (k : Fin model.names.signals) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production (.signal k)) (quantities now.toState reach) K →
        ∑ i, max ((model.strainOf now i).valueOf (model.reading now i)
            (model.growing now i * (now.cell i).rest.B)
            ((model.strainOf now i).exchange k)) 0 ≤
          C * total (model.production (.signal k)) (quantities now.toState reach) := by
  have keeps n : (model.strain n).keepsNonneg (model.rangeOf n)
      ((model.strain n).exchange k) (.signal k) :=
    (Strain.facts (isSound_strain sound n)).exchange k
  obtain ⟨C, C_nonneg, rate⟩ := exists_rate_le limits sound
    (fun n => (model.strain n).exchange k) (.signal k) keeps K
  have subset n : (model.rise n ((model.strain n).exchange k)).map (· + of .biomass) ⊆
      model.production (.signal k) := fun t t_mem =>
    List.mem_flatMap.mpr ⟨n, List.mem_finRange n, t_mem⟩
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ (.signal k) .biomass subset K
  have thin := limits.thinnest_pos
  set B₀ := 2 * Real.pi * limits.thinnest ^ 3
  have B₀_pos : 0 < B₀ := by positivity
  refine ⟨C * D * (model.names.strains / B₀), by positivity,
    fun reach now range bears within => ?_⟩
  set y := quantities now.toState reach
  have y_nonneg : 0 ≤ y := range.quantities_nonneg
  let sum := ∑ n, total (model.rise n ((model.strain n).exchange k)) y
  have sum_nonneg : 0 ≤ sum := Finset.sum_nonneg fun s _ => total_nonneg y_nonneg
  have each (i : now.alive) : max ((model.strainOf now i).valueOf (model.reading now i)
      (model.growing now i * (now.cell i).rest.B)
      ((model.strainOf now i).exchange k)) 0 ≤ C * sum := by
    refine max_le ?_ (mul_nonneg C_nonneg sum_nonneg)
    exact (rate reach now range bears i (within_of_map (subset _) within)).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun n => total (model.rise n ((model.strain n).exchange k)) y)
        (fun s _ => total_nonneg y_nonneg) (Finset.mem_univ _)) C_nonneg)
  have parts : sum * now.biomass ≤
      model.names.strains * (D * total (model.production (.signal k)) y) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => part s y y_nonneg within).trans_eq ?_
    simp
  have cells : (now.alive.card : ℝ) ≤ now.biomass / B₀ := by
    rw [le_div_iff₀' B₀_pos]
    exact range.orderly.card_le thin
  calc _ ≤ ∑ _i : now.alive, C * sum := Finset.sum_le_sum fun i _ => each i
    _ = now.alive.card * (C * sum) := by simp
    _ ≤ now.biomass / B₀ * (C * sum) :=
        mul_le_mul_of_nonneg_right cells (mul_nonneg C_nonneg sum_nonneg)
    _ = C / B₀ * (sum * now.biomass) := by ring
    _ ≤ C / B₀ * (model.names.strains * (D * total (model.production (.signal k)) y)) :=
        mul_le_mul_of_nonneg_left parts (by positivity)
    _ = _ := by ring

/-! ### How fast a colony spreads -/

/-- What pushes and swims is part of what the reach grows with. -/
private theorem spread_subset (pushes : model.mechanics.enabled) :
    model.spread ⊆ model.production .colony := fun t t_mem => by
  refine List.mem_append_right _ ?_
  rw [ite_eq_left pushes]
  exact List.mem_append_left _ t_mem

/-- So is its product with the biomass, where the flow answers the cells. -/
private theorem spread_map_subset (pushes : model.mechanics.enabled) (answers : model.answers) :
    model.spread.map (· + of .biomass) ⊆ model.production .colony := fun t t_mem => by
  refine List.mem_append_right _ ?_
  rw [ite_eq_left pushes, ite_eq_left answers]
  exact List.mem_append_right _ t_mem

/-- One more than the reach is part of what a colony spreads by. -/
private theorem one_add_reach_le {state : model.State} (range : InRange limits reach state) :
    1 + reach ≤ total model.spread (quantities state reach) := by
  have swum := total_nonneg (list := (List.finRange _).flatMap fun strain =>
    model.rise strain (model.strain strain).swimming ++
      model.fall strain (model.strain strain).swimming) range.quantities_nonneg
  unfold spread
  simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, value_zero, value_of, add_zero] at swum ⊢
  change 1 + reach ≤ 1 + reach + _
  linarith

/-- **The fluid among the cells flows** no faster than a multiple of what the cells do to it. That
is their drag, which grows with their biomass, times the speed at which they are pushed and swim. -/
private theorem exists_flowing_le (sound : model.isSound)
    (answers : model.answers) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach t : ℝ) (now : Instant model.device (Fin model.names.signals)
      (Fin model.names.species) model.names.Chance (Mark model.names))
      (_ : InRange limits reach now.toState) (_ : model.Bears now.toPosture),
      model.coupled.flow.Solves t (model.coupled.body now) now.u →
      Within model.spread (quantities now.toState reach) K →
        ‖now.u‖ ≤ C * (1 + total model.spread (quantities now.toState reach) * now.biomass) := by
  have finite := isFiniteMeasure_of_answers answers
  have thin := limits.thinnest_pos
  have μ_pos := viscosity_pos model
  have κ_nonneg := friction_nonneg model
  obtain ⟨c, c_nonneg, crowd_le⟩ := model.exists_crowding_le
  obtain ⟨S, S_nonneg, swimming_le⟩ := exists_swimming_le limits sound K
  obtain ⟨A, A_nonneg, F_le⟩ := model.contacts.exists_norm_F_le thin
    (isRegular_of_isSound sound limits)
  obtain ⟨U, U_nonneg, push_le⟩ := model.exists_norm_push_le
  set W := (exists_dragKernel_le answers).choose
  obtain ⟨C, C_nonneg, flow_le⟩ := exists_norm_among_le model.resistance (max W U)
  -- the drag of a cell for each unit of its biomass
  set μ : ℝ := ((model.environment.viscosity : ℚ) : ℝ)
  set D := 11 * Real.pi * μ * (1 + c) / (Real.pi * limits.thinnest ^ 2) with D_eq
  have D_nonneg : 0 ≤ D := by positivity
  set B₀ := 2 * Real.pi * limits.thinnest ^ 3
  have B₀_pos : 0 < B₀ := by positivity
  have P_nonneg := model.mostPull_nonneg
  set H := A * (1 + 1 / (2 * limits.thinnest)) + model.mostPull with H_eq
  have H_nonneg : 0 ≤ H := by positivity
  refine ⟨C * (1 + (4 * D + 9 * (D * S) + 4 * (H / B₀))), by positivity,
    fun reach t now range bears solves within => ?_⟩
  set T := total model.spread (quantities now.toState reach)
  have T_ge : 1 + reach ≤ T := one_add_reach_le limits range
  have reach_nonneg := range.reach_nonneg
  have T_nonneg : 0 ≤ T := by linarith
  have mass_nonneg : 0 ≤ now.biomass := range.quantities_nonneg .biomass
  have cells_le := range.card_le
  have cells_le' : (now.alive.card : ℝ) ≤ now.biomass / B₀ := by
    rw [le_div_iff₀' B₀_pos]
    exact range.orderly.card_le thin
  -- one cell
  have drag_le (i : now.alive) : acrossIn μ (now.rod i).l (now.rod i).r
      (crowdedBy (model := model) now.toPosture i) ≤ D * (now.cell i).rest.B := by
    have r_eq : (now.rod i).r = (now.cell i).rest.r := by rw [bears.rod_eq i]; rfl
    have l_le : (now.rod i).l ≤ (now.cell i).rest.l := by
      rw [bears.rod_eq i]
      exact (range.orderly.pressed i).l_le
    have thick := range.orderly.thick i
    have crowd := crowdedBy_nonneg (model := model) now.toPosture i
    have L_pos := (now.cell i).rest.L_pos
    refine (acrossIn_le μ_pos (now.rod i).l_nonneg (now.rod i).r_pos crowd).trans ?_
    have mass : Real.pi * limits.thinnest ^ 2 * (now.cell i).rest.L ≤ (now.cell i).rest.B := by
      unfold Rod.B
      change _ ≤ Real.pi * (now.cell i).rest.r ^ 2 * (now.cell i).rest.L
      gcongr
    calc _ ≤ 11 * Real.pi * μ * (1 + c) * (now.cell i).rest.L := by
          have long : (now.rod i).l + 2 * (now.rod i).r ≤ (now.cell i).rest.L := by
            unfold Rod.L
            linarith
          have few : crowdedBy (model := model) now.toPosture i ≤ c := crowd_le _ i
          have := (now.rod i).l_nonneg
          have := (now.rod i).r_pos
          gcongr
      _ = D * (Real.pi * limits.thinnest ^ 2 * (now.cell i).rest.L) := by
          rw [D_eq]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left mass D_nonneg
  have force_le (i : now.alive) : ‖(now.g i).F‖ ≤ H * T := by
    have le := (congrArg (fun g : ContactForce => ‖g.F‖) (bears.forces_eq i)).trans_le
      (F_le (fun j => (now.cell j).mark.who) reach _ (range.places_mem bears) i _)
    rw [Fintype.card_coe] at le
    refine le.trans ?_
    rw [H_eq, add_mul, mul_assoc]
    refine add_le_add ?_ ((range.norm_pulled_le i _).trans
      (le_mul_of_one_le_right P_nonneg (by linarith)))
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left T_ge
      (by positivity))) A_nonneg
    have split : (1 + 1 / (2 * limits.thinnest)) * (1 + reach) =
        1 + reach + (reach / (2 * limits.thinnest) + 1 / (2 * limits.thinnest)) := by ring
    have : 0 ≤ 1 / (2 * limits.thinnest) := by positivity
    linarith
  have cell_le (i : now.alive) : (standing now i answers).ζ + ‖(standing now i answers).R‖ +
      ‖returning now i‖ ≤ (4 * D + 9 * (D * S)) * T * (now.cell i).rest.B + 4 * (H * T) := by
    have place := (now.rod i).isPlace
    have crowd := crowdedBy_nonneg (model := model) now.toPosture i
    have mean := meanDragIn_le μ_pos place crowd
    have holds := norm_holdBack_le (model.holds (now.cell i).mark = true) μ_pos place crowd
      κ_nonneg (now.g i)
    have pushes := norm_pushBack_le (model.holds (now.cell i).mark = true) μ_pos place crowd
      κ_nonneg (swimmingOf (model := model) now.toPosture i) (now.g i)
    have swims := swimming_le reach now.toPosture range bears within i
    have drag := drag_le i
    have B_pos := (now.cell i).rest.B_pos
    have drag_nonneg := (acrossIn_pos μ_pos (now.rod i).l_nonneg (now.rod i).r_pos crowd).le
    have thrust : acrossIn μ (now.rod i).l (now.rod i).r (crowdedBy (model := model)
        now.toPosture i) * |swimmingOf (model := model) now.toPosture i| ≤
          D * (now.cell i).rest.B * (S * T) :=
      mul_le_mul drag swims (abs_nonneg _) (by positivity)
    have most : D * (now.cell i).rest.B ≤ D * (now.cell i).rest.B * T :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have force := force_le i
    change meanDragIn _ _ _ + ‖holdBack _ _ _ _ _ _‖ + ‖pushBack _ _ _ _ _ _ _‖ ≤ _
    calc _ ≤ D * (now.cell i).rest.B * T + 3 * (D * (now.cell i).rest.B * T) +
          (9 * (D * (now.cell i).rest.B * (S * T)) + 4 * (H * T)) := by
            refine add_le_add (add_le_add ?_ ?_) (pushes.trans ?_)
            · exact mean.trans (drag.trans most)
            · exact holds.trans (mul_le_mul_of_nonneg_left (drag.trans most) (by norm_num))
            · exact add_le_add (mul_le_mul_of_nonneg_left thrust (by norm_num))
                (mul_le_mul_of_nonneg_left force (by norm_num))
      _ = _ := by ring
  -- all of them
  have sum_le : ∑ i, ((standing now i answers).ζ + ‖(standing now i answers).R‖ +
      ‖returning now i‖) ≤ (4 * D + 9 * (D * S) + 4 * (H / B₀)) * (T * now.biomass) := by
    refine (Finset.sum_le_sum fun i _ => cell_le i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    have count := mul_le_mul_of_nonneg_right cells_le' (by positivity : 0 ≤ 4 * (H * T))
    calc _ ≤ (4 * D + 9 * (D * S)) * T * now.biomass + now.biomass / B₀ * (4 * (H * T)) :=
          add_le_add le_rfl count
      _ = _ := by ring
  obtain ⟨U', U'_eq, solves⟩ := (solves_iff now answers t).mp solves
  refine (U'_eq ▸ Device.norm_pace_le U').trans ((flow_le (fun i => standing now i answers)
    (fun i => returning now i) model.resistance.holding_le
    (fun i => (model.dragKernel.norm_weights_le (dragKernel_le answers (now.rod i))).trans
      (le_max_left _ _))
    ((norm_fst_le (model.push t)).trans ((push_le t).trans (le_max_right _ _)))
    ((norm_snd_le (model.push t)).trans ((push_le t).trans (le_max_right _ _)))
    solves).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C_nonneg
  have product : 0 ≤ T * now.biomass := by positivity
  have : 0 ≤ 4 * D + 9 * (D * S) + 4 * (H / B₀) := by positivity
  nlinarith

/-- **One bound for the flow** of a colony whose quantities are at most `K`. -/
theorem exists_flow_le (sound : model.isSound) (K : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (reach t : ℝ) (now : Instant model.device (Fin model.names.signals)
      (Fin model.names.species) model.names.Chance (Mark model.names))
      (_ : InRange limits reach now.toState) (_ : model.Bears now.toPosture),
      model.coupled.flow.Solves t (model.coupled.body now) now.u →
      (∀ v, quantities now.toState reach v ≤ K) → ‖now.u‖ ≤ U := by
  by_cases answers : model.answers
  · obtain ⟨C, C_nonneg, flow_le⟩ := exists_flowing_le limits sound answers K
    obtain ⟨S, S_nonneg, spread_le⟩ := exists_total_le_of_le model.spread K
    refine ⟨C * (1 + S * |K|), by positivity, fun reach t now range bears solves le =>
      (flow_le reach t now range bears solves fun _ _ v _ => le v).trans ?_⟩
    have mass : now.biomass ≤ |K| := (le .biomass).trans (le_abs_self K)
    have mass_nonneg : 0 ≤ now.biomass := range.quantities_nonneg .biomass
    have := spread_le _ range.quantities_nonneg fun _ _ v _ => le v
    gcongr
  · obtain ⟨U, U_nonneg, fluid_le⟩ := model.exists_norm_fluid_le
    refine ⟨U, U_nonneg, fun reach t now range bears solves _ => ?_⟩
    have law : model.coupled.flow = .given fun t => (model.fluid t).1 := ite_eq_right answers
    rw [law] at solves
    rw [show now.u = (model.fluid t).1 from solves]
    exact fluid_le t

/-- **What a cell feels of the fluid** is no more than the check says. -/
private theorem exists_felt_le (sound : model.isSound)
    (pushes : model.mechanics.enabled) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach t : ℝ) (now : Instant model.device (Fin model.names.signals)
      (Fin model.names.species) model.names.Chance (Mark model.names))
      (_ : InRange limits reach now.toState) (_ : model.Bears now.toPosture),
      model.coupled.flow.Solves t (model.coupled.body now) now.u →
      Within (model.production .colony) (quantities now.toState reach) K → ∀ i : now.alive,
        ‖model.felt now.u (now.rod i)‖ ≤
          C * total (model.production .colony) (quantities now.toState reach) := by
  obtain ⟨E, E_nonneg, part⟩ := exists_total_le_of_subset (spread_subset pushes)
  -- the flow, where the device is bounded
  suffices flows : ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach t : ℝ) (now : Instant model.device
      (Fin model.names.signals) (Fin model.names.species) model.names.Chance (Mark model.names))
      (_ : InRange limits reach now.toState) (_ : model.Bears now.toPosture),
      model.coupled.flow.Solves t (model.coupled.body now) now.u →
      Within (model.production .colony) (quantities now.toState reach) K →
        (¬ Bornology.IsBounded model.device.Ω → now.u = 0) ∧
          ‖now.u‖ ≤ C * total (model.production .colony) (quantities now.toState reach) by
    obtain ⟨C, C_nonneg, flow_le⟩ := flows
    by_cases bounded : Bornology.IsBounded model.device.Ω
    · obtain ⟨U, U_nonneg, felt_le⟩ := model.exists_felt_sub_le bounded
        (greatest := limits.thickest) limits.thinnest_pos
      refine ⟨U * C, by positivity, fun reach t now range bears solves within i => ?_⟩
      obtain ⟨_, _, _, low, high⟩ := range.places_mem bears i
      rw [mul_assoc]
      exact (felt_le now.u (now.rod i) (now.rod i) low high low high).1.trans
        (mul_le_mul_of_nonneg_left (flow_le reach t now range bears solves within).2 U_nonneg)
    · refine ⟨0, le_rfl, fun reach t now range bears solves within i => ?_⟩
      rw [(flow_le reach t now range bears solves within).1 bounded, model.felt_zero, norm_zero,
        zero_mul]
  by_cases answers : model.answers
  · obtain ⟨C, C_nonneg, flow_le⟩ := exists_flowing_le limits sound answers K
    obtain ⟨P, P_nonneg, product⟩ := exists_total_mul_le model.spread .biomass K
    obtain ⟨Q, Q_nonneg, longer⟩ := exists_total_le_of_subset (spread_map_subset pushes answers)
    refine ⟨C * (E + P * Q), by positivity, fun reach t now range bears solves within =>
      ⟨fun endless => absurd (model.isBounded_of_answers answers) endless, ?_⟩⟩
    refine (flow_le reach t now range bears solves (within.of_subset
      (spread_subset pushes))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C_nonneg
    have one := (one_add_reach_le limits range).trans (part _ range.quantities_nonneg)
    have all := (product _ range.quantities_nonneg (within.of_subset
      (spread_map_subset pushes answers))).trans
        (mul_le_mul_of_nonneg_left (longer _ range.quantities_nonneg) P_nonneg)
    change total model.spread _ * now.biomass ≤ _ at all
    have := range.reach_nonneg
    linarith
  · have given {t : ℝ} {now : Instant model.device (Fin model.names.signals)
        (Fin model.names.species) model.names.Chance (Mark model.names)}
        (solves : model.coupled.flow.Solves t (model.coupled.body now) now.u) :
        now.u = (model.fluid t).1 := by
      have law : model.coupled.flow = .given fun t => (model.fluid t).1 := ite_eq_right answers
      rw [law] at solves
      exact solves
    by_cases bounded : Bornology.IsBounded model.device.Ω
    · obtain ⟨U, U_nonneg, fluid_le⟩ := model.exists_norm_fluid_le
      refine ⟨U * E, by positivity, fun reach t now range bears solves within =>
        ⟨fun endless => absurd bounded endless, ?_⟩⟩
      rw [given solves, mul_assoc]
      have one := (one_add_reach_le limits range).trans (part _ range.quantities_nonneg)
      have := range.reach_nonneg
      exact (fluid_le t).trans (le_mul_of_one_le_right U_nonneg (by linarith))
    · refine ⟨0, le_rfl, fun reach t now range bears solves within => ?_⟩
      have still : now.u = 0 := by
        rw [given solves, fluid, model.isBounded_or_still.resolve_left bounded _]
        rfl
      exact ⟨fun _ => still, by rw [still, norm_zero, zero_mul]⟩

/-- **The cells of a colony spread** no faster than the check says, in a flow that obeys its law. -/
theorem exists_drifting_le (sound : model.isSound) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach t : ℝ) (now : Instant model.device (Fin model.names.signals)
      (Fin model.names.species) model.names.Chance (Mark model.names))
      (_ : InRange limits reach now.toState) (_ : model.Bears now.toPosture),
      model.coupled.flow.Solves t (model.coupled.body now) now.u →
      Within (model.production .colony) (quantities now.toState reach) K →
        ‖fun i => drifting (model := model) now.u now.toPosture i‖ ≤
          C * total (model.production .colony) (quantities now.toState reach) := by
  cases pushes : model.mechanics.enabled with
  | false =>
    refine ⟨0, le_rfl, fun reach t now range bears _ _ => ?_⟩
    rw [zero_mul, funext (drifting_eq_zero (model := model) now.u (now := now.toPosture) pushes)]
    exact norm_zero.le
  | true =>
    have thin := limits.thinnest_pos
    have μ_pos := viscosity_pos model
    have κ_nonneg := friction_nonneg model
    obtain ⟨A, A_nonneg, drift_le⟩ := Contacts.exists_norm_drift_le μ_pos κ_nonneg thin
      (isRegular_of_isSound sound limits)
    obtain ⟨U, U_nonneg, felt_le⟩ := exists_felt_le limits sound pushes K
    obtain ⟨S, S_nonneg, swimming_le⟩ := exists_swimming_le limits sound K
    obtain ⟨E, E_nonneg, part⟩ := exists_total_le_of_subset (spread_subset pushes)
    have P_nonneg := model.mostPull_nonneg
    set P := model.mostPull
    refine ⟨A * (1 + 1 / (2 * limits.thinnest) + P) * E + 3 * (U + S * E), by positivity,
      fun reach t now range bears solves within => ?_⟩
    have reach_nonneg := range.reach_nonneg
    have quantities_nonneg := range.quantities_nonneg
    set T := total (model.production .colony) (quantities now.toState reach)
    have T_nonneg : 0 ≤ T := total_nonneg quantities_nonneg
    have spreads : total model.spread (quantities now.toState reach) ≤ E * T :=
      part _ quantities_nonneg
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have crowd := crowdedBy_nonneg (model := model) now.toPosture i
    have slow := (congrArg (fun g => ‖drift _ _ _ (now.rod i).place 0 g‖)
      (bears.forces_eq i)).trans_le (drift_le (fun j => (now.cell j).mark.who) reach _
        (range.places_mem bears) i (crowdedBy (model := model) now.toPosture i) _ crowd)
    rw [Fintype.card_coe] at slow
    have pulls := range.norm_pulled_le i (now.rod i).place
    have pushed : A * (1 + reach + now.alive.card +
        ‖(model.pulled (now.cell i).mark (now.rod i).place).1‖) ≤
          A * (1 + 1 / (2 * limits.thinnest) + P) * E * T := by
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
        ((one_add_reach_le limits range).trans spreads) (by positivity))) A_nonneg
      have cells := range.card_le
      have split : (1 + 1 / (2 * limits.thinnest) + P) * (1 + reach) =
          1 + reach + (reach / (2 * limits.thinnest) + 1 / (2 * limits.thinnest)) +
            (P + P * reach) := by ring
      have : 0 ≤ P * reach := by positivity
      have positive : 0 ≤ 1 / (2 * limits.thinnest) := by positivity
      linarith
    unfold drifting
    split_ifs
    · rw [norm_zero]
      positivity
    · have pulled := norm_drift_le_add μ_pos κ_nonneg (x := (now.rod i).place) (now.rod i).unit_p
        (now.rod i).l_nonneg (now.rod i).r_pos crowd
          (carrying (model := model) now.u now.toPosture i) (now.g i)
      have carried : ‖carrying (model := model) now.u now.toPosture i‖ ≤ U * T + S * (E * T) := by
        refine norm_add_le_of_le ((norm_fst_le _).trans
          (felt_le reach t now range bears solves within i)) ?_
        rw [norm_smul, (now.rod i).unit_p, mul_one]
        exact (swimming_le reach now.toPosture range bears (within.of_subset
          (spread_subset pushes)) i).trans (mul_le_mul_of_nonneg_left spreads S_nonneg)
      refine pulled.trans ((add_le_add (slow.trans pushed)
        (mul_le_mul_of_nonneg_left carried (by norm_num))).trans_eq ?_)
      ring

end Model

end MicroSimulator
