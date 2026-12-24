module

public import MicroSimulator.WellPosedness.Boundedness.Quantities /- census, InRange, sight -/

/-!
# What a colony produces at an instant

For each number of the census there is one inequality: what the colony produces of it at an instant
is at most a multiple of the monomials that `Model.production` lists for it, taken of the census
itself.

* A cell of rate `g` lengthens by `g L`: `exists_length_le`.
* The colony gains the biomass `∑ g B`: `exists_gain_le`.
* Its cells swim at the speed `w`, and spread it by at most `|w|`: `exists_swimming_le`.
* The rule of a species gives `e`: `exists_expression_le`.
* The cells release `∑ max(e, 0)` of a signal: `exists_release_le`.
* The reactions `j` in a cell add `νⱼ` to a pool at the rates `aⱼ`, so `∑ νⱼ aⱼ` on average:
  `exists_reacting_le`.

Each holds with one constant for all colonies in range, and for a bound `K` of what the monomials
hide.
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

/-- The strain of a cell in range is sound. -/
theorem isSound_strain (sound : model.isSound) (s : Fin model.names.strains) :
    (model.strain s).isSound (model.rangeOf s) :=
  (facts sound).strain s

/-- Nothing in a sound model runs away. -/
theorem isTame_of_isSound (sound : model.isSound) : model.isTame :=
  (facts sound).tame

/-- The open sides of a sound model lie across one axis. -/
theorem isStraight_of_isSound (sound : model.isSound) : model.isStraight :=
  (facts sound).straight

/-- **What pushes in a sound model is regular** among cells in range. -/
theorem isRegular_of_isSound (sound : model.isSound) (limits : model.Limits) :
    model.contacts.IsRegular limits.thinnest limits.thickest := by
  have fits := (facts sound).fits
  unfold Model.fits at fits
  by_cases pushes : model.mechanics.enabled
  · simp only [pushes, Bool.not_true, Bool.false_or, List.all_eq_true, Option.all_eq_true,
      decide_eq_true_eq] at fits
    exact isRegular_contacts limits.thinnest_pos fun wall wall_mem W W_mem =>
      limits.thickest_lt _ (Rat.cast_pos.mpr W.2) fun s =>
        Rat.cast_lt.mpr (fits wall wall_mem W (by rw [show wall.bore = some W from W_mem]; rfl) s)
  · intro surface mem
    unfold contacts at mem
    rw [ite_eq_right pushes] at mem
    simp [Contacts.none] at mem

/-- No cell in range would shrink with no load. -/
theorem InRange.growthRate_nonneg (sound : model.isSound)
    (within : InRange limits reach now.toState) (bears : model.Bears now)
    (i : now.alive) : 0 ≤ (model.strainOf now i).growthRate (model.reading now i) := by
  have bounded : ((model.strain (now.cell i).mark.strain).growthBound
      (model.rangeOf (now.cell i).mark.strain) none).any Bound.isNonneg :=
    (Strain.facts (isSound_strain sound _)).growth
  obtain ⟨x, x_eq, sign⟩ := (Option.any_eq_true _ _).mp bounded
  exact ((Sight.reads (number := (now.cell i).mark.strain) (values := limits.values)
    limits.finite).growthRate (absent := none) (by simp) x_eq).nonneg sign
    (within.sight bears i)

/-- A load slows growth or leaves it. -/
theorem InRange.shareOf_mem (within : InRange limits reach now.toState) (bears : model.Bears now)
    (i : now.alive) : model.shareOf now i ∈ Set.Icc 0 1 :=
  (within.sight bears i).share_mem

/-- **No cell in range shrinks.** -/
theorem InRange.growing_nonneg (sound : model.isSound) (within : InRange limits reach now.toState)
    (bears : model.Bears now) (i : now.alive) : 0 ≤ model.growing now i :=
  mul_nonneg (within.growthRate_nonneg sound bears i) (within.shareOf_mem bears i).1

variable (limits)

/-- **One constant for all cells in range.** What a cell has of its reading, and of what a load
leaves of its growth, is at most a multiple of monomials of the census, if it is one of the same
monomials of what the cell reads. -/
private theorem exists_value_le (covered : model.coversDevice)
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
      Within (list (now.cell i).mark.strain) (census now.toState reach) K →
        value (now.cell i).mark.strain (model.reading now i) (model.shareOf now i) ≤
          C * total (list (now.cell i).mark.strain) (census now.toState reach) := by
  obtain ⟨W, one_le, read_le⟩ := exists_read_le covered limits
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
    below range.census_nonneg) C_nonneg

/-- **One constant for the growth of all cells in range.** -/
theorem exists_growth_le (sound : model.isSound) (covered : model.coversDevice) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now)
      (i : now.alive),
      Within (model.rise (now.cell i).mark.strain (model.strainOf now i).growth)
          (census now.toState reach) K →
        model.growing now i ≤
          C * total (model.rise (now.cell i).mark.strain (model.strainOf now i).growth)
            (census now.toState reach) :=
  exists_value_le limits covered
    (fun s reading share => (model.strain s).growthRate reading * share)
    (fun s => model.rise s (model.strain s).growth) (fun K s => by
      obtain ⟨C, C_nonneg, bound⟩ := exists_growthRate_le (isSound_strain sound s)
        limits.finite K
      refine ⟨C, C_nonneg, fun sight within => ?_⟩
      obtain ⟨nonneg, le⟩ := bound sight within
      exact (mul_le_of_le_one_right nonneg sight.share_mem.2).trans le) K

/-- **One constant for a rate of all cells in range.** -/
theorem exists_rate_le (covered : model.coversDevice)
    (rule : Fin model.names.strains → Option (Rule model.names)) (v : model.names.Quantity)
    (keeps : ∀ s, (model.strain s).keepsNonneg (model.rangeOf s) (rule s) v) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now)
      (i : now.alive),
      Within (model.rise (now.cell i).mark.strain (rule (now.cell i).mark.strain))
          (census now.toState reach) K →
        (model.strainOf now i).valueOf (model.reading now i)
            (model.growing now i * (now.cell i).rest.B)
            (rule (now.cell i).mark.strain) ≤
          C * total (model.rise (now.cell i).mark.strain (rule (now.cell i).mark.strain))
            (census now.toState reach) :=
  exists_value_le limits covered
    (fun s reading share => (model.strain s).valueOf reading
      ((model.strain s).growthRate reading * share * reading.cell.rest.B) (rule s))
    (fun s => model.rise s (rule s)) (fun K s => exists_valueOf_le (keeps s) limits.finite K) K

/-- **The speed at which a cell swims**, backward where it is negative. -/
noncomputable def swimmingOf (now : model.Posture) (i : now.alive) : ℝ :=
  (model.strainOf now i).valueOf (model.reading now i) 0 (model.strainOf now i).swimming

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
theorem exists_length_le (sound : model.isSound) (covered : model.coversDevice) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .length) (census now.toState reach) K → ∀ i : now.alive,
        model.growing now i * (now.cell i).rest.L ≤
          C * total (model.production .length) (census now.toState reach) := by
  obtain ⟨C, C_nonneg, growth⟩ := exists_growth_le limits sound covered K
  have subset s : (model.rise s (model.strain s).growth).map (· + of .length) ⊆
      model.production .length := fun t t_mem =>
    List.mem_flatMap.mpr ⟨s, List.mem_finRange s, t_mem⟩
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ .length .length subset K
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun reach now range bears within i => ?_⟩
  have L_le : (now.cell i).rest.L ≤ census now.toState reach .length :=
    (le_abs_self _).trans (norm_le_pi_norm (fun i => (now.cell i).rest.L) i)
  have rate := growth reach now range bears i (within_of_map (subset _) within)
  calc _ ≤ C * total _ (census now.toState reach) * census now.toState reach .length :=
        mul_le_mul rate L_le (now.cell i).rest.L_pos.le
          (mul_nonneg C_nonneg (total_nonneg range.census_nonneg))
    _ = C * (total _ (census now.toState reach) * census now.toState reach .length) :=
        mul_assoc _ _ _
    _ ≤ C * (D * _) := mul_le_mul_of_nonneg_left
        (part _ _ range.census_nonneg within) C_nonneg
    _ = _ := (mul_assoc _ _ _).symm

/-- **The colony gains biomass** no faster than the check says. -/
theorem exists_gain_le (sound : model.isSound) (covered : model.coversDevice) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .colony) (census now.toState reach) K →
        ∑ i, model.growing now i * (now.cell i).rest.B ≤
          C * total (model.production .colony) (census now.toState reach) := by
  obtain ⟨C, C_nonneg, growth⟩ := exists_growth_le limits sound covered K
  have subset s : (model.rise s (model.strain s).growth).map (· + of .colony) ⊆
      model.production .colony := fun t t_mem =>
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, t_mem⟩))
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ .colony .colony subset K
  have E_nonneg : 0 ≤ Real.pi * limits.thinnest ^ 2 := by positivity
  set E := Real.pi * limits.thinnest ^ 2
  refine ⟨C * D * (E * (model.names.strains : ℝ)), by positivity,
    fun reach now range bears within => ?_⟩
  set y := census now.toState reach
  have y_nonneg : 0 ≤ y := range.census_nonneg
  have B_nonneg (i : now.alive) : 0 ≤ (now.cell i).rest.B :=
    (by have := limits.thinnest_pos; positivity : (0 : ℝ) ≤ 2 * Real.pi * limits.thinnest ^ 3).trans
      (range.orderly.le_B limits.thinnest_pos i)
  let sum := ∑ s, total (model.rise s (model.strain s).growth) y
  have each (i : now.alive) : model.growing now i ≤
      C * sum :=
    (growth reach now range bears i (within_of_map (subset _) within)).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun s => total (model.rise s (model.strain s).growth) y)
        (fun s _ => total_nonneg y_nonneg) (Finset.mem_univ _)) C_nonneg)
  have sum_nonneg : 0 ≤ sum := Finset.sum_nonneg fun s _ => total_nonneg y_nonneg
  have parts : sum * reach ≤ model.names.strains * (D * total (model.production .colony) y) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => part s y y_nonneg within).trans_eq ?_
    simp
  calc _ ≤ ∑ i, C * sum * (now.cell i).rest.B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (each i) (B_nonneg i)
    _ = C * sum * now.biomass := (Finset.mul_sum _ _ _).symm
    _ ≤ C * sum * (E * reach) := mul_le_mul_of_nonneg_left range.biomass_le (by positivity)
    _ = C * E * (sum * reach) := by ring
    _ ≤ C * E * (model.names.strains * (D * total (model.production .colony) y)) :=
        mul_le_mul_of_nonneg_left parts (by positivity)
    _ = _ := by ring

/-- **Cells swim** no faster than the check says. -/
theorem exists_swimming_le (sound : model.isSound) (covered : model.coversDevice)
    (pushes : model.mechanics.enabled) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .colony) (census now.toState reach) K → ∀ i : now.alive,
        |swimmingOf now i| ≤ C * total (model.production .colony) (census now.toState reach) := by
  let list (s : Fin model.names.strains) := model.rise s (model.strain s).swimming ++
    model.fall s (model.strain s).swimming
  obtain ⟨C, C_nonneg, speed⟩ := exists_value_le limits covered
    (fun s reading _ => |(model.strain s).valueOf reading 0 (model.strain s).swimming|) list
    (fun K s => exists_abs_valueOf_le (Strain.facts (isSound_strain sound s)).swimming
      limits.finite K) K
  have subset s : list s ⊆ model.production .colony := fun t t_mem => by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [ite_eq_left pushes]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, t_mem⟩)
  obtain ⟨D, D_nonneg, part⟩ := exists_constant (Set.finite_univ (α := Fin model.names.strains))
    (P := fun s D => ∀ q, 0 ≤ q → total (list s) q ≤ D * total (model.production .colony) q)
    (fun s _ => exists_total_le_of_subset (subset s))
    (fun s C D le holds q q_nonneg => (holds q q_nonneg).trans
      (mul_le_mul_of_nonneg_right le (total_nonneg q_nonneg)))
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun reach now range bears within i => ?_⟩
  rw [mul_assoc]
  exact (speed reach now range bears i (within.of_subset (subset _))).trans
    (mul_le_mul_of_nonneg_left (part _ trivial _ range.census_nonneg) C_nonneg)

/-- A particle has a biomass of at least that of a sphere of the least radius. -/
theorem le_B_particleRod (m : Fin model.names.strains) (x : ℝ³) :
    2 * Real.pi * limits.thinnest ^ 3 ≤ (model.particleRod m x).B :=
  Rod.le_B _ limits.thinnest_pos.le
    ((limits.thinnest_le_radius m).trans_eq (model.r_particleRod m x).symm)

/-- A colony within its reach has cells of at most its biomass. -/
theorem InRange.B_le {reach : ℝ} {state : model.State} (range : InRange limits reach state)
    (i : state.alive) : (state.cell i).rest.B ≤ Real.pi * limits.thinnest ^ 2 * reach :=
  (Finset.single_le_sum (f := fun i => (state.cell i).rest.B)
    (fun i _ => (state.cell i).rest.B_pos.le) (Finset.mem_univ i)).trans range.biomass_le

/-- **Cells shed** no faster than the check says. -/
theorem exists_shedding_le (sound : model.isSound) (covered : model.coversDevice)
    (m : Fin model.names.strains) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production .colony) (census now.toState reach) K → ∀ i : now.alive,
        model.shedding now i m ≤
          C * total (model.production .colony) (census now.toState reach) := by
  obtain ⟨C, C_nonneg, rate⟩ := exists_value_le limits covered
    (fun s reading _ => (model.strain s).valueOf reading 0 ((model.strain s).shedding m))
    (fun s => model.rise s ((model.strain s).shedding m))
    (fun K s => exists_rule_le ((Strain.facts (isSound_strain sound s)).shedding m)
      limits.finite K) K
  have subset s : (model.rise s ((model.strain s).shedding m)).map (· + of .colony) ⊆
      model.production .colony := fun t t_mem =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
      List.mem_flatMap.mpr ⟨m, List.mem_finRange m, t_mem⟩⟩)
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ .colony .colony subset K
  have thin := limits.thinnest_pos
  set E := Real.pi * limits.thinnest ^ 2
  set B₀ := 2 * Real.pi * limits.thinnest ^ 3
  have E_pos : 0 < E := by positivity
  have B₀_pos : 0 < B₀ := by positivity
  refine ⟨C * D * (E / B₀), by positivity, fun reach now range bears within i => ?_⟩
  set y := census now.toState reach
  have y_nonneg : 0 ≤ y := range.census_nonneg
  have reach_nonneg := range.reach_nonneg
  set T := total (model.rise (now.cell i).mark.strain
    ((model.strain (now.cell i).mark.strain).shedding m)) y
  have T_nonneg : 0 ≤ T := total_nonneg y_nonneg
  have value : max ((model.strainOf now i).valueOf (model.reading now i) 0
      ((model.strainOf now i).shedding m)) 0 ≤ C * T :=
    max_le (rate reach now range bears i (within_of_map (subset _) within)) (by positivity)
  have share : (now.cell i).rest.B / (model.particleRod m 0).B ≤ E * reach / B₀ :=
    div_le_div₀ (by positivity) (range.B_le limits i) B₀_pos (le_B_particleRod limits m 0)
  have product : T * reach ≤ D * total (model.production .colony) y := part _ y y_nonneg within
  calc _ ≤ C * T * (E * reach / B₀) := mul_le_mul value share
        (div_nonneg (now.cell i).rest.B_pos.le (model.particleRod m 0).B_pos.le) (by positivity)
    _ = C * (E / B₀) * (T * reach) := by ring
    _ ≤ C * (E / B₀) * (D * total (model.production .colony) y) :=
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

/-- **One bound for what a rule states** in all cells of a colony whose census is at most `K`. -/
private theorem exists_size_le (covered : model.coversDevice)
    (rule : Fin model.names.strains → Option (Rule model.names))
    (meets : ∀ s, Strain.meets (rule s) ((model.strain s).rules (model.rangeOf s) none)
      fun _ => true) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      (∀ v, census now.toState reach v ≤ K) → ∀ i,
        (model.strainOf now i).valueOf (model.reading now i) 0
          (rule (now.cell i).mark.strain) ≤ Λ := by
  let list (s : Fin model.names.strains) := model.rise s (rule s)
  obtain ⟨C, C_nonneg, rate⟩ := exists_value_le limits covered
    (fun s reading _ => (model.strain s).valueOf reading 0 (rule s)) list
    (fun K s => exists_rule_le (meets s) limits.finite K) K
  choose D D_nonneg small using fun s => exists_total_le_of_le (list s) K
  refine ⟨C * ∑ s, D s, mul_nonneg C_nonneg (Finset.sum_nonneg fun s _ => D_nonneg s),
    fun reach now range bears le i => ?_⟩
  refine (rate reach now range bears i fun _ _ v _ => le v).trans
    (mul_le_mul_of_nonneg_left ?_ C_nonneg)
  exact (small _ _ range.census_nonneg fun _ _ w _ => le w).trans
    (Finset.single_le_sum (fun s _ => D_nonneg s) (Finset.mem_univ _))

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

/-- **One rate for the random events** of all cells of a colony whose census is at most `K`. -/
theorem exists_hazard_le (sound : model.isSound) (covered : model.coversDevice) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      (∀ v, census now.toState reach v ≤ K) → ∀ i sort, model.hazard now i sort ≤ Λ := by
  obtain ⟨Λ, Λ_nonneg, slow⟩ := exists_size_le limits covered
    (fun s => (model.strain s).tumbling)
    (fun s => (Strain.facts (isSound_strain sound s)).tumbling) K
  choose Λ' Λ'_nonneg slow' using fun j => exists_size_le limits covered
    (propensityOf model j) (meets_propensityOf sound j) K
  choose Χ Χ_nonneg shed using fun m => exists_size_le limits covered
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
  suffices bound : ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
      (_ : model.Bears now), (∀ v, census now.toState reach v ≤ K) → ∀ i sort,
        model.hazard now i sort ≤ Λ + ∑ j, Λ' j ∨ model.hazard now i sort ≤ Μ ∨
          model.hazard now i sort ≤ Ν by
    refine ⟨Λ + ∑ j, Λ' j + Μ + Ν, by positivity, fun reach now range bears le i sort => ?_⟩
    rcases bound reach now range bears le i sort with le | le | le <;> linarith
  intro reach now range bears le i sort
  cases sort with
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
    refine .inr (.inr (mul_le_mul (max_le value all_shed) ?_
      (div_nonneg (now.cell i).rest.B_pos.le (model.particleRod m 0).B_pos.le) all_shed))
    exact div_le_div₀ (by positivity) ((range.B_le limits i).trans
      (mul_le_mul_of_nonneg_left reach_le (by positivity))) (by positivity)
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
theorem exists_reacting_le (sound : model.isSound) (covered : model.coversDevice)
    (p : Fin model.names.properties) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production (.count p)) (census now.toState reach) K → ∀ i : now.alive,
        ∑ sort, model.gainOf p sort * model.hazard now i sort ≤
          C * total (model.production (.count p)) (census now.toState reach) := by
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
  have subset j s : model.rise s (rule j s) ⊆ model.production (.count p) := fun t t_mem => by
    refine List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.mem_append_left _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩)⟩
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
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production (.count p)) (census now.toState reach) K → ∀ i : now.alive,
        model.gainOf p sort * model.hazard now i sort ≤
          C * total (model.production (.count p)) (census now.toState reach) := by
    cases sort with
    | tumble | meet | shed => exact ⟨0, le_rfl, fun _ _ _ _ _ _ => by simp [gainOf]⟩
    | react s j =>
      obtain ⟨C, C_nonneg, rate⟩ := exists_value_le limits covered
        (fun s reading _ => (model.strain s).valueOf reading 0 (rule j s))
        (fun s => model.rise s (rule j s))
        (fun K s => exists_rule_le (meets j s) limits.finite K) K
      obtain ⟨D, D_nonneg, longer⟩ := exists_total_le_of_subset (subset j s)
      refine ⟨model.gainOf p (.react s j) * (C * D), by positivity,
        fun reach now range bears within i => ?_⟩
      have total_nonneg := total_nonneg (list := model.production (.count p)) range.census_nonneg
      rw [mul_assoc]
      by_cases adds : model.gainOf p (.react s j) = 0
      · simp [adds]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      change model.reacting now i s j ≤ _
      have made_nonneg : 0 ≤ C * D * total (model.production (.count p))
        (census now.toState reach) := by positivity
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
          exact mul_le_mul_of_nonneg_left (longer _ range.census_nonneg) C_nonneg
        · exact made_nonneg
  choose C C_nonneg bound using each
  refine ⟨∑ sort, C sort, Finset.sum_nonneg fun sort _ => C_nonneg sort,
    fun reach now range bears within i => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun sort _ => bound sort reach now range bears within i

/-- **A cell makes a species** no faster than the check says. -/
theorem exists_expression_le (sound : model.isSound) (covered : model.coversDevice)
    (s : Fin model.names.species) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production (.species s)) (census now.toState reach) K → ∀ i : now.alive,
        (model.strainOf now i).valueOf (model.reading now i)
            (model.growing now i * (now.cell i).rest.B)
            ((model.strainOf now i).expression s) ≤
          C * total (model.production (.species s)) (census now.toState reach) := by
  have keeps n : (model.strain n).keepsNonneg (model.rangeOf n)
      ((model.strain n).expression s) (.species s) :=
    (Strain.facts (isSound_strain sound n)).expression s
  obtain ⟨C, C_nonneg, rate⟩ := exists_rate_le limits covered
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
    (mul_le_mul_of_nonneg_left (part _ trivial _ range.census_nonneg) C_nonneg)

/-- **The cells release a signal** no faster than the check says. -/
theorem exists_release_le (sound : model.isSound) (covered : model.coversDevice)
    (k : Fin model.names.signals) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (reach : ℝ) (now : model.Posture)
      (_ : InRange limits reach now.toState) (_ : model.Bears now),
      Within (model.production (.signal k)) (census now.toState reach) K →
        ∑ i, max ((model.strainOf now i).valueOf (model.reading now i)
            (model.growing now i * (now.cell i).rest.B)
            ((model.strainOf now i).exchange k)) 0 ≤
          C * total (model.production (.signal k)) (census now.toState reach) := by
  have keeps n : (model.strain n).keepsNonneg (model.rangeOf n)
      ((model.strain n).exchange k) (.signal k) :=
    (Strain.facts (isSound_strain sound n)).exchange k
  obtain ⟨C, C_nonneg, rate⟩ := exists_rate_le limits covered
    (fun n => (model.strain n).exchange k) (.signal k) keeps K
  have subset n : (model.rise n ((model.strain n).exchange k)).map (· + of .colony) ⊆
      model.production (.signal k) := fun t t_mem =>
    List.mem_flatMap.mpr ⟨n, List.mem_finRange n, t_mem⟩
  obtain ⟨D, D_nonneg, part⟩ := exists_part_le _ (.signal k) .colony subset K
  have thin := limits.thinnest_pos
  refine ⟨C * D * (model.names.strains / (2 * limits.thinnest)), by positivity,
    fun reach now range bears within => ?_⟩
  set y := census now.toState reach
  have y_nonneg : 0 ≤ y := range.census_nonneg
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
  have parts : sum * reach ≤
      model.names.strains * (D * total (model.production (.signal k)) y) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => part s y y_nonneg within).trans_eq ?_
    simp
  have cells : (now.alive.card : ℝ) ≤ reach / (2 * limits.thinnest) := by
    rw [le_div_iff₀ (by positivity)]
    have mass := (range.orderly.card_le thin).trans range.biomass_le
    have pos : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ pos
    linarith
  calc _ ≤ ∑ _i : now.alive, C * sum := Finset.sum_le_sum fun i _ => each i
    _ = now.alive.card * (C * sum) := by simp
    _ ≤ reach / (2 * limits.thinnest) * (C * sum) :=
        mul_le_mul_of_nonneg_right cells (mul_nonneg C_nonneg sum_nonneg)
    _ = C / (2 * limits.thinnest) * (sum * reach) := by ring
    _ ≤ C / (2 * limits.thinnest) *
          (model.names.strains * (D * total (model.production (.signal k)) y)) :=
        mul_le_mul_of_nonneg_left parts (by positivity)
    _ = _ := by ring

end Model

end MicroSimulator
