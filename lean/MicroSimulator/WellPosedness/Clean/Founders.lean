module

public import MicroSimulator.WellPosedness.Clean.Replay /- Twins, IsQuiet -/
public import MicroSimulator.Document.Meaning.Start /- founding -/

/-!
# The founders of such a colony

The colony that a document founds is one of those that `IsSimple` describes, `isSimple_founding`. No
founder has waited for anything, and in a strain whose cells die none is so long that a daughter
could divide at once.

The lengths at which the founders divide come from a number for each. `withFirst u v` puts the
numbers `v` in the place of those among all the numbers `u` that are drawn for the founders. The
colony varies continuously with `v`, `continuous_founding`, and to change `v` is to put other
lengths in the place of the old ones, `founding_again`. So the founders are in one range for all
`v`, `exists_inRange_founding`. The length itself is drawn from a distribution with a density. It is
in a set of measure zero with probability zero, `volume_drawnLength`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits}

/-- **The numbers of the founders** with others `v` for the lengths at which they divide. -/
def withFirst (u : ℕ → ℕ → unitInterval) (v : ℕ → unitInterval) (n : ℕ) : ℕ → unitInterval :=
  Function.update (u n) 0 (v n)

/-- **The length that a number draws**, zero for a strain that states none. -/
noncomputable def drawnLength (s : Fin model.names.strains) (x : unitInterval) : ℝ :=
  (model.strain s).divisionLength.elim 0 (·.sample x)

/-- **A length drawn again**, with the number `x'` in place of `x`, for the cell `name`. -/
noncomputable def drawnAgain (name : Name) (x x' : unitInterval) (other : Name)
    (s : Fin model.names.strains) (D : ℝ) : ℝ :=
  if other = name then D - drawnLength s x + drawnLength s x' else D

/-- The length at which a cell divides is what is drawn, and for some strains what it was born
with. -/
theorem nextDivision_again (s : Fin model.names.strains) (x x' : unitInterval) (l : ℝ) :
    (model.strain s).nextDivision x' l =
      (model.strain s).nextDivision x l - drawnLength s x + drawnLength s x' := by
  unfold Strain.nextDivision drawnLength
  cases (model.strain s).divisionLength with
  | none => simp
  | some length =>
    simp only [Option.elim_some]
    ring

/-- To raise a rod keeps its length. -/
private theorem l_raised (rod : Rod) : (model.raised rod).l = rod.l := by
  unfold raised
  split <;> rfl

section Drawn

variable (drawn : model.drawsLengths)
include drawn

/-- What is drawn varies continuously with the number. -/
theorem continuous_drawnLength (s : Fin model.names.strains) :
    Continuous (drawnLength (model := model) s) := by
  unfold drawnLength
  cases divides : (model.strain s).divisionLength with
  | none => exact continuous_const
  | some length =>
    obtain ⟨lower, upper, rfl, -⟩ := ((drawsLengths_facts drawn).2 s).divisionLength length divides
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)

/-- **What is drawn is in a set of measure zero with probability zero.** -/
theorem volume_drawnLength {s : Fin model.names.strains}
    (divides : (model.strain s).divisionLength ≠ none) (c : ℝ) {N : Set ℝ} (null : volume N = 0) :
    volume {x : unitInterval | c + drawnLength (model := model) s x ∈ N} = 0 := by
  obtain ⟨length, divides⟩ := Option.ne_none_iff_exists'.mp divides
  obtain ⟨lower, upper, rfl, less, -⟩ :=
    ((drawsLengths_facts drawn).2 s).divisionLength length divides
  have less : (0 : ℝ) < upper - lower := sub_pos.mpr (by exact_mod_cast less)
  have line : volume ((fun x : ℝ => (upper - lower : ℝ) * x) ⁻¹'
      ((fun y : ℝ => (c + lower) + y) ⁻¹' N)) = 0 := by
    rw [Real.volume_preimage_mul_left less.ne', measure_preimage_add, null, mul_zero]
  have same : {x : unitInterval | c + drawnLength (model := model) s x ∈ N} =
      Subtype.val ⁻¹' ((fun x : ℝ => (upper - lower : ℝ) * x) ⁻¹'
        ((fun y : ℝ => (c + lower) + y) ⁻¹' N)) := by
    ext x
    have value : drawnLength (model := model) s x = lower + (upper - lower) * x := by
      simp [drawnLength, divides, Distribution.sample, Spread.sample]
    simp only [mem_ofPred_eq, mem_preimage, value, add_assoc]
  rw [same]
  exact (comap_subtype_coe_apply measurableSet_Icc volume _).trans
    (measure_mono_null (image_preimage_subset _ _) line)

variable (sound : model.isSound) (u : ℕ → ℕ → unitInterval)
include sound

/-- **The founders are such a colony**, none of them is too long, and none has waited. -/
theorem isSimple_founding (inRange : ∃ reach, InRange limits reach (model.founding u)) :
    IsSimple limits (model.founding u) ∧ HasShortDaughters (model.founding u) ∧
      ∀ draws : Draws model.names.Chance, (∀ event, 0 < (draws event).1) →
        ∀ name event, past draws (model.founding u) (name, some event) < 0 := by
  have allowed := isStart_founding sound u
  have facts (i : (model.founding u).alive) :
      let founder := model.founders[(i : Name).headI]'(head_lt i.2)
      ∀ length, (model.strain founder.1).divisionLength = some length →
        ∀ lower upper, length = ⟨.uniform lower upper, none, none⟩ →
        2 * ((model.rangeOf founder.1).greatestRadius : ℝ) ≤
            ((model.founding u).cell i).mark.divisionLength ∧
        ((model.strain founder.1).addsLength = false →
            ((model.founding u).cell i).mark.divisionLength ≤ (upper : ℝ)) ∧
        ((model.strain founder.1).mayBeLong = false →
            ((model.founding u).cell i).rest.l ≤
              lower + 2 * ((model.rangeOf founder.1).leastRadius : ℝ)) := by
    intro founder length divides lower upper even
    obtain ⟨lower', upper', even', less, wide, -, short⟩ :=
      ((drawsLengths_facts drawn).2 founder.1).divisionLength length divides
    have member : founder.2 ∈ (model.strain founder.1).founders :=
      mem_founders (List.getElem_mem _)
    have short := short founder.2 member
    subst even
    simp only [Distribution.mk.injEq, Spread.uniform.injEq, and_true] at even'
    obtain ⟨rfl, rfl⟩ := even'
    have l_eq : ((model.founding u).cell i).rest.l = ((founder.2.length : ℚ) : ℝ) :=
      (l_raised _).trans rfl
    have D_eq : ((model.founding u).cell i).mark.divisionLength =
        (if (model.strain founder.1).addsLength then ((founder.2.length : ℚ) : ℝ) else 0) +
          ((lower : ℝ) + (upper - lower) * u (i : Name).headI 0) := by
      change (model.strain founder.1).nextDivision (u (i : Name).headI 0) _ = _
      unfold Strain.nextDivision
      rw [divides]
      rfl
    have unit := (u (i : Name).headI 0).2
    have wide : (2 : ℝ) * ((model.rangeOf founder.1).greatestRadius : ℝ) ≤ lower := by
      exact_mod_cast wide
    have less : (lower : ℝ) < upper := by exact_mod_cast less
    have length_nonneg : (0 : ℝ) ≤ ((founder.2.length : ℚ) : ℝ) := by
      exact_mod_cast founder.2.length.2
    set v : ℝ := (u (i : Name).headI 0 : ℝ)
    have more := mul_nonneg (sub_nonneg.mpr less.le) unit.1
    have most := mul_le_of_le_one_right (sub_nonneg.mpr less.le) unit.2
    rw [D_eq, l_eq]
    refine ⟨?_, fun not => ?_, fun limited => ?_⟩
    · split_ifs <;> linarith
    · rw [ite_eq_right (by simp [not])]
      linarith
    · have short : ((founder.2.length : ℚ) : ℝ) -
          2 * ((model.rangeOf founder.1).leastRadius : ℝ) ≤ lower := by
        exact_mod_cast short.resolve_left (by simp [limited])
      linarith
  refine ⟨⟨inRange, fun i i_mem => ?_, fun i i_mem j j_mem before => ?_, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl, fun i length divides lower upper even => ?_⟩,
    fun i length divides lower upper even limited => ?_, fun draws wait_pos name event => ?_⟩
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp i_mem
    exact .inl ⟨n, rfl⟩
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp i_mem
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp j_mem
    exact before.eq_of_length rfl
  · have := facts i length divides lower upper even
    exact ⟨this.1, this.2.1⟩
  · have pressed : ((model.founding u).cell i).pressed.l = ((model.founding u).cell i).rest.l :=
      congrArg Rod.l (Cell.pressed_eq rfl)
    exact pressed.trans_le ((facts i length divides lower upper even).2.2 limited)
  · refine not_le.mp fun reached => ?_
    have awaits := awaits_of_past reached
    rw [past, ite_eq_left awaits] at reached
    obtain ⟨cell, found, -⟩ := awaits
    have here := mem_of_look found
    simp only [course, threshold, look_of_mem here, Option.elim_some] at reached
    have waited : ((model.founding u).cell ⟨name, here⟩).waited event.1 = 0 := rfl
    have := wait_pos (name, some event)
    linarith

omit sound in
/-- **They vary continuously with the numbers for their lengths.** -/
theorem continuous_founding : Continuous fun v => model.founding (withFirst u v) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  refine State.tendsto_of_names (.of_forall fun _ => rfl)
    (fun i w => (model.founding (withFirst u w)).cell i) (fun i => ?_)
      (fun i => .of_forall fun _ _ => rfl) tendsto_const_nhds tendsto_const_nhds
  set n := (i : Name).headI
  have length : Tendsto (fun w => ((model.founding (withFirst u w)).cell i).mark.divisionLength)
      (𝓝 v) (𝓝 ((model.founding (withFirst u v)).cell i).mark.divisionLength) := by
    set founder := model.founders[(i : Name).headI]'(head_lt i.2)
    have value (w : ℕ → unitInterval) :
        ((model.founding (withFirst u w)).cell i).mark.divisionLength =
          (model.strain founder.1).nextDivision (v n) (founder.2.length : ℚ) -
            drawnLength founder.1 (v n) + drawnLength founder.1 (w n) := by
      refine Eq.trans ?_ (nextDivision_again founder.1 (v n) (w n) _)
      exact congrArg ((model.strain founder.1).nextDivision · _) (Function.update_self _ _ _)
    simp only [value]
    exact tendsto_const_nhds.add
      ((((continuous_drawnLength drawn founder.1).comp (continuous_apply n))).tendsto v)
  have other (w : ℕ → unitInterval) (k : ℕ) : withFirst u w n (k + 1) = u n (k + 1) :=
    Function.update_of_ne (by simp) _ _
  have others (w : ℕ → unitInterval) : (model.founding (withFirst u w)).cell i =
      withLength ((model.founding (withFirst u v)).cell i)
        ((model.founding (withFirst u w)).cell i).mark.divisionLength := by
    simp only [founding, founderCell, foundedCell, withLength]
    simp only [show (i : Name).headI = n from rfl, other]
  have near := length
  refine Tendsto.congr (fun w => (others w).symm) ?_
  refine Cell.tendsto tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds (fun _ => tendsto_const_nhds) ?_ (fun _ => .of_forall fun _ => rfl)
      fun _ => tendsto_const_nhds
  exact Mark.tendsto (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) near tendsto_const_nhds
    tendsto_const_nhds

end Drawn

/-- **To draw the lengths of the founders again** is to put them in the place of the old ones. -/
theorem founding_again (u : ℕ → ℕ → unitInterval) (v v' : ℕ → unitInterval) :
    model.founding (withFirst u v') = relength (fun name s D =>
      D - drawnLength s (v name.headI) + drawnLength s (v' name.headI))
        (model.founding (withFirst u v)) := by
  refine congrArg (fun cell => (⟨0, _, cell, _⟩ : model.State)) (funext fun i => ?_)
  obtain ⟨name, alive⟩ := i
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp alive
  have other (w : ℕ → unitInterval) (k : ℕ) : withFirst u w m (k + 1) = u m (k + 1) :=
    Function.update_of_ne (by simp) _ _
  have zero (w : ℕ → unitInterval) : withFirst u w m 0 = w m := Function.update_self _ _ _
  have bound : m < model.founders.length := head_lt alive
  simp only [founding, founderCell, foundedCell, withLength, newLength, List.headI_cons, other,
    zero]
  rw [nextDivision_again model.founders[m].1 (v m) (v' m)]

/-- Lengths that are the same for the cells of a state make the same state. -/
theorem relength_congr {f g : Name → Fin model.names.strains → ℝ → ℝ} {state : model.State}
    (same : ∀ name ∈ state.alive, ∀ s D, f name s D = g name s D) :
    relength f state = relength g state :=
  congrArg (fun cell => (⟨state.t, state.alive, cell, state.c⟩ : model.State)) (funext fun i =>
    congrArg (withLength (state.cell i)) (same i i.2 _ _))

/-- **To draw that of one founder again** changes no other. -/
theorem founding_update (u : ℕ → ℕ → unitInterval) (v : ℕ → unitInterval) (n : ℕ)
    (x x' : unitInterval) : model.founding (withFirst u (Function.update v n x')) =
      relength (drawnAgain [n] x x') (model.founding (withFirst u (Function.update v n x))) := by
  rw [founding_again u (Function.update v n x)]
  refine relength_congr fun name alive s D => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp alive
  unfold drawnAgain
  by_cases same : m = n
  · subst same
    simp
  · rw [ite_eq_right (by simpa using same)]
    simp [Function.update_of_ne same]

/-- **Other lengths leave a state in range**, of a farther reach. -/
theorem InRange.relength {reach : ℝ} {state : model.State} (inRange : InRange limits reach state)
    (f : Name → Fin model.names.strains → ℝ → ℝ) :
    ∃ far, InRange limits far (Model.relength f state) := by
  set length : state.alive → ℝ := fun i => |newLength f i (state.cell i).mark|
  have le (i : state.alive) : length i ≤ ∑ j, length j :=
    Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have more : 0 ≤ ∑ j, length j := Finset.sum_nonneg fun j _ => abs_nonneg _
  have far := inRange.mono (max_le_max_left reach more |>.trans' (le_max_left _ _) :
    reach ≤ max reach (∑ j, length j))
  exact ⟨max reach (∑ j, length j), { far with
    orderly := { far.orderly with }
    divisionLength_le := fun i _ => (le i).trans (le_max_right _ _) }⟩

/-- **The founders are in one range**, whatever is drawn for their lengths. -/
theorem exists_inRange_founding (sound : model.isSound) (u : ℕ → ℕ → unitInterval) :
    ∃ limits : model.Limits, ∀ v, ∃ reach,
      InRange limits reach (model.founding (withFirst u v)) := by
  obtain ⟨limits, _, inRange⟩ :=
    IsStart.exists_inRange sound (isStart_founding sound (withFirst u 0))
  exact ⟨limits, fun v => founding_again u 0 v ▸ inRange.relength _⟩

end MicroSimulator.Model
