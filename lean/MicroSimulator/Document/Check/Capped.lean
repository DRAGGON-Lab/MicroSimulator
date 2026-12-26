module

public import MicroSimulator.Document.Check.Valid /- Model.capped, Model.isSound -/

/-!
# The check does not ask how long cells may be

`Model.capped` is a document in which growth takes no cell for longer than some number, the cap.
The check of such a document only uses that there is a cap, so its answer is the same for all of
them: `isSound_capped` and `isCovered_capped`. Where all cells of a document divide in time, the
check looks at the one with the cap zero, and its answer holds for a cap that is longer than any
cell of the colony.

Most of what the check asks does not look at growth at all, and is the same as in the document
without a cap.
-/

@[expose] public section

namespace MicroSimulator.Model

open Document

variable {model : Model} (a b : ℚ≥0)

/-! ### What does not look at growth -/

private theorem rangeAfter_capped (n : ℕ) (s : Fin model.names.strains) :
    (model.capped a).rangeAfter n s = model.rangeAfter n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold rangeAfter
    exact congrArg (fun f : Fin model.names.strains → Range model.names =>
      ((List.finRange _).filter (model.becomes · s)).foldl
        (fun range other => (model.strain s).joined range (f other))
          ((model.strain s).founded model.mechanics.enabled model.counts)) (funext ih)

/-- A cap leaves the range of every strain. -/
theorem rangeOf_capped : (model.capped a).rangeOf = model.rangeOf :=
  funext fun s => rangeAfter_capped (model := model) a model.names.strains s

private theorem familyWithin_capped (n : ℕ) (s : Fin model.names.strains) :
    (model.capped a).familyWithin s n = model.familyWithin s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun found : Finset (Fin model.names.strains) => found ∪
      Finset.univ.filter fun other => ∃ known ∈ found,
        model.becomes known other ∨ model.becomes other known) ih

/-- **A cap leaves what the theorem covers.** -/
theorem isCovered_capped : (model.capped a).isCovered = model.isCovered :=
  rfl

private theorem multiplies_capped : (model.capped a).multiplies = model.multiplies :=
  funext fun s => funext fun q => congrArg (fun family : Finset (Fin model.names.strains) =>
    decide (∃ other ∈ family, model.multipliesNow other q))
      (familyWithin_capped (model := model) a _ s)

private theorem raises_capped : (model.capped a).raises = model.raises :=
  funext fun s => funext fun q => congrArg (fun family : Finset (Fin model.names.strains) =>
    decide (∃ other ∈ family, model.raisesNow other q))
      (familyWithin_capped (model := model) a _ s)

private theorem sheds_capped : (model.capped a).sheds = model.sheds :=
  funext fun s => congrArg (fun family : Finset (Fin model.names.strains) =>
    decide (∃ other ∈ family, model.shedsNow other)) (familyWithin_capped (model := model) a _ s)

private theorem isLineal_capped : (model.capped a).isLineal = model.isLineal := by
  unfold isLineal
  rw [rangeOf_capped, multiplies_capped, raises_capped]
  rfl

private theorem fits_capped : (model.capped a).fits = model.fits := by
  unfold fits
  rw [rangeOf_capped]
  rfl

private theorem isPooled_capped : (model.capped a).isPooled = model.isPooled := by
  unfold isPooled
  rw [rangeOf_capped]
  rfl

private theorem isMatrix_capped : (model.capped a).isMatrix = model.isMatrix := by
  unfold isMatrix
  rw [sheds_capped, multiplies_capped, raises_capped]
  rfl

private theorem holdsMatrix_capped : (model.capped a).holdsMatrix = model.holdsMatrix := by
  unfold holdsMatrix
  rw [sheds_capped, isMatrix_capped]
  rfl

private theorem switchesOf_capped (s : Fin model.names.strains) :
    (model.capped a).switchesOf s = model.switchesOf s := by
  refine congrArg (fun f : Transition model.names → Option (Fin model.names.strains ×
    List (Claim model.names.Level)) => (model.strain s).transitions.filterMap f)
      (funext fun change => ?_)
  cases change.trigger <;> rfl

private theorem unwindsFrom_capped (home : Fin model.names.strains) (n : ℕ)
    (s : Fin model.names.strains) (met : List (Claim model.names.Level)) :
    (model.capped a).unwindsFrom home n s met = model.unwindsFrom home n s met := by
  induction n generalizing s met with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (fun list : List (Fin model.names.strains × List (Claim model.names.Level)) =>
      list.all fun change => Claim.areApart (met ++ change.2) || (change.1 ≠ home &&
        (model.capped a).unwindsFrom home n change.1 (met ++ change.2)))
          (switchesOf_capped a s)).trans
      (congrArg (model.switchesOf s).all (funext fun change =>
        congrArg (fun rest => Claim.areApart (met ++ change.2) || (change.1 ≠ home && rest))
          (ih change.1 (met ++ change.2))))

private theorem unwinds_capped : (model.capped a).unwinds = model.unwinds :=
  decide_eq_decide.mpr (forall_congr' fun s =>
    Bool.eq_iff_iff.mp (unwindsFrom_capped (model := model) a s _ s []))

private theorem answers_capped : (model.capped a).answers = model.answers := by
  unfold answers
  cases device : model.environment.device with
  | chamber walls lattice _ _ => cases lattice <;> simp only [capped, device]
  | _ => simp only [capped, device]

private theorem opensApart_capped : (model.capped a).opensApart = model.opensApart := by
  obtain ⟨_, _, ⟨device⟩⟩ := model
  cases device with
  | chamber _ lattice _ _ => cases lattice <;> rfl
  | _ => rfl

private theorem isSupplied_capped : (model.capped a).isSupplied = model.isSupplied := by
  obtain ⟨_, _, ⟨device⟩⟩ := model
  cases device with
  | chamber _ lattice _ _ => cases lattice <;> rfl
  | _ => rfl

private theorem hasRegion_capped : (model.capped a).hasRegion = model.hasRegion := by
  obtain ⟨_, _, ⟨device⟩⟩ := model
  cases device with
  | chamber _ lattice _ _ => cases lattice <;> rfl
  | _ => rfl

/-! ### What only asks whether there is a cap -/

private theorem growthRise_capped : (model.capped a).growthRise = (model.capped b).growthRise := by
  funext s
  unfold growthRise
  rw [rangeOf_capped, rangeOf_capped]
  rfl

private theorem rise_capped : (model.capped a).rise = (model.capped b).rise := by
  funext s rule
  unfold rise
  rw [rangeOf_capped, rangeOf_capped]
  rfl

private theorem fall_capped : (model.capped a).fall = (model.capped b).fall := by
  funext s rule
  unfold fall
  rw [rangeOf_capped, rangeOf_capped]
  rfl

private theorem raising_capped : (model.capped a).raising = (model.capped b).raising := by
  unfold raising
  rw [rise_capped a b]
  rfl

private theorem dividing_capped : (model.capped a).dividing = (model.capped b).dividing := by
  unfold dividing behind withMakers inOrder madeFrom
  rw [growthRise_capped a b, raising_capped a b]
  rfl

private theorem production_capped :
    (model.capped a).production = (model.capped b).production := by
  unfold production increase spread
  rw [rise_capped a b, fall_capped a b, growthRise_capped a b, raising_capped a b,
    dividing_capped a b, multiplies_capped, multiplies_capped, raises_capped, raises_capped]
  funext v
  cases v with
  | colony =>
    simp only [answers_capped]
    rfl
  | _ => rfl

private theorem isTame_capped : (model.capped a).isTame = (model.capped b).isTame := by
  unfold isTame loop sources feeders
  rw [production_capped a b]
  rfl

/-- **Whether a document with a cap is sound does not depend on the cap.** -/
theorem isSound_capped : (model.capped a).isSound = (model.capped b).isSound := by
  unfold isSound
  rw [isTame_capped a b, fits_capped, fits_capped, isPooled_capped, isPooled_capped,
    holdsMatrix_capped, holdsMatrix_capped, unwinds_capped, unwinds_capped, isLineal_capped,
    isLineal_capped, rangeOf_capped, rangeOf_capped, opensApart_capped, opensApart_capped,
    isSupplied_capped, isSupplied_capped, hasRegion_capped, hasRegion_capped]
  rfl

/-- Where all cells divide in time, the check looks at the document with the cap zero. -/
theorem bounded_eq_capped (divides : model.dividesInTime) : model.bounded = model.capped 0 := by
  unfold bounded
  rw [divides]
  rfl

/-- Elsewhere it looks at the document itself. -/
theorem bounded_eq_self (long : model.dividesInTime = false) : model.bounded = model := by
  unfold bounded
  rw [long]
  rfl

end MicroSimulator.Model
