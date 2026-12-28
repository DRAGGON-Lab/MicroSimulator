module

public import MicroSimulator.Convergence.Answers /- feltBy, rateBy -/
public import MicroSimulator.Mechanics.NearRate /- ColonyLaw.motion -/

/-!
# The substeps of a step

A step moves cells that push on each other in substeps, each of which solves the contact problem of
the colony. How crowded a cell is, how fast it swims, and how fast it would grow under no load are
taken once, where the step begins. The places of the cells, and with them the contacts, are taken
anew at each substep.

`Model.colonyLaw` gives the law of forces of a document whose cells push, and `Model.nowOf` what a
substep knows of its cells. `Model.IsSubstep` says when numbers of the cells follow from others by a
substep whose solve stops by a short test, and `Model.IsAdvanced` when they do by a whole step.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

/-- `D`, the most overlap that a substep closes. -/
noncomputable def recoveredOverlap : ℝ := 1 / 20

/-- **The law of forces** of a document whose cells push on each other. -/
noncomputable def colonyLaw (model : Model) (pushes : model.mechanics.enabled) :
    ColonyLaw (Fin model.names.strains) where
  contacts := model.contacts
  links := model.linkLaw
  response := model.loadResponse
  μ := (model.environment.viscosity : ℚ)
  friction := (model.environment.friction : ℚ)
  K := (model.mechanics.axialStiffness : ℚ)
  D := recoveredOverlap
  made thin_pos _ := isMadeOfTouches_contacts thin_pos
  pair_pos a b := by
    simp only [contacts, pushes, ite_true]
    exact Rat.cast_pos.mpr model.mechanics.contactStiffness.2
  joint_pos a b := by
    simp only [contacts, pushes, ite_true]
    exact div_pos (Rat.cast_pos.mpr model.mechanics.contactStiffness.2) (by norm_num)
  links_pos := Rat.cast_pos.mpr model.environment.adhesion.stiffness.2
  μ_pos := viscosity_pos model
  friction_nonneg := friction_nonneg model
  K_pos := Rat.cast_pos.mpr model.mechanics.axialStiffness.2
  D_pos := by norm_num [recoveredOverlap]

/-- How fast a cell would grow longer under no load. -/
noncomputable def unloadedOf (s : Sensed start) (i : start.alive) : ℝ :=
  max ((strainAt i).growthRate (readingOf s i) * (cellOf s.2 i).rest.L) 0

/-- **What a substep knows of its cells**, for the numbers `z` where it begins, what the cells
sense, `s`, where the step does, and what they read of the flow, `φ`. -/
noncomputable def nowOf (s : Sensed start) (φ : Spot start → ℝ³) (z : Number start → ℝ) :
    ColonyNow (Fin model.names.strains) start.alive where
  rod i := (cellOf z i).pressed
  who i := (start.cell i).mark.who
  bound i := (start.cell i).mark.links
  anchor i := (start.cell i).mark.linkedAt
  fixed i := model.holds (start.cell i).mark
  crowd i := crowdOf s.2 i
  w i := (feltBy φ i).1 + swimOf s i • heldInBall 1 (axisOf z i)
  G i := (feltBy φ i).2
  ρ i := unloadedOf s i
  C i := compressionOf z i
  crowd_nonneg i := model.crowding_nonneg _ i
  ρ_nonneg _ := le_max_right _ _

/-- **The numbers `z'` follow from `z` by a substep** of length `h`, up to an error `d` of the test
of its solve and of the move. The numbers that no contact changes go on at the rates that they have
where the step begins. -/
structure IsSubstep (pushes : model.mechanics.enabled) (s : Sensed start) (φ : Spot start → ℝ³)
    (d h : ℝ) (z z' : Number start → ℝ) : Prop where
  /-- the axes are unit vectors -/
  unit : ∀ i, ‖axisOf z i‖ = 1
  /-- a cell that is compressed has a length -/
  long : ∀ i, 0 < lengthOf z i ∨ compressionOf z i = 0
  /-- the solve finds multipliers that move the cells -/
  solves : ∃ h_pos : 0 < h, ∃ g, (model.colonyLaw pushes).Solves (nowOf s φ z) h_pos d g ∧ ∀ i,
    let ⟨drift, turn, growth, press⟩ := (model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i
    ‖centerOf z' i - centerOf z i - h • drift‖ ≤ h * d ∧
    ‖axisOf z' i - axisOf z i - h • turn‖ ≤ h * d ∧
    |z' (i, .length) - z (i, .length) - h * (growth - press)| ≤ h * d ∧
    |z' (i, .compression) - z (i, .compression) - h * press| ≤ h * d
  /-- the amounts of the species go on -/
  makes : ∀ i q, |z' (i, .species q) - z (i, .species q) - h * rateBy s φ (i, .species q)| ≤ h * d
  /-- so do the waits -/
  waits : ∀ i sort,
    |z' (i, .waited sort) - z (i, .waited sort) - h * rateBy s φ (i, .waited sort)| ≤ h * d

/-- **A step advances the cells** from what they sense, `s`, where they read `φ`, to the numbers
`z'`, up to an error `d`. Cells that push do so in substeps of the lengths `h`, each of which may
read the flow anew. No joint is past its strength where the step begins, but for the error, since a
joint that is lets go where a step ends. Other cells go on at the rates that they have. -/
def IsAdvanced (s : Sensed start) (φ : Spot start → ℝ³) (d Δt : ℝ) (z' : Number start → ℝ) : Prop :=
  if pushes : model.mechanics.enabled then
    (∀ i, model.contacts.past (fun j => (start.cell j).mark.who) (placeOf s.2) i ≤ d) ∧
    ∃ (K : ℕ) (h : ℕ → ℝ) (Z : ℕ → Number start → ℝ) (ψ : ℕ → Spot start → ℝ³),
      Z 0 = s.2 ∧ Z K = z' ∧ ∑ k ∈ Finset.range K, h k = Δt ∧
        ∀ k < K, ‖ψ k - φ‖ ≤ d ∧ IsSubstep pushes s (ψ k) d (h k) (Z k) (Z (k + 1))
  else ‖z' - s.2 - Δt • rateBy s φ‖ ≤ Δt * d

end MicroSimulator.Model
