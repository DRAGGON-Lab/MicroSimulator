module

public import MicroSimulator.Convergence.Substeps /- IsAdvanced -/
public import MicroSimulator.WellPosedness.Continuity.NearStart /- eventually_norm_sub_le -/

/-!
# A step of a colony advances it at nearly its rate

A step takes its cells through substeps, `Model.IsAdvanced`. This module proves that the numbers
that it ends with are nearly those that the cells would come to at the rates that they have where it
begins, `Model.exists_isAdvanced_near`. How short the step has to be and how exact its solves for a
given error is the same for all colonies near a given one whose numbers have a bound.

Two things separate a substep from the rate. Its solve gives nearly the motion of the springs, by
`ColonyLaw.exists_near_rate`, and the places at which these springs are taken are a little off from
those where the step began, by no more than the cells move in the step. `Model.slideOf` is the rate
at places of its own, with all else as it was, and it has no jump in either.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach : ℝ}

/-! ### The rates at places of their own -/

/-- **How fast the numbers of cells that push change** where the numbers are `z`, while all that a
step takes once is as it was where the cells sensed `s`. -/
noncomputable def slideOf (s : Sensed start) (φ : Spot start → ℝ³) (z : Number start → ℝ) :
    Number start → ℝ
  | (i, .place j) => (if model.holds (start.cell i).mark then 0 else
      drift (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (crowdOf s.2 i)
        (placeOf z i) ((feltBy φ i).1 + swimOf s i • heldInBall 1 (axisOf z i)) (pushOf z i)) j
  | (i, .axis j) => (if model.holds (start.cell i).mark then 0 else
      turn (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (crowdOf s.2 i)
        (placeOf z i) (feltBy φ i).2 (pushOf z i)) j
  | (i, .length) => unloadedOf s i * model.loadResponse (pushOf z i).load -
      press (model.environment.viscosity : ℚ) (model.mechanics.axialStiffness : ℚ) (crowdOf s.2 i)
        (placeOf z i) (compressionOf z i) (pushOf z i)
  | (i, .compression) => press (model.environment.viscosity : ℚ)
      (model.mechanics.axialStiffness : ℚ) (crowdOf s.2 i) (placeOf z i) (compressionOf z i)
        (pushOf z i)
  | n => rateBy s φ n

/-- **Where the step begins they are the rates of the document.** -/
theorem slideOf_self (sound : model.isSound) (pushes : model.mechanics.enabled)
    (inRange : InRange limits reach start) (s : Sensed start) (φ : Spot start → ℝ³) :
    slideOf s φ s.2 = rateBy s φ := by
  funext ⟨i, n⟩
  cases n with
  | place j => rfl
  | axis j => rfl
  | length =>
    have grows := mul_nonneg (growthRate_nonneg sound inRange s i) (cellOf s.2 i).rest.L_pos.le
    simp only [slideOf, rateBy, changeOf, growthOf, pressOf, pushes, ite_true, unloadedOf,
      max_eq_left grows]
    ring
  | compression => simp only [slideOf, rateBy, changeOf, pressOf, pushes, ite_true]
  | species q => rfl
  | waited sort => rfl

section Steady

variable {ι V : Type} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup V] {S : Type}
  {contacts : Contacts S} {thin thick μ κ K : ℝ} (μ_pos : 0 < μ) (thin_pos : 0 < thin)
  (regular : contacts.IsRegular thin thick)

omit [LinearOrder ι] in
/-- A crowding beside another quantity is steady. -/
private theorem isSteady_crowd {R : ℝ} :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ × V) × Pull | ‖v‖ ≤ R})
      fun s => max s.2.1.1 0 :=
  (IsSteady.of_coordinate
    (fun s within => (norm_fst_le s.2.1).trans ((norm_fst_le s.2).trans within.2)) fun _ _ =>
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).max (.const 0)

omit [LinearOrder ι] in
/-- So is that quantity. -/
private theorem isSteady_beside {R : ℝ} :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ × V) × Pull | ‖v‖ ≤ R})
      fun s => s.2.1.2 :=
  .of_coordinate (fun s within => (norm_snd_le s.2.1).trans ((norm_fst_le s.2).trans within.2))
    fun _ _ => (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

omit [LinearOrder ι] in
/-- What is steady for places is steady beside them. -/
private theorem IsSteady.at_place {R : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : (ι → RodPlace ℝ³) → F} (steady : IsSteady (coloniesWithin ι thin thick R) f) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ × V) × Pull | ‖v‖ ≤ R}) fun s => f s.1 :=
  steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _

include μ_pos thin_pos regular

/-- **The velocity of a cell has no jump in its crowding** either. -/
private theorem isSteady_drift_crowd (κ_nonneg : 0 ≤ κ) (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ × ℝ³) × Pull | ‖v‖ ≤ R}) fun s =>
      drift μ κ (max s.2.1.1 0) (s.1 i) s.2.1.2 (contacts.on who s.1 i s.2.2) :=
  MicroSimulator.isSteady_drift (x := fun s : (ι → RodPlace ℝ³) × (ℝ × ℝ³) × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2.2) μ_pos κ_nonneg thin_pos (fun _ within => within.1 i)
    (fun _ _ => le_max_right _ _) isSteady_crowd (IsSteady.at_place (isSteady_axis.ofCell i))
    (IsSteady.at_place (isSteady_length.ofCell i))
    (IsSteady.at_place ((isSteady_radius thin_pos).ofCell i)) isSteady_beside
    (contacts.isSteady_on thin_pos regular R who i).1.beside
    (contacts.isSteady_on thin_pos regular R who i).2.2.2.beside

/-- Nor has the turn of its axis. -/
private theorem isSteady_turn_crowd (κ_nonneg : 0 ≤ κ) (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ × (ℝ³ →L[ℝ] ℝ³)) × Pull | ‖v‖ ≤ R}) fun s =>
      turn μ κ (max s.2.1.1 0) (s.1 i) s.2.1.2 (contacts.on who s.1 i s.2.2) :=
  MicroSimulator.isSteady_turn
    (x := fun s : (ι → RodPlace ℝ³) × (ℝ × (ℝ³ →L[ℝ] ℝ³)) × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2.2) μ_pos κ_nonneg thin_pos (fun _ within => within.1 i)
    (fun _ _ => le_max_right _ _) isSteady_crowd (IsSteady.at_place (isSteady_axis.ofCell i))
    (IsSteady.at_place (isSteady_length.ofCell i))
    (IsSteady.at_place ((isSteady_radius thin_pos).ofCell i)) isSteady_beside
    (contacts.isSteady_on thin_pos regular R who i).2.1.beside
    (contacts.isSteady_on thin_pos regular R who i).2.2.2.beside

/-- Nor has the rate at which a load presses it shorter. -/
private theorem isSteady_press_crowd (K_pos : 0 < K) (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ × ℝ) × Pull | ‖v‖ ≤ R}) fun s =>
      press μ K (max s.2.1.1 0) (s.1 i) s.2.1.2 (contacts.on who s.1 i s.2.2) :=
  MicroSimulator.isSteady_press (x := fun s : (ι → RodPlace ℝ³) × (ℝ × ℝ) × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2.2) μ_pos thin_pos (fun _ within => within.1 i)
    (fun _ _ => le_max_right _ _) isSteady_crowd (IsSteady.at_place (isSteady_length.ofCell i))
    (IsSteady.at_place ((isSteady_radius thin_pos).ofCell i)) K_pos isSteady_beside
    (contacts.isSteady_on thin_pos regular R who i).2.2.1.beside

end Steady

section Follows

/-- What a step takes once, with the numbers of the cells in a substep of it. -/
private abbrev Taken (limits : model.Limits) (reach : ℝ) (start : model.State) : Type :=
  Alike limits reach start × Sensed start × (Spot start → ℝ³) × (Number start → ℝ)

variable {F : Type*} [PseudoEMetricSpace F]

/-- What follows the colony where the step begins follows what the step takes. -/
private theorem at_old {f : Alike limits reach start × Sensed start → F}
    (hf : LocallyLipschitz f) :
    LocallyLipschitz fun p : Taken limits reach start => f (p.1, p.2.1) :=
  hf.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz)

/-- The colony in the substep does. -/
private theorem here :
    LocallyLipschitz fun p : Taken limits reach start => (p.1, ((0, p.2.2.2) : Sensed start)) :=
  LipschitzWith.prod_fst.locallyLipschitz.prodMk ((LocallyLipschitz.const _).prodMk
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
      LipschitzWith.prod_snd)).locallyLipschitz)

/-- So does what follows that colony. -/
private theorem at_here {f : Alike limits reach start × Sensed start → F}
    (hf : LocallyLipschitz f) :
    LocallyLipschitz fun p : Taken limits reach start => f (p.1, (0, p.2.2.2)) :=
  hf.comp here

/-- So does what follows what is read. -/
private theorem at_read {f : Alike limits reach start × (Spot start → ℝ³) → F}
    (hf : LocallyLipschitz f) :
    LocallyLipschitz fun p : Taken limits reach start => f (p.1, p.2.2.1) :=
  hf.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
      LipschitzWith.prod_snd)).locallyLipschitz)

/-- So does what follows all that the step takes once. -/
private theorem at_begun {f : Alike limits reach start × Sensed start × (Spot start → ℝ³) → F}
    (hf : LocallyLipschitz f) :
    LocallyLipschitz fun p : Taken limits reach start => f (p.1, p.2.1, p.2.2.1) :=
  hf.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    ((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz.prodMk
      (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
        LipschitzWith.prod_snd)).locallyLipschitz))

/-- How crowded a cell is where the step begins. -/
private theorem crowds (i : start.alive) : LocallyLipschitz
    fun p : Taken limits reach start => crowdOf (start := p.1.state) p.2.1.2 i :=
  at_old (f := fun q => crowdOf (start := q.1.state) q.2.2 i) (locallyLipschitz_steady_place
    (f := fun x => model.crowding x i)
    (fun R => model.isSteady_crowding limits.thinnest_pos R i))

/-- What a cell feels. -/
private theorem feels (i : start.alive) : LocallyLipschitz
    fun p : Taken limits reach start => feltBy (start := p.1.state) p.2.2.1 i :=
  at_read (f := fun q => feltBy (start := q.1.state) q.2 i)
    ((LipschitzWith.eval i).locallyLipschitz.comp locallyLipschitz_feltBy)

/-- What its links do in the substep. -/
private theorem pulls (i : start.alive) : LocallyLipschitz (β := Pull)
    fun p : Taken limits reach start => pullOn (start := p.1.state) p.2.2.2 i :=
  at_here (F := Pull) (f := fun q => pullOn (start := q.1.state) q.2.2 i)
    (locallyLipschitz_pullOn i)

variable (sound : model.isSound)
include sound

/-- How fast a cell would grow longer under no load has no jump. -/
theorem locallyLipschitz_unloadedOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      unloadedOf (start := p.1.state) p.2 i :=
  (locallyLipschitz_mul (locallyLipschitz_growthRate sound i)
    (((locallyLipschitz_lengthOf i).add (locallyLipschitz_compressionOf i)).add
      (locallyLipschitz_mul (.const 2) (locallyLipschitz_r i)))).max (.const 0)

/-- **How fast a load presses a cell** in a substep has no jump. -/
private theorem locallyLipschitz_pressed (i : start.alive) :
    LocallyLipschitz fun p : Taken limits reach start => press (model.environment.viscosity : ℚ)
      (model.mechanics.axialStiffness : ℚ) (crowdOf (start := p.1.state) p.2.1.2 i)
        (placeOf (start := p.1.state) p.2.2.2 i) (compressionOf (start := p.1.state) p.2.2.2 i)
          (pushOf (start := p.1.state) p.2.2.2 i) := by
  have := locallyLipschitz_steady_pair (fun R => isSteady_press_crowd (viscosity_pos model)
    limits.thinnest_pos (isRegular_of_isSound sound limits)
      (Rat.cast_pos.mpr model.mechanics.axialStiffness.2) R (fun j => (start.cell j).mark.who) i)
        (here (limits := limits) (reach := reach))
          ((crowds i).prodMk (at_here (f := fun q => compressionOf (start := q.1.state) q.2.2 i)
            (locallyLipschitz_compressionOf i))) (pulls i)
  have crowded (p : Taken limits reach start) : max (crowdOf (start := p.1.state) p.2.1.2 i) 0 =
      crowdOf (start := p.1.state) p.2.1.2 i := max_eq_left (model.crowding_nonneg _ i)
  simp only [crowded] at this
  simpa only [Alike.pushOf_eq] using this

/-- Nor has its velocity. -/
private theorem locallyLipschitz_drifted (i : start.alive) :
    LocallyLipschitz fun p : Taken limits reach start => drift (model.environment.viscosity : ℚ)
      (model.environment.friction : ℚ) (crowdOf (start := p.1.state) p.2.1.2 i)
        (placeOf (start := p.1.state) p.2.2.2 i)
          ((feltBy (start := p.1.state) p.2.2.1 i).1 + swimOf (start := p.1.state) p.2.1 i •
            heldInBall 1 (axisOf (start := p.1.state) p.2.2.2 i))
              (pushOf (start := p.1.state) p.2.2.2 i) := by
  have carried : LocallyLipschitz fun p : Taken limits reach start =>
      (feltBy (start := p.1.state) p.2.2.1 i).1 + swimOf (start := p.1.state) p.2.1 i •
        heldInBall 1 (axisOf (start := p.1.state) p.2.2.2 i) :=
    (LipschitzWith.prod_fst.locallyLipschitz.comp (feels i)).add
      ((at_old (f := fun q => swimOf (start := q.1.state) q.2 i)
        (locallyLipschitz_swimOf sound i)).smul_vector
          (at_here (f := fun q => heldInBall 1 (axisOf (start := q.1.state) q.2.2 i))
            (locallyLipschitz_axis i)))
  have := locallyLipschitz_steady_pair (fun R => isSteady_drift_crowd (viscosity_pos model)
    limits.thinnest_pos (isRegular_of_isSound sound limits) (friction_nonneg model) R
      (fun j => (start.cell j).mark.who) i) (here (limits := limits) (reach := reach))
        ((crowds i).prodMk carried) (pulls i)
  have crowded (p : Taken limits reach start) : max (crowdOf (start := p.1.state) p.2.1.2 i) 0 =
      crowdOf (start := p.1.state) p.2.1.2 i := max_eq_left (model.crowding_nonneg _ i)
  simp only [crowded] at this
  simpa only [Alike.pushOf_eq] using this

/-- Nor has the turn of its axis. -/
private theorem locallyLipschitz_turned (i : start.alive) :
    LocallyLipschitz fun p : Taken limits reach start => turn (model.environment.viscosity : ℚ)
      (model.environment.friction : ℚ) (crowdOf (start := p.1.state) p.2.1.2 i)
        (placeOf (start := p.1.state) p.2.2.2 i) (feltBy (start := p.1.state) p.2.2.1 i).2
          (pushOf (start := p.1.state) p.2.2.2 i) := by
  have := locallyLipschitz_steady_pair (fun R => isSteady_turn_crowd (viscosity_pos model)
    limits.thinnest_pos (isRegular_of_isSound sound limits) (friction_nonneg model) R
      (fun j => (start.cell j).mark.who) i) (here (limits := limits) (reach := reach))
        ((crowds i).prodMk (LipschitzWith.prod_snd.locallyLipschitz.comp (feels i))) (pulls i)
  have crowded (p : Taken limits reach start) : max (crowdOf (start := p.1.state) p.2.1.2 i) 0 =
      crowdOf (start := p.1.state) p.2.1.2 i := max_eq_left (model.crowding_nonneg _ i)
  simp only [Function.comp_apply, crowded] at this
  simpa only [Alike.pushOf_eq] using this

/-- The rates of the document follow what the step takes. -/
private theorem locallyLipschitz_begun (n : Number start) : LocallyLipschitz
    fun p : Taken limits reach start =>
      (rateBy (start := p.1.state) p.2.1 p.2.2.1 : Number start → ℝ) n :=
  at_begun (f := fun q => (rateBy (start := q.1.state) q.2.1 q.2.2 : Number start → ℝ) n)
    ((LipschitzWith.eval n).locallyLipschitz.comp (locallyLipschitz_rateBy_alike sound))

/-- **These rates have no jump**, in what a step takes once, in what is read, and in the numbers. -/
theorem locallyLipschitz_slideOf : LocallyLipschitz (β := Number start → ℝ)
    fun p : Alike limits reach start × Sensed start × (Spot start → ℝ³) × (Number start → ℝ) =>
      slideOf (start := p.1.state) p.2.1 p.2.2.1 p.2.2.2 := by
  refine locallyLipschitz_pi fun ⟨i, n⟩ => ?_
  cases n with
  | place j =>
    simp only [slideOf, Alike.holds_eq]
    split_ifs
    · exact .const _
    · exact locallyLipschitz_coordinate (locallyLipschitz_drifted sound i) j
  | axis j =>
    simp only [slideOf, Alike.holds_eq]
    split_ifs
    · exact .const _
    · exact locallyLipschitz_coordinate (locallyLipschitz_turned sound i) j
  | length =>
    simp only [slideOf]
    exact (locallyLipschitz_mul
      (at_old (f := fun q => unloadedOf (start := q.1.state) q.2 i)
        (locallyLipschitz_unloadedOf sound i))
      (at_here (f := fun q => model.loadResponse (pushOf (start := q.1.state) q.2.2 i).load)
        (locallyLipschitz_shareOf sound i))).sub (locallyLipschitz_pressed sound i)
  | compression => exact locallyLipschitz_pressed sound i
  | species q => exact locallyLipschitz_begun sound (i, .species q)
  | waited sort => exact locallyLipschitz_begun sound (i, .waited sort)

end Follows

/-! ### One substep -/

/-- What pushes on a cell of a substep is what pushes on it at its numbers. -/
private theorem push_nowOf (pushes : model.mechanics.enabled) {s : Sensed start}
    {φ : Spot start → ℝ³} {z : Number start → ℝ} (unit : ∀ i, ‖axisOf z i‖ = 1)
    (i : start.alive) : (model.colonyLaw pushes).push (nowOf s φ z) i = pushOf z i := by
  have places : (nowOf s φ z).place = placeOf z := funext fun j => place_cellOf z j (unit j)
  unfold ColonyLaw.push
  rw [places]
  rfl

/-- **A substep moves the numbers at nearly these rates**, if its solve gives nearly the motion of
the springs. -/
private theorem IsSubstep.near {pushes : model.mechanics.enabled} {s : Sensed start}
    {φ : Spot start → ℝ³} {d h : ℝ} {z z' : Number start → ℝ}
    (step : IsSubstep pushes s φ d h z z') (d_nonneg : 0 ≤ d) {e : ℝ} (e_nonneg : 0 ≤ e)
    (solved : ∀ h_pos : 0 < h, ∀ g, (model.colonyLaw pushes).Solves (nowOf s φ z) h_pos d g → ∀ i,
      ‖(model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i -
        (model.colonyLaw pushes).rate (nowOf s φ z) i‖ ≤ e) :
    ‖z' - z - h • slideOf s φ z‖ ≤ h * (2 * e + d) := by
  obtain ⟨h_pos, g, solution, moved⟩ := step.solves
  have near := solved h_pos g solution
  have place (i : start.alive) : (nowOf s φ z).place i = placeOf z i :=
    place_cellOf z i (step.unit i)
  have push := push_nowOf (s := s) (φ := φ) pushes step.unit
  have one : h * (d + e) ≤ h * (2 * e + d) := mul_le_mul_of_nonneg_left (by linarith) h_pos.le
  have none : h * d ≤ h * (2 * e + d) := mul_le_mul_of_nonneg_left (by linarith) h_pos.le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨i, n⟩ => ?_
  obtain ⟨center, axis, length, compression⟩ := moved i
  have drifts := (norm_fst_le _).trans (near i)
  have rest := (norm_snd_le _).trans (near i)
  have turns := (norm_fst_le _).trans rest
  have rest := (norm_snd_le _).trans rest
  have grows := (norm_fst_le _).trans rest
  have presses := (norm_snd_le _).trans rest
  -- a vector that moves at nearly a rate
  have along {a a' v v' : ℝ³} (step : ‖a' - a - h • v‖ ≤ h * d) (rate : ‖v - v'‖ ≤ e) (j : Fin 3) :
      ‖a' j - a j - h * v' j‖ ≤ h * (2 * e + d) := by
    have split : a' - a - h • v' = (a' - a - h • v) + h • (v - v') := by
      rw [smul_sub]
      abel
    have whole : ‖a' - a - h • v'‖ ≤ h * (d + e) := by
      rw [split, mul_add]
      refine norm_add_le_of_le step ?_
      rw [norm_smul, Real.norm_of_nonneg h_pos.le]
      exact mul_le_mul_of_nonneg_left rate h_pos.le
    exact (PiLp.norm_apply_le (a' - a - h • v') j).trans (whole.trans one)
  -- a number that does
  have alone {a a' v v' c : ℝ} (step : |a' - a - h * v| ≤ h * d) (rate : |v - v'| ≤ c)
      (c_le : c ≤ 2 * e) : ‖a' - a - h * v'‖ ≤ h * (2 * e + d) := by
    have split : a' - a - h * v' = (a' - a - h * v) + h * (v - v') := by ring
    rw [split, mul_add, add_comm (h * (2 * e))]
    refine norm_add_le_of_le step ?_
    rw [norm_mul, Real.norm_of_nonneg h_pos.le]
    exact mul_le_mul_of_nonneg_left (rate.trans c_le) h_pos.le
  have pressed : (model.colonyLaw pushes).presses (nowOf s φ z) i =
      slideOf s φ z (i, .compression) := by
    simp only [ColonyLaw.presses, place, push]
    rfl
  cases n with
  | place j =>
    have same : slideOf s φ z (i, .place j) =
        ((model.colonyLaw pushes).drifts (nowOf s φ z) i) j := by
      simp only [ColonyLaw.drifts, place, push]
      rfl
    exact (congrArg (fun v => ‖z' (i, .place j) - z (i, .place j) - h * v‖) same).trans_le
      (along center drifts j)
  | axis j =>
    have same : slideOf s φ z (i, .axis j) =
        ((model.colonyLaw pushes).turns (nowOf s φ z) i) j := by
      simp only [ColonyLaw.turns, place, push]
      rfl
    exact (congrArg (fun v => ‖z' (i, .axis j) - z (i, .axis j) - h * v‖) same).trans_le
      (along axis turns j)
  | length =>
    have same : slideOf s φ z (i, .length) = (model.colonyLaw pushes).grows (nowOf s φ z) i -
        (model.colonyLaw pushes).presses (nowOf s φ z) i := by
      simp only [ColonyLaw.grows, pressed, push]
      rfl
    refine (congrArg (fun v => ‖z' (i, .length) - z (i, .length) - h * v‖) same).trans_le
      (alone length ?_ le_rfl)
    rw [sub_sub_sub_comm, two_mul]
    exact (abs_sub _ _).trans (add_le_add grows presses)
  | compression =>
    exact (congrArg (fun v => ‖z' (i, .compression) - z (i, .compression) - h * v‖)
      pressed.symm).trans_le (alone compression presses (by linarith))
  | species q => exact (step.makes i q).trans none
  | waited sort => exact (step.waits i sort).trans none

/-! ### All substeps of a step -/

/-- **Steps that each go nearly at one rate go nearly at it together**, if they do so within `ρ` of
where the first begins and are too short to leave this. -/
private theorem norm_sub_le_of_steps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    {h : ℕ → ℝ} {Z : ℕ → E} {v : E} {V δ ρ : ℝ} (h_nonneg : ∀ k < K, 0 ≤ h k) (v_le : ‖v‖ ≤ V)
    (δ_nonneg : 0 ≤ δ) (short : (∑ k ∈ Finset.range K, h k) * (V + δ) ≤ ρ)
    (steps : ∀ k < K, ‖Z k - Z 0‖ ≤ ρ → ‖Z (k + 1) - Z k - h k • v‖ ≤ h k * δ) :
    ‖Z K - Z 0 - (∑ k ∈ Finset.range K, h k) • v‖ ≤ (∑ k ∈ Finset.range K, h k) * δ := by
  have upTo (k : ℕ) (k_le : k ≤ K) :
      ‖Z k - Z 0 - (∑ j ∈ Finset.range k, h j) • v‖ ≤ (∑ j ∈ Finset.range k, h j) * δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ih := ih (by omega)
      let t := ∑ j ∈ Finset.range k, h j
      have t_nonneg : 0 ≤ t := Finset.sum_nonneg fun j mem =>
        h_nonneg j ((Finset.mem_range.mp mem).trans_le (by omega))
      have t_le : t ≤ ∑ j ∈ Finset.range K, h j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) fun j mem _ => h_nonneg j (Finset.mem_range.mp mem)
      have V_nonneg := (norm_nonneg v).trans v_le
      have close : ‖Z k - Z 0‖ ≤ ρ := by
        have split : Z k - Z 0 = (Z k - Z 0 - t • v) + t • v := by abel
        rw [split]
        refine (norm_add_le_of_le ih ((norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left v_le (norm_nonneg t)))).trans ?_
        rw [Real.norm_of_nonneg t_nonneg]
        exact (by linarith : t * δ + t * V = t * (V + δ)).trans_le
          ((mul_le_mul_of_nonneg_right t_le (add_nonneg V_nonneg δ_nonneg)).trans short)
      rw [Finset.sum_range_succ, add_smul, add_mul]
      have split : Z (k + 1) - Z 0 - (t • v + h k • v) =
          (Z k - Z 0 - t • v) + (Z (k + 1) - Z k - h k • v) := by abel
      rw [split]
      exact norm_add_le_of_le ih (steps k (by omega) close)
  exact upTo K le_rfl

/-! ### Bounds for colonies nearby -/

/-- **What varies continuously has one bound on a ball for all colonies nearby.** -/
private theorem exists_eventually_norm_le {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : Alike limits reach start × E → F} (continuous : Continuous f)
    (x₀ : Alike limits reach start) (M : ℝ) :
    ∃ B, ∀ᶠ alike in 𝓝 x₀, ∀ s, ‖s‖ ≤ M → ‖f (alike, s)‖ ≤ B := by
  obtain ⟨B, bounds⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn
    (f := fun s => f (x₀, s)) (by fun_prop)
  refine ⟨B + 1, ?_⟩
  filter_upwards [eventually_norm_sub_le continuous x₀ M one_pos] with alike near s s_le
  have own := bounds s (mem_closedBall_zero_iff.mpr s_le)
  linarith [norm_le_norm_add_norm_sub' (f (alike, s)) (f (x₀, s)), near s s_le]

/-- **The colonies of substeps are within a region**, for numbers and readings that have a bound. -/
private theorem exists_nowOf_isWithin (sound : model.isSound) (inRange : InRange limits reach start)
    (M : ℝ) : ∃ (R : ℝ) (N : ℕ), ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ (s : Sensed start)
      (φ : Spot start → ℝ³) (z : Number start → ℝ), ‖s‖ ≤ M → ‖φ‖ ≤ M → ‖z‖ ≤ M →
        (∀ i, ‖axisOf z i‖ = 1) → (∀ i, 0 < lengthOf z i ∨ compressionOf z i = 0) →
          (nowOf (start := alike.state) s φ z).IsWithin limits.thinnest limits.thickest R N := by
  obtain ⟨B₁, places⟩ := exists_eventually_norm_le
    (locallyLipschitz_placeOf (limits := limits) (reach := reach) (start := start)).continuous
      (Alike.self inRange) (max M 0)
  obtain ⟨B₂, feels⟩ := exists_eventually_norm_le
    (locallyLipschitz_feltBy (limits := limits) (reach := reach) (start := start)).continuous
      (Alike.self inRange) (max M 0)
  choose B₃ swims using fun i : start.alive => exists_eventually_norm_le
    (locallyLipschitz_swimOf (limits := limits) (reach := reach) sound i).continuous
      (Alike.self inRange) (max M 0)
  choose B₄ grows using fun i : start.alive => exists_eventually_norm_le
    (locallyLipschitz_unloadedOf (limits := limits) (reach := reach) sound i).continuous
      (Alike.self inRange) (max M 0)
  let R : ℝ := max B₁ (max (B₂ + ∑ i, |B₃ i|) (max (∑ i, |B₄ i|) (max M 0)))
  let N : ℕ := ∑ i : start.alive, ∑ up, (start.cell i).mark.links up
  refine ⟨R, N, ?_⟩
  filter_upwards [places, feels, eventually_all.mpr swims, eventually_all.mpr grows]
    with alike places feels swims grows s φ z s_le φ_le z_le unit long
  have s_le := s_le.trans (le_max_left M 0)
  have φ_le := φ_le.trans (le_max_left M 0)
  have here : ‖((0, z) : Sensed start)‖ ≤ max M 0 :=
    max_le (by simp) (z_le.trans (le_max_left _ _))
  have place_le : B₁ ≤ R := le_max_left _ _
  have w_le : B₂ + ∑ i, |B₃ i| ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have ρ_le : ∑ i, |B₄ i| ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have z_le' : max M 0 ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have felt (i : start.alive) := (norm_le_pi_norm (feltBy (start := alike.state) φ) i).trans
    (feels φ φ_le)
  have B₃_nonneg : 0 ≤ ∑ i, |B₃ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  exact {
    place_mem := fun i => by
      have same : (nowOf (start := alike.state) s φ z).place i =
          placeOf (start := alike.state) z i :=
        place_cellOf (start := alike.state) z i (unit i)
      rw [same]
      exact placeOf_mem (alike, (0, z)) ((places _ here).trans place_le) i
    w_le := fun i => by
      refine (norm_add_le _ _).trans (le_trans ?_ w_le)
      refine add_le_add ((norm_fst_le _).trans (felt i)) ?_
      rw [norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (norm_heldInBall_le zero_le_one _)).trans ?_
      exact (swims i s s_le).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |B₃ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
    G_le := fun i => ((norm_snd_le _).trans (felt i)).trans (by linarith)
    ρ_le := fun i => (le_abs_self _).trans ((grows i s s_le).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun i => |B₄ i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)).trans ρ_le)))
    C_le := fun i => by
      change |compressionOf z i| ≤ R
      unfold compressionOf
      split_ifs
      · rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans ((norm_le_pi_norm z (i, .compression)).trans
          (z_le.trans ((le_max_left _ _).trans z_le')))) ((le_max_right _ _).trans z_le')
      · simpa using (le_max_right M 0).trans z_le'
    bound_le := fun i up => by
      have same : (nowOf (start := alike.state) s φ z).bound i up =
          (start.cell i).mark.links up := congrFun (alike.links_eq i) up
      rw [same]
      exact (Finset.single_le_sum (f := (start.cell i).mark.links) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ up)).trans (Finset.single_le_sum
          (f := fun i : start.alive => ∑ up, (start.cell i).mark.links up)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    long := fun i => (long i).imp_left fun pos =>
      pos.trans_eq (pressed_cellOf_l (start := alike.state) z i).symm }

/-- **What varies continuously changes little over a short way in a ball**, in all colonies
nearby. -/
private theorem exists_eventually_steady {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : Alike limits reach start × E → F} (continuous : Continuous f)
    (x₀ : Alike limits reach start) (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ ρ > 0, ∀ᶠ alike in 𝓝 x₀, ∀ p q, ‖p‖ ≤ M → ‖q‖ ≤ M → ‖p - q‖ ≤ ρ →
      ‖f (alike, p) - f (alike, q)‖ ≤ δ := by
  obtain ⟨ρ, ρ_pos, steady⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) M).uniformContinuousOn_of_continuous
      (f := fun p => f (x₀, p)) (by fun_prop)) (δ / 3) (by positivity)
  refine ⟨ρ / 2, by positivity, ?_⟩
  filter_upwards [eventually_norm_sub_le continuous x₀ M (by positivity : 0 < δ / 3)]
    with alike near p q p_le q_le close
  have apart := steady p (mem_closedBall_zero_iff.mpr p_le) q (mem_closedBall_zero_iff.mpr q_le)
    (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm] at apart
  have split : f (alike, p) - f (alike, q) = (f (alike, p) - f (x₀, p)) + (f (x₀, p) - f (x₀, q)) -
      (f (alike, q) - f (x₀, q)) := by abel
  rw [split]
  exact (norm_sub_le_of_le (norm_add_le_of_le (near p p_le) apart.le) (near q q_le)).trans
    (by linarith)

/-- **The rates of a substep are nearly those where its step begins**, if little has changed. -/
private theorem eventually_slideOf_near (sound : model.isSound)
    (pushes : model.mechanics.enabled) (inRange : InRange limits reach start) (M : ℝ) {δ : ℝ}
    (δ_pos : 0 < δ) :
    ∃ ρ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ (s : Sensed start) (φ ψ : Spot start → ℝ³)
      (z : Number start → ℝ), ‖s‖ ≤ M → ‖φ‖ ≤ M → ‖ψ‖ ≤ M → ‖z‖ ≤ M → ‖ψ - φ‖ ≤ ρ →
        ‖z - s.2‖ ≤ ρ → ‖(slideOf (start := alike.state) s ψ z : Number start → ℝ) -
          rateBy (start := alike.state) s φ‖ ≤ δ := by
  obtain ⟨ρ, ρ_pos, steady⟩ := exists_eventually_steady (locallyLipschitz_slideOf
    (limits := limits) (reach := reach) (start := start) sound).continuous (Alike.self inRange) M
      δ_pos
  refine ⟨ρ, ρ_pos, steady.mono fun alike steady s φ ψ z s_le φ_le ψ_le z_le reads close => ?_⟩
  have far : ‖((s, ψ, z) : Sensed start × (Spot start → ℝ³) × (Number start → ℝ)) -
      (s, φ, s.2)‖ ≤ ρ :=
    max_le (by simpa using ρ_pos.le) (max_le reads close)
  have near := steady (s, ψ, z) (s, φ, s.2) (max_le s_le (max_le ψ_le z_le))
    (max_le s_le (max_le φ_le ((norm_snd_le s).trans s_le))) far
  exact slideOf_self (start := alike.state) sound pushes alike.inRange s φ ▸ near

/-- **The substeps of a colony move its cells at nearly their rate** if they are within a region
where the solves do. -/
private theorem IsSubstep.near_within {pushes : model.mechanics.enabled} {s : Sensed start}
    {φ : Spot start → ℝ³} {d h thin thick R A : ℝ} {N : ℕ} {z z' : Number start → ℝ}
    (step : IsSubstep pushes s φ d h z z') (d_nonneg : 0 ≤ d) (A_nonneg : 0 ≤ A) (h_le : h ≤ 1)
    {ε : ℝ} (ε_nonneg : 0 ≤ ε) (holds : ∀ i, model.contacts.past
      (fun j => (start.cell j).mark.who) (placeOf z) i ≤ ε)
    (near : (model.colonyLaw pushes).IsNearRate (fun i : start.alive => (start.cell i).mark.who)
      thin thick R N A)
    (within : (nowOf s φ z).IsWithin thin thick R N) :
    ‖z' - z - h • slideOf s φ z‖ ≤ h * (2 * (A * (h + d + ε)) + d) := by
  have h_nonneg := step.solves.1.le
  have places : placeOf z = (nowOf s φ z).place :=
    funext fun j => (place_cellOf z j (step.unit j)).symm
  rw [places] at holds
  exact step.near d_nonneg (by positivity) fun h_pos _ solution i =>
    near (nowOf s φ z) rfl within h_pos h_le d_nonneg ε_nonneg holds solution i

/-- **A joint is hardly further past its strength** where the cells have hardly moved. -/
private theorem eventually_past_near (inRange : InRange limits reach start) (M : ℝ) {δ : ℝ}
    (δ_pos : 0 < δ) :
    ∃ ρ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ z z' : Number start → ℝ, ‖z‖ ≤ M → ‖z'‖ ≤ M →
      ‖z - z'‖ ≤ ρ → ∀ i,
        model.contacts.past (fun j => (alike.state.cell j).mark.who)
            (placeOf (start := alike.state) z) i ≤
          model.contacts.past (fun j => (alike.state.cell j).mark.who)
            (placeOf (start := alike.state) z') i + δ := by
  have each (i : start.alive) := exists_eventually_steady
    ((model.contacts.continuous_past (fun j => (start.cell j).mark.who) i).comp
      (locallyLipschitz_placeOf (limits := limits) (reach := reach) (start := start)).continuous)
        (Alike.self inRange) M δ_pos
  choose ρ ρ_pos steady using each
  obtain ⟨least, least_pos, least_le⟩ : ∃ least > 0, ∀ i, least ≤ ρ i := by
    rcases isEmpty_or_nonempty start.alive with none | some
    · exact ⟨1, one_pos, fun i => none.elim i⟩
    · obtain ⟨i, least⟩ := Finite.exists_min ρ
      exact ⟨ρ i, ρ_pos i, least⟩
  refine ⟨least, least_pos, (eventually_all.mpr steady).mono fun alike steady z z' z_le z'_le close
    i => ?_⟩
  have M_nonneg := (norm_nonneg z).trans z_le
  have near := steady i ((0, z) : Sensed start) (0, z') (max_le (by simpa) z_le)
    (max_le (by simpa) z'_le) (max_le (by simpa using least_pos.le.trans (least_le i))
      (close.trans (least_le i)))
  have who_eq : (fun j => (alike.state.cell j).mark.who) =
      fun j : start.alive => (start.cell j).mark.who := funext alike.who_eq
  rw [who_eq]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans near)

/-- **A substep moves the cells at nearly their rate**, for all colonies nearby. -/
private theorem eventually_isSubstep_near (sound : model.isSound)
    (pushes : model.mechanics.enabled) (inRange : InRange limits reach start) (M : ℝ) {δ : ℝ}
    (δ_pos : 0 < δ) :
    ∃ e > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ (s : Sensed start) (φ : Spot start → ℝ³)
      (z z' : Number start → ℝ) (d h : ℝ), ‖s‖ ≤ M → ‖φ‖ ≤ M → ‖z‖ ≤ M → 0 ≤ d → d ≤ e → h ≤ e →
        (∀ i, model.contacts.past (fun j => (alike.state.cell j).mark.who)
          (placeOf (start := alike.state) z) i ≤ e) →
        IsSubstep (start := alike.state) pushes s φ d h z z' →
          ‖z' - z - h • (slideOf (start := alike.state) s φ z : Number start → ℝ)‖ ≤ h * δ := by
  obtain ⟨R, N, within⟩ := exists_nowOf_isWithin sound inRange M
  obtain ⟨A, A_nonneg, near⟩ := ColonyLaw.exists_near_rate (model.colonyLaw pushes)
    limits.thinnest_pos (isRegular_of_isSound sound limits) model.exists_loadResponse_sub_le
      (fun i : start.alive => (start.cell i).mark.who) R N
  refine ⟨min 1 (δ / (6 * A + 1)), by positivity, within.mono fun alike within => ?_⟩
  have who_eq : (fun i : start.alive => (start.cell i).mark.who) =
      fun i => (alike.state.cell i).mark.who := (funext alike.who_eq).symm
  rw [who_eq] at near
  intro s φ z z' d h s_le φ_le z_le d_nonneg d_le h_le holds step
  have h_pos := step.solves.1
  have moved := step.near_within d_nonneg A_nonneg (h_le.trans (min_le_left _ _))
    (by positivity) holds near
      (within s φ z s_le φ_le z_le step.unit step.long)
  refine moved.trans (mul_le_mul_of_nonneg_left ?_ h_pos.le)
  have small : min 1 (δ / (6 * A + 1)) * (6 * A + 1) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add h_le d_le)
    (min 1 (δ / (6 * A + 1)))) A_nonneg
  linarith

/-- A step of a colony nearby advances it at nearly its own rate. -/
private theorem eventually_isAdvanced_near_own (sound : model.isSound)
    (inRange : InRange limits reach start) (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ e > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ (s : Sensed start) (φ : Spot start → ℝ³)
      (z' : Number start → ℝ) (d Δt : ℝ), ‖s‖ ≤ M → ‖φ‖ ≤ M → 0 < Δt → Δt ≤ e → d ≤ e →
        IsAdvanced (start := alike.state) s φ d Δt z' →
          ‖z' - s.2 - Δt • (rateBy (start := alike.state) s φ : Number start → ℝ)‖ ≤ Δt * δ := by
  by_cases pushes : model.mechanics.enabled
  swap
  · refine ⟨δ, δ_pos, .of_forall fun alike s φ z' d Δt _ _ Δt_pos _ d_le step => ?_⟩
    rw [IsAdvanced, dite_eq_right pushes] at step
    exact step.trans (mul_le_mul_of_nonneg_left d_le Δt_pos.le)
  obtain ⟨ρ, ρ_pos, slides⟩ := eventually_slideOf_near sound pushes inRange (M + 1) (half_pos δ_pos)
  obtain ⟨e, e_pos, substeps⟩ :=
    eventually_isSubstep_near sound pushes inRange (M + 1) (half_pos δ_pos)
  obtain ⟨V, speeds⟩ := exists_eventually_norm_le (locallyLipschitz_rateBy_alike (limits := limits)
    (reach := reach) (start := start) sound).continuous (Alike.self inRange) M
  obtain ⟨ρ₀, ρ₀_pos, pasts⟩ := eventually_past_near inRange (M + 1) (half_pos e_pos)
  let ρ' := min (min ρ ρ₀) 1
  let e' := min (e / 2) ρ'
  refine ⟨min e' (ρ' / (|V| + δ)), by positivity, ?_⟩
  filter_upwards [slides, substeps, speeds, pasts] with alike slides substeps speeds pasts
  intro s φ z' d Δt s_le φ_le Δt_pos Δt_le d_le step
  rw [IsAdvanced, dite_eq_left pushes] at step
  obtain ⟨holds, K, h, Z, ψ, begins, ends, total, steps⟩ := step
  have to_half := (min_le_left e' (ρ' / (|V| + δ))).trans (min_le_left _ _)
  have to_e : min e' (ρ' / (|V| + δ)) ≤ e := to_half.trans (by linarith)
  have to_ρ := (min_le_left e' (ρ' / (|V| + δ))).trans (min_le_right _ _)
  have ρ'_le : ρ' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have ρ'_le₀ : ρ' ≤ ρ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have short : Δt * (|V| + δ) ≤ ρ' :=
    (le_div_iff₀ (by positivity)).mp (Δt_le.trans (min_le_right _ _))
  have speed : ‖(rateBy (start := alike.state) s φ : Number start → ℝ)‖ ≤ V :=
    speeds (s, φ) (max_le s_le φ_le)
  have h_pos (k : ℕ) (k_lt : k < K) : 0 < h k := (steps k k_lt).2.solves.1
  generalize rate_eq : (rateBy (start := alike.state) s φ : Number start → ℝ) = v at speed ⊢
  have whole := norm_sub_le_of_steps (h := h) (Z := Z) (V := |V|) (ρ := ρ') (δ := δ) (v := v)
    (fun k k_lt => (h_pos k k_lt).le) (speed.trans (le_abs_self V)) δ_pos.le (total ▸ short)
    fun k k_lt close => ?_
  · rwa [begins, ends, total] at whole
  obtain ⟨reads, substep⟩ := steps k k_lt
  have d_nonneg : 0 ≤ d := (norm_nonneg _).trans reads
  rw [begins] at close
  have h_le : h k ≤ Δt := (Finset.single_le_sum (fun j mem => (h_pos j
    (Finset.mem_range.mp mem)).le) (Finset.mem_range.mpr k_lt)).trans_eq total
  have to_one : ρ' ≤ 1 := min_le_right _ _
  have z_le : ‖Z k‖ ≤ M + 1 := by
    have := norm_le_norm_add_norm_sub' (Z k) s.2
    linarith [(norm_snd_le s).trans s_le]
  have ψ_le : ‖ψ k‖ ≤ M + 1 := by
    have := norm_le_norm_add_norm_sub' (ψ k) φ
    linarith
  have solved := substeps s (ψ k) (Z k) (Z (k + 1)) d (h k) (by linarith) ψ_le z_le d_nonneg
    (d_le.trans to_e) (h_le.trans (Δt_le.trans to_e)) (fun i => by
      have more := pasts (Z k) s.2 z_le ((norm_snd_le s).trans (by linarith))
        (close.trans ρ'_le₀) i
      linarith [holds i, d_le.trans to_half]) substep
  have apart := slides s φ (ψ k) (Z k) (by linarith) (by linarith) ψ_le z_le
    (reads.trans (d_le.trans (to_ρ.trans ρ'_le))) (close.trans ρ'_le)
  rw [rate_eq] at apart
  generalize (slideOf (start := alike.state) s (ψ k) (Z k) : Number start → ℝ) = v₁ at solved apart
  have split : Z (k + 1) - Z k - h k • v = (Z (k + 1) - Z k - h k • v₁) + h k • (v₁ - v) := by
    rw [smul_sub]
    abel
  rw [split]
  refine (norm_add_le_of_le solved ((norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left apart (norm_nonneg _)))).trans_eq ?_
  rw [Real.norm_of_nonneg (h_pos k k_lt).le]
  ring

/-- **A step advances the cells at nearly the rate of the document**, in all colonies nearby and
for all numbers and readings that have a bound, if it is short and its solves err by little. -/
theorem exists_isAdvanced_near (sound : model.isSound) (inRange : InRange limits reach start)
    (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ e > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ (s : Sensed start) (φ : Spot start → ℝ³)
      (z' : Number start → ℝ) (d Δt : ℝ), ‖s‖ ≤ M → ‖φ‖ ≤ M → 0 < Δt → Δt ≤ e → d ≤ e →
        IsAdvanced (start := alike.state) s φ d Δt z' →
          ‖z' - s.2 - Δt • rateBy s φ‖ ≤ Δt * δ := by
  obtain ⟨e, e_pos, near⟩ := eventually_isAdvanced_near_own sound inRange M (half_pos δ_pos)
  refine ⟨e, e_pos, ?_⟩
  filter_upwards [near, eventually_norm_sub_le (locallyLipschitz_rateBy_alike sound).continuous
    (Alike.self inRange) M (half_pos δ_pos)] with alike near rates
  intro s φ z' d Δt s_le φ_le Δt_pos Δt_le d_le step
  have own := near s φ z' d Δt s_le φ_le Δt_pos Δt_le d_le step
  have rate := rates (s, φ) (max_le s_le φ_le)
  generalize (rateBy (start := alike.state) s φ : Number start → ℝ) = v at own rate
  change ‖v - rateBy s φ‖ ≤ δ / 2 at rate
  generalize rateBy s φ = v' at rate ⊢
  have split : z' - s.2 - Δt • v' = (z' - s.2 - Δt • v) + Δt • (v - v') := by
    rw [smul_sub]
    abel
  rw [split]
  refine (norm_add_le_of_le own ((norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left rate (norm_nonneg _)))).trans_eq ?_
  rw [Real.norm_of_nonneg Δt_pos.le]
  ring

end MicroSimulator.Model
