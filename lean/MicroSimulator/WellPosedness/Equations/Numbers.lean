module

public import MicroSimulator.Coupling.Colony.MovingColony /- MovingColony, Senses -/
public import MicroSimulator.Coupling.Model.RandomState /- stronglyMeasurable_pi -/
public import MicroSimulator.WellPosedness.Equations.Felt /- Model.felt -/
public import MicroSimulator.WellPosedness.Equations.InRange /- InRange, isRegular_of_isSound -/
public import MicroSimulator.Mechanics.PushedColony /- Contacts.isSteady_drift -/

/-!
# The colony of a document as numbers

Between events the cells of a covered document push on each other, grow, and exchange signals. What
changes of a cell is its place, its axis, its length `l` under its load, its compression `C`, the
amount `q B` of each species in it, for its biomass `B`, and how much of the wait for its next
tumble is over. These are its *numbers*, and
`Model.cellOf` is the cell that has them. The amounts are used, and not the concentrations `q`,
since only the chemistry of the cell changes an amount, while growth dilutes a concentration. The
length under the load is used, and not the length at rest `l + C`, since the first is zero where
the second only equals `C`.

The rates of a document are functions of the numbers and of what each cell reads. `Model.moving`
puts them together to a `MovingColony`. It is where the check of the document is used: a rate that
the check accepts is locally Lipschitz and takes nothing from what is not there, and walls that fit
the cells push with no jump.

A rate is stated for any numbers, though those of a solution are special: a length is not negative,
and an axis has length one. Where another number is negative, the cell has zero in its place. Where
an axis is not of length one the cell has that of its start, which no rule reads, and the contacts
see the nearest point of the unit ball. So every rate is defined everywhere.

The fluid carries and turns the cells as well, and its velocity may jump in time. What each cell
feels of it is one more argument of the rates, `w`, on which they depend continuously. It follows
the numbers of the cell with no jump, `Model.feltOf`.

Starts with the same cells may differ in their radii. `Alike` is the space of these starts, and the
rates vary continuously over it as well as with what is sensed.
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

/-- One coordinate of a vector. -/
theorem locallyLipschitz_coordinate {X : Type*} [PseudoEMetricSpace X] {f : X → ℝ³}
    (hf : LocallyLipschitz f) (j : Fin 3) : LocallyLipschitz fun x => f x j := by
  have one : LipschitzWith 1 fun v : ℝ³ => v j := .of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact PiLp.norm_apply_le (v - w) j
  exact one.locallyLipschitz.comp hf

/-- A vector of its coordinates. -/
theorem locallyLipschitz_toLp {X : Type*} [PseudoEMetricSpace X] {f : X → Fin 3 → ℝ}
    (hf : ∀ j, LocallyLipschitz fun x => f x j) :
    LocallyLipschitz fun x => (WithLp.toLp 2 (f x) : ℝ³) :=
  (PiLp.lipschitzWith_toLp 2 fun _ : Fin 3 => ℝ).locallyLipschitz.comp (locallyLipschitz_pi hf)

/-! ### Readings along a change -/

namespace Document.Strain.Reads

variable {names : Vocabulary} {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
  {strain : Strain names} {range : Range names} {reading : X → names.Reading}
  {colony share : X → ℝ}

/-- Readings along what varies continuously. -/
theorem comp (reads : strain.Reads range reading colony share) {f : Y → X}
    (hf : LocallyLipschitz f) :
    strain.Reads range (reading ∘ f) (colony ∘ f) (share ∘ f) where
  radius_eq _ := reads.radius_eq _
  pressed_le _ := reads.pressed_le _
  share_mem _ := reads.share_mem _
  unpressed none _ := reads.unpressed none _
  strain_eq _ _ := reads.strain_eq _ _
  property_near i p := hf.continuous.continuousAt.eventually (reads.property_near i (f p))
  property_finite i K := (reads.property_finite i K).subset fun _ ⟨p, small, eq⟩ => ⟨f p, small, eq⟩
  signal_lipschitz k := (reads.signal_lipschitz k).comp hf
  species_lipschitz s := (reads.species_lipschitz s).comp hf
  length_lipschitz := reads.length_lipschitz.comp hf
  rest_lipschitz := reads.rest_lipschitz.comp hf
  share_lipschitz := reads.share_lipschitz.comp hf
  place_lipschitz i := (reads.place_lipschitz i).comp hf
  radius_lipschitz := reads.radius_lipschitz.comp hf
  divisionLength_lipschitz := reads.divisionLength_lipschitz.comp hf
  anchor_lipschitz i := (reads.anchor_lipschitz i).comp hf
  levels_nonneg _ := reads.levels_nonneg _
  place_le _ := reads.place_le _
  divisionLength_le bounded _ := reads.divisionLength_le bounded _
  anchor_le _ := reads.anchor_le _
  least_radius _ := reads.least_radius _
  greatest_radius _ := reads.greatest_radius _
  least_property i low low_mem _ := reads.least_property i low low_mem _
  greatest_property i high high_mem _ := reads.greatest_property i high high_mem _

end Document.Strain.Reads

/-- **What the numbers of a cell are of.** -/
inductive CellNumber (names : Vocabulary) where
  /-- a coordinate of its center -/
  | place (j : Fin 3)
  /-- a coordinate of its axis -/
  | axis (j : Fin 3)
  /-- its length under its load -/
  | length
  /-- its compression -/
  | compression
  /-- the amount of a species in it -/
  | species (s : Fin names.species)
  /-- how much of its wait for the next random event of a sort is over -/
  | waited (sort : names.Chance)
deriving DecidableEq, Fintype

/-- The coordinates of a center and of an axis may be negative, and nothing here needs that a wait
is not. -/
def CellNumber.IsSigned {names : Vocabulary} : CellNumber names → Prop
  | .place _ | .axis _ | .waited _ => True
  | _ => False

namespace Model

variable {model : Model} (start : model.State)

/-- **The numbers of the cells.** -/
abbrev Number := start.alive × CellNumber model.names

/-- What the cells of a document sense. -/
abbrev Sensed := Senses (Fin model.names.signals) start.alive (Number start)

variable {start}

/-! ### The cells that have given numbers -/

section Cells

variable (z : Number start → ℝ) (i : start.alive)

/-- The center of a cell. -/
noncomputable def centerOf : ℝ³ := WithLp.toLp 2 fun j => z (i, .place j)

/-- The axis of a cell, which has length one along a solution. -/
noncomputable def axisOf : ℝ³ := WithLp.toLp 2 fun j => z (i, .axis j)

/-- The length of a cell under its load. -/
noncomputable def lengthOf : ℝ := max (z (i, .length)) 0

/-- The compression of a cell, which is none where nothing pushes. -/
noncomputable def compressionOf : ℝ :=
  if model.mechanics.enabled then max (z (i, .compression)) 0 else 0

/-- A length is not negative. -/
theorem lengthOf_nonneg : 0 ≤ lengthOf z i := le_max_right _ _

/-- Nor is a compression. -/
theorem compressionOf_nonneg : 0 ≤ compressionOf z i := by
  unfold compressionOf
  split_ifs
  exacts [le_max_right _ _, le_rfl]

open Classical in
/-- The rod of a cell at rest. -/
noncomputable def rodOf : Rod where
  x := centerOf z i
  p := if ‖axisOf z i‖ = 1 then axisOf z i else (start.cell i).rest.p
  l := lengthOf z i + compressionOf z i
  r := (start.cell i).rest.r
  unit_p := by
    split_ifs with unit
    exacts [unit, (start.cell i).rest.unit_p]
  l_nonneg := add_nonneg (lengthOf_nonneg z i) (compressionOf_nonneg z i)
  r_pos := (start.cell i).rest.r_pos

/-- **The cell that has the numbers** `z`. -/
noncomputable def cellOf : model.names.Cell :=
  { start.cell i with
    rest := rodOf z i
    C := compressionOf z i
    q := fun s => max (z (i, .species s)) 0 / (rodOf z i).B
    waited := fun sort => z (i, .waited sort) }

/-- The compression of such a cell is in order. -/
theorem isPressed_cellOf : (cellOf z i).IsPressed :=
  ⟨compressionOf_nonneg z i, le_add_of_nonneg_left (lengthOf_nonneg z i)⟩

/-- It has its length under its load. -/
theorem pressed_cellOf_l : (cellOf z i).pressed.l = lengthOf z i :=
  (isPressed_cellOf z i).l_eq.trans (add_sub_cancel_right _ _)

/-- **The place of a cell**, as contacts see it. -/
noncomputable def placeOf : RodPlace ℝ³ :=
  (centerOf z i, heldInBall 1 (axisOf z i), lengthOf z i, (start.cell i).rest.r)

/-- For an axis of length one it is that of the cell under its load. -/
theorem place_cellOf (unit : ‖axisOf z i‖ = 1) : (cellOf z i).pressed.place = placeOf z i := by
  have axis : (cellOf z i).pressed.p = heldInBall 1 (axisOf z i) :=
    (ite_eq_left unit).trans (heldInBall_eq unit.le).symm
  exact Prod.ext rfl (Prod.ext axis (Prod.ext (pressed_cellOf_l z i) rfl))

/-! ### How they move -/

/-- **What pushes on a cell.** -/
noncomputable def pushOf : ContactForce :=
  model.contacts.on (fun j => (start.cell j).mark.who) (placeOf z) i

/-- The load on a cell presses. -/
theorem load_pushOf_nonneg : 0 ≤ (pushOf z i).load :=
  Contacts.load_on_nonneg _ _ i

/-- **How crowded a cell is.** -/
noncomputable def crowdOf : ℝ :=
  model.crowding (placeOf z) i

/-- **How fast its axis turns** in fluid whose velocity has the gradient `G`. -/
noncomputable def turnOf (G : ℝ³ →L[ℝ] ℝ³) : ℝ³ :=
  if model.holds (start.cell i).mark then 0 else
  turn (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (crowdOf z i)
    (placeOf z i) G (pushOf z i)

/-- **What it feels of the fluid** at the time `t`. -/
noncomputable def feltOf (t : ℝ) : Felt :=
  model.felt t (cellOf z i).pressed

/-- **How fast its load presses it shorter.** -/
noncomputable def pressOf : ℝ :=
  if model.mechanics.enabled then
    press (model.environment.viscosity : ℚ) (model.mechanics.axialStiffness : ℚ) (crowdOf z i)
      (placeOf z i) (compressionOf z i) (pushOf z i)
  else 0

end Cells

/-- **What a cell with these numbers reads** where it senses `s`. -/
noncomputable def readingOf (s : Sensed start) (i : start.alive) : model.names.Reading where
  t := start.t
  c k := max (s.1 i k) 0
  cell := cellOf s.2 i
  rod := (cellOf s.2 i).pressed

/-- The strain of a cell. -/
abbrev strainAt (i : start.alive) : Strain model.names :=
  model.strain (start.cell i).mark.strain

/-- What is known of the cells of its strain. -/
abbrev rangeAt (i : start.alive) : Range model.names :=
  model.rangeOf (start.cell i).mark.strain

/-- The speed at which the cell swims. -/
noncomputable def swimOf (s : Sensed start) (i : start.alive) : ℝ :=
  (strainAt i).valueOf (readingOf s i) 0 (strainAt i).swimming

/-- **The rate at which the cell tumbles**, zero for one that is held in place. -/
noncomputable def tumbleOf (s : Sensed start) (i : start.alive) : ℝ :=
  if model.holds (start.cell i).mark then 0 else
    max ((strainAt i).valueOf (readingOf s i) 0 (strainAt i).tumbling) 0

open Classical in
/-- **The rate at which the reaction `j` of a strain happens in the cell**, zero in a cell of
another strain and where a molecule that it takes is missing. -/
noncomputable def reactOf (s : Sensed start) (i : start.alive) (strain : Fin model.names.strains)
    (j : Fin model.names.reactions) : ℝ :=
  ((model.strain strain).reactions j).elim 0 fun reaction =>
    if (start.cell i).mark.strain = strain ∧ reaction.IsAllowed (start.cell i).mark.property then
      max ((model.strain strain).valueOf (readingOf s i) 0 reaction.propensity) 0
    else 0

/-- **The rate at which neighbors make the cell one of the strain `target`.** -/
noncomputable def meetOf (s : Sensed start) (i : start.alive) (target : Fin model.names.strains) :
    ℝ :=
  (strainAt i).meeting target (placeOf s.2) (fun j => (start.cell j).mark.strain) i

/-- **The rate at which the cell sheds particles** of the strain `m`. -/
noncomputable def shedOf (s : Sensed start) (i : start.alive) (m : Fin model.names.strains) : ℝ :=
  max ((strainAt i).valueOf (readingOf s i) 0 ((strainAt i).shedding m)) 0 *
    ((cellOf s.2 i).rest.B / (model.particleRod m 0).B)

/-- **The rate of the random events** of each sort. -/
noncomputable def hazardOf (s : Sensed start) (i : start.alive) : model.names.Chance → ℝ
  | .tumble => tumbleOf s i
  | .react strain j => reactOf s i strain j
  | .meet target => meetOf s i target
  | .shed m => shedOf s i m

/-- **The velocity that carries a cell** in fluid of the velocity `w`: that of the fluid, and its
own along its axis. -/
noncomputable def carryOf (s : Sensed start) (i : start.alive) (w : ℝ³) : ℝ³ :=
  w + swimOf s i • heldInBall 1 (axisOf s.2 i)

/-- **The velocity of a cell** in fluid of the velocity `w`, zero for one that is held in
place. -/
noncomputable def driftOf (s : Sensed start) (i : start.alive) (w : ℝ³) : ℝ³ :=
  if model.holds (start.cell i).mark then 0 else
  drift (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (crowdOf s.2 i)
    (placeOf s.2 i) (carryOf s i w) (pushOf s.2 i)

/-- How fast the cell grows, under its load. -/
noncomputable def growthOf (s : Sensed start) (i : start.alive) : ℝ :=
  (strainAt i).growthRate (readingOf s i) * model.loadResponse (pushOf s.2 i).load

/-- The value of a rate for the cell. -/
noncomputable def rateOf (s : Sensed start) (i : start.alive) (rule : Option (Rule model.names)) :
    ℝ :=
  (strainAt i).valueOf (readingOf s i) (growthOf s i * (cellOf s.2 i).rest.B) rule

/-- **How fast each number changes** where the cells feel `w` of the fluid: what pulls and pushes a
cell moves it, turns it, and presses it shorter, growth lengthens it, its chemistry changes the
amounts, and its wait for each sort of random event passes at the rate of these. -/
noncomputable def changeOf (w : start.alive → Felt) (s : Sensed start) : Number start → ℝ
  | (i, .place j) => driftOf s i (w i).1 j
  | (i, .axis j) => turnOf s.2 i (w i).2 j
  | (i, .length) => growthOf s i * (cellOf s.2 i).rest.L - pressOf s.2 i
  | (i, .compression) => pressOf s.2 i
  | (i, .species q) => rateOf s i ((strainAt i).expression q) * (cellOf s.2 i).rest.B
  | (i, .waited sort) => hazardOf s i sort

/-- **How fast each number changes** at the time `t`, where each cell feels what its numbers have it
feel. -/
noncomputable def changeAt (t : ℝ) (s : Sensed start) : Number start → ℝ :=
  changeOf (fun i => feltOf s.2 i t) s

/-- **What each cell gives** of each signal. -/
noncomputable def givesOf (s : Sensed start) (i : start.alive) (k : Fin model.names.signals) : ℝ :=
  rateOf s i ((strainAt i).exchange k)

/-- **How fast each cell breaks each signal down.** -/
noncomputable def breaksOf (s : Sensed start) (i : start.alive) (k : Fin model.names.signals) :
    ℝ :=
  (strainAt i).valueOf (readingOf s i) 0 ((strainAt i).degradation k) * (cellOf s.2 i).rest.B

/-- A cell yields to its load in some time that is not negative. -/
theorem delay_nonneg (z : Number start → ℝ) (i : start.alive) :
    0 ≤ yieldDelay (alongIn ((model.environment.viscosity : ℚ) : ℝ) (lengthOf z i)
      (start.cell i).rest.r (crowdOf z i)) (lengthOf z i + 2 * (start.cell i).rest.r)
        ((model.mechanics.axialStiffness : ℚ) : ℝ) := by
  have r_pos := (start.cell i).rest.r_pos
  have l_nonneg := lengthOf_nonneg z i
  have K_pos : (0 : ℝ) < (model.mechanics.axialStiffness : ℚ) :=
    Rat.cast_pos.mpr model.mechanics.axialStiffness.2
  have drag := alongIn_pos (Rat.cast_pos.mpr model.environment.viscosity.2 :
    (0 : ℝ) < (model.environment.viscosity : ℚ)) l_nonneg r_pos
      (model.crowding_nonneg (placeOf z) i)
  change 0 < alongIn _ _ _ (crowdOf z i) at drag
  unfold yieldDelay
  positivity

/-! ### They vary continuously -/

/-- One number of the cells. -/
theorem locallyLipschitz_number (j : Number start) :
    LocallyLipschitz fun s : Sensed start => s.2 j :=
  ((LipschitzWith.eval j).comp LipschitzWith.prod_snd).locallyLipschitz

/-- **Colonies alike**: states of the cells that `start` has, each of the same strain and with the
same properties, in the range of the check. They differ in their radii and division lengths, and in
all that the numbers of the cells and the signals say. -/
structure Alike (limits : model.Limits) (reach : ℝ) (start : model.State) where
  /-- the time -/
  t : ℝ
  /-- the cells -/
  cell : start.alive → model.names.Cell
  /-- the signals -/
  c : Fin model.names.signals → Lp ℝ 2 model.device.volume
  /-- the cells have the same strains -/
  strain_eq : ∀ i, (cell i).mark.strain = (start.cell i).mark.strain
  /-- the cells keep the same properties, and the same of them are held in place -/
  kept_eq : ∀ i, (cell i).mark.kept = (start.cell i).mark.kept
  /-- the state is in range -/
  inRange : InRange limits reach ⟨t, start.alive, cell, c⟩

variable {limits : model.Limits} {reach : ℝ}

namespace Alike

/-- The state that a colony alike is in. -/
abbrev state (alike : Alike limits reach start) : model.State :=
  ⟨alike.t, start.alive, alike.cell, alike.c⟩

/-- The cells have the same properties. -/
theorem property_eq (alike : Alike limits reach start) (i : start.alive) :
    (alike.cell i).mark.property = (start.cell i).mark.property :=
  congrArg Prod.fst (alike.kept_eq i)

/-- The same cells stay where they are. -/
theorem holds_eq (alike : Alike limits reach start) (i : start.alive) :
    model.holds (alike.cell i).mark = model.holds (start.cell i).mark :=
  congrArg (· || !model.mechanics.enabled) (congrArg (·.2.1) (alike.kept_eq i))

/-- Others push and pull the cells alike. -/
theorem who_eq (alike : Alike limits reach start) (i : start.alive) :
    (alike.cell i).mark.who = (start.cell i).mark.who :=
  Prod.ext (alike.strain_eq i) (congrArg (·.2.2) (alike.kept_eq i))

/-- A colony is alike itself. -/
def self (inRange : InRange limits reach start) : Alike limits reach start :=
  ⟨start.t, start.cell, start.c, fun _ => rfl, fun _ => rfl, inRange⟩

/-- What the rates of the cells depend on, beside what they sense: for each cell its radius, its
division length, and the place where its lineage is attached. -/
def coordinates (alike : Alike limits reach start) : start.alive → ℝ × ℝ × ℝ³ :=
  fun i => ((alike.cell i).rest.r, (alike.cell i).mark.divisionLength, (alike.cell i).mark.anchor)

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
  (LipschitzWith.prod_fst.comp (Alike.lipschitz_coordinates i)).locallyLipschitz

/-- The length of a cell under its load. -/
theorem locallyLipschitz_lengthOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      lengthOf (start := p.1.state) p.2.2 i :=
  locallyLipschitz_max_zero (locallyLipschitz_number_alike (i, .length))

/-- The compression of a cell. -/
theorem locallyLipschitz_compressionOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      compressionOf (start := p.1.state) p.2.2 i := by
  unfold compressionOf
  split_ifs
  · exact locallyLipschitz_max_zero (locallyLipschitz_number_alike (i, .compression))
  · exact .const 0

/-- The biomass of a cell. -/
theorem locallyLipschitz_B (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      (cellOf (start := p.1.state) p.2.2 i).rest.B :=
  LocallyLipschitz.contDiffAt_comp
    (φ := fun a : ℝ × ℝ × ℝ => Real.pi * a.1 ^ 2 * (a.2.1 + a.2.2 + 2 * a.1))
    ((locallyLipschitz_r i).prodMk
      ((locallyLipschitz_lengthOf i).prodMk (locallyLipschitz_compressionOf i)))
    fun _ => by fun_prop

/-- **The places of the cells.** -/
theorem locallyLipschitz_placeOf : LocallyLipschitz (β := start.alive → RodPlace ℝ³)
    fun p : Alike limits reach start × Sensed start => placeOf (start := p.1.state) p.2.2 :=
  locallyLipschitz_pi fun i =>
    (locallyLipschitz_toLp fun j => locallyLipschitz_number_alike (i, .place j)).prodMk
      (((lipschitzWith_heldInBall zero_le_one).locallyLipschitz.comp
        (locallyLipschitz_toLp fun j => locallyLipschitz_number_alike (i, .axis j))).prodMk
          ((locallyLipschitz_lengthOf i).prodMk (locallyLipschitz_r i)))

/-- A colony alike lies within the size of its places. -/
theorem placeOf_mem (p : Alike limits reach start × Sensed start) {R : ℝ}
    (le : ‖(placeOf (start := p.1.state) p.2.2 : start.alive → RodPlace ℝ³)‖ ≤ R) :
    placeOf (start := p.1.state) p.2.2 ∈
      coloniesWithin start.alive limits.thinnest limits.thickest R := by
  intro i
  have cell := (norm_le_pi_norm (placeOf (start := p.1.state) p.2.2) i).trans le
  have rest := (norm_snd_le (placeOf (start := p.1.state) p.2.2 i).2).trans
    (norm_snd_le (placeOf (start := p.1.state) p.2.2 i))
  exact ⟨(norm_fst_le _).trans cell, norm_heldInBall_le zero_le_one _,
    ⟨lengthOf_nonneg _ i, (le_abs_self _).trans (((norm_fst_le _).trans rest).trans cell)⟩,
    p.1.inRange.orderly.thick i, (p.1.inRange.greatest_radius i).trans (limits.le_thickest _)⟩

/-- **What is steady for the places of colonies varies continuously**, together with one more
quantity `C`, along all that the colony and what it senses follow. -/
theorem locallyLipschitz_steady {X F V : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup F]
    [NormedAddCommGroup V] {f : (start.alive → RodPlace ℝ³) × V → F}
    (steady : ∀ R, IsSteady
      (coloniesWithin start.alive limits.thinnest limits.thickest R ×ˢ {C : V | ‖C‖ ≤ R}) f)
    {q : X → Alike limits reach start × Sensed start} (hq : LocallyLipschitz q)
    {C : X → V} (hC : LocallyLipschitz C) :
    LocallyLipschitz fun x => f (placeOf (start := (q x).1.state) (q x).2.2, C x) := by
  have whole := (locallyLipschitz_placeOf (limits := limits) (reach := reach) (start := start)).comp
    hq |>.prodMk hC
  refine IsSteady.locallyLipschitz steady whole fun x => ?_
  refine ⟨‖((placeOf (start := (q x).1.state) (q x).2.2 : start.alive → RodPlace ℝ³), C x)‖ + 1,
    ?_⟩
  filter_upwards [whole.continuous.norm.tendsto x |>.eventually_lt_const (lt_add_one _)]
    with x' less
  exact ⟨placeOf_mem (q x') ((norm_fst_le _).trans less.le), (norm_snd_le _).trans less.le⟩

/-- What is steady for the places of colonies alone. -/
theorem locallyLipschitz_steady_place {F : Type*} [NormedAddCommGroup F]
    {f : (start.alive → RodPlace ℝ³) → F}
    (steady : ∀ R, IsSteady (coloniesWithin start.alive limits.thinnest limits.thickest R) f) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      f (placeOf (start := p.1.state) p.2.2) :=
  locallyLipschitz_steady (f := fun s => f s.1)
    (fun R => (steady R).along (fun _ within => within.1) fun _ _ => le_max_left _ _) .id
      (.const (0 : ℝ))

/-- The viscosity of a document is positive. -/
theorem viscosity_pos (model : Model) : (0 : ℝ) < (model.environment.viscosity : ℚ) :=
  Rat.cast_pos.mpr model.environment.viscosity.2

/-- Its friction is not negative. -/
theorem friction_nonneg (model : Model) : (0 : ℝ) ≤ (model.environment.friction : ℚ) := by
  exact_mod_cast model.environment.friction.2

section Moves

variable (sound : model.isSound) (i : start.alive)
include sound

omit sound in
/-- Alike colonies push and pull each other alike, so what pushes on a cell is a function of the
places. -/
theorem Alike.pushOf_eq (alike : Alike limits reach start) (z : Number start → ℝ) :
    pushOf (start := alike.state) z i =
      model.contacts.on (fun j => (start.cell j).mark.who)
        (placeOf (start := alike.state) z) i := by
  unfold pushOf
  exact congrArg (fun kind => model.contacts.on kind (placeOf (start := alike.state) z) i)
    (funext alike.who_eq)

/-- How fast it is pressed shorter. -/
theorem locallyLipschitz_pressOf :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
    pressOf (start := p.1.state) p.2.2 i := by
  unfold pressOf
  simp only [Alike.pushOf_eq]
  split_ifs
  · exact locallyLipschitz_steady (fun R => Contacts.isSteady_press (viscosity_pos model)
      limits.thinnest_pos (isRegular_of_isSound sound limits)
        (fun x => model.crowding_nonneg x i)
        (fun R => model.isSteady_crowding limits.thinnest_pos R i)
        (Rat.cast_pos.mpr model.mechanics.axialStiffness.2) R
          (fun j => (start.cell j).mark.who) i) .id (locallyLipschitz_compressionOf i)
  · exact .const 0

/-- What its load leaves of its growth. -/
theorem locallyLipschitz_shareOf :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      model.loadResponse (pushOf (start := p.1.state) p.2.2 i).load := by
  simp only [Alike.pushOf_eq]
  exact locallyLipschitz_steady_place fun R => Contacts.isSteady_response limits.thinnest_pos
    (isRegular_of_isSound sound limits) model.loadResponse
      model.exists_loadResponse_sub_le R (fun j => (start.cell j).mark.who) i

end Moves

/-- **What a cell sees** at any numbers, in a colony alike. -/
noncomputable def sightOf (i : start.alive) (p : Alike limits reach start × Sensed start) :
    Sight (strainAt i) (rangeAt i) (start.cell i).mark.strain limits.values where
  reading := readingOf (start := p.1.state) p.2 i
  colony := max reach ‖centerOf (start := p.1.state) p.2.2 i‖
  share := model.loadResponse (pushOf (start := p.1.state) p.2.2 i).load
  radius_eq := rfl
  pressed_le := (isPressed_cellOf (start := p.1.state) p.2.2 i).l_le
  share_mem :=
    have presses := load_pushOf_nonneg (start := p.1.state) p.2.2 i
    ⟨model.loadResponse.nonneg _ presses, model.loadResponse.le_one _ presses⟩
  unpressed none := by
    rw [pressed_rangeOf] at none
    refine ⟨congrArg Rod.l (Cell.pressed_eq ?_), model.response_eq_one none _⟩
    change compressionOf (start := p.1.state) p.2.2 i = 0
    unfold compressionOf
    rw [none]
    rfl
  strain_eq := p.1.strain_eq i
  property_mem q := ⟨_, p.1.inRange.mark_mem i, rfl⟩
  least_property := by
    have least := (limits.properties _ (p.1.inRange.mark_mem i)).least
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i] at least
  greatest_property := by
    have greatest := (limits.properties _ (p.1.inRange.mark_mem i)).greatest
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i] at greatest
  levels_nonneg v := by
    cases v with
    | signal k => exact le_max_right _ _
    | species q =>
      exact div_nonneg (le_max_right _ _) (cellOf (start := p.1.state) p.2.2 i).rest.B_pos.le
    | length => exact (cellOf (start := p.1.state) p.2.2 i).rest.l_nonneg
    | biomass => exact le_rfl
    | colony => exact le_max_of_le_right (norm_nonneg _)
    | count => exact abs_nonneg _
  least_radius := by
    have least := p.1.inRange.least_radius i
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i] at least
  greatest_radius := by
    have greatest := p.1.inRange.greatest_radius i
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i] at greatest
  place_le j := (PiLp.norm_apply_le (centerOf (start := p.1.state) p.2.2 i) j).trans
    (le_max_right _ _)
  divisionLength_le bounded := by
    refine (p.1.inRange.divisionLength_le i ?_).trans (le_max_left _ _)
    rwa [show (p.1.state.cell i).mark.strain = _ from p.1.strain_eq i]
  anchor_le j := ((PiLp.norm_apply_le _ j).trans (p.1.inRange.anchor_le i)).trans
    (le_max_left _ _)

/-- It varies continuously. -/
theorem locallyLipschitz_sightOf (sound : model.isSound) (i : start.alive) :
    LocallyLipschitz (sightOf (limits := limits) (reach := reach) i) := by
  have parts := Alike.lipschitz_coordinates (limits := limits) (reach := reach) i
  have pressed : LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      (cellOf (start := p.1.state) p.2.2 i).pressed.l := by
    simp only [pressed_cellOf_l]
    exact locallyLipschitz_lengthOf i
  have coordinates : LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      (sightOf i p).coordinates := by
    refine .prodMk (locallyLipschitz_pi fun k => ?_) (.prodMk (locallyLipschitz_pi fun q => ?_)
      (.prodMk (locallyLipschitz_pi fun j => locallyLipschitz_number_alike (i, .place j))
        (.prodMk ?_ (.prodMk (locallyLipschitz_r i)
          (.prodMk
            (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp parts)).locallyLipschitz
            (locallyLipschitz_pi fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).lipschitzWith.comp
              (LipschitzWith.prod_snd.comp
                (LipschitzWith.prod_snd.comp parts))).locallyLipschitz))))))
    · have read : LipschitzWith 1 fun s : Sensed start => s.1 i k :=
        ((LipschitzWith.eval k).comp ((LipschitzWith.eval i).comp LipschitzWith.prod_fst)).weaken
          (by simp)
      exact locallyLipschitz_max_zero
        (read.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz)
    · refine LocallyLipschitz.contDiffAt_comp (φ := fun a : ℝ × ℝ => a.1 / a.2)
        ((locallyLipschitz_max_zero (locallyLipschitz_number_alike (i, .species q))).prodMk
          (locallyLipschitz_B i)) fun p => ?_
      exact contDiffAt_fst.div contDiffAt_snd (cellOf (start := p.1.state) p.2.2 i).rest.B_pos.ne'
    · exact pressed.prodMk (((locallyLipschitz_lengthOf i).add
        (locallyLipschitz_compressionOf i)).prodMk (locallyLipschitz_shareOf sound i))
  -- where the coordinates are close, so is what the cell sees, since the properties are the same
  refine fun p => ?_
  obtain ⟨K, t, t_mem, lipschitz⟩ := coordinates p
  refine ⟨K, t, t_mem, fun a a_mem b b_mem => ?_⟩
  have same : (sightOf i a).reading.cell.mark.property = (sightOf i b).reading.cell.mark.property :=
    (a.1.property_eq i).trans (b.1.property_eq i).symm
  exact (ite_eq_left same).trans_le (lipschitz a_mem b_mem)

/-- The strain of a cell in a colony alike. -/
theorem strainAt_alike (alike : Alike limits reach start) (i : start.alive) :
    strainAt (start := alike.state) i = strainAt i :=
  congrArg model.strain (alike.strain_eq i)

/-- The growth of a cell in a colony alike. -/
theorem growthOf_alike (alike : Alike limits reach start) (s : Sensed start) (i : start.alive) :
    growthOf (start := alike.state) s i =
      (strainAt i).growthRate (readingOf (start := alike.state) s i) *
        model.loadResponse (pushOf (start := alike.state) s.2 i).load := by
  unfold growthOf
  rw [strainAt_alike]

variable (sound : model.isSound)
include sound

/-- **The cells of all colonies alike read** as their strain does. -/
theorem readsOf (i : start.alive) :
    (strainAt i).Reads (rangeAt i) (fun p : Alike limits reach start × Sensed start =>
      readingOf (start := p.1.state) p.2 i)
        (fun p => max reach ‖centerOf (start := p.1.state) p.2.2 i‖)
        fun p => model.loadResponse (pushOf (start := p.1.state) p.2.2 i).load :=
  (Sight.reads (values := limits.values) limits.finite).comp (locallyLipschitz_sightOf sound i)

/-- **What a rate that the check accepts takes of a level** is nothing where the level is zero. -/
theorem rateOf_nonneg (inRange : InRange limits reach start) {i : start.alive}
    {rule : Option (Rule model.names)}
    {v : model.names.Quantity} (keeps : (strainAt i).keepsNonneg (rangeAt i) rule v)
    {s : Sensed start} (gone : ∀ colony, levels (readingOf s i) colony v = 0) :
    0 ≤ rateOf s i rule :=
  ((readsOf sound i).comp (f := fun _ : Unit => (Alike.self inRange, s))
    (.const _)).valueOf_nonneg (fun _ => gone _) keeps ()

/-- The conditions of the check on a rule of expression. -/
theorem keeps_expression (n : Fin model.names.strains) (q : Fin model.names.species) :
    (model.strain n).keepsNonneg (model.rangeOf n) ((model.strain n).expression q)
      (.species q) :=
  (Strain.facts (isSound_strain sound n)).expression q

/-- The conditions of the check on a rule of exchange. -/
theorem keeps_exchange (n : Fin model.names.strains) (k : Fin model.names.signals) :
    (model.strain n).keepsNonneg (model.rangeOf n) ((model.strain n).exchange k)
      (.signal k) :=
  (Strain.facts (isSound_strain sound n)).exchange k

/-- The growth of a cell has a bound that is not negative. -/
theorem exists_growthBound (n : Fin model.names.strains) :
    ∃ x, (model.strain n).growthBound (model.rangeOf n) none = some x ∧ x.isNonneg :=
  (Option.any_eq_true _ _).mp (Strain.facts (isSound_strain sound n)).growth

/-- The degradation of a signal has a bound that is not negative. -/
theorem exists_degradation {i : start.alive} {k : Fin model.names.signals} :
    (strainAt i).degradation k = none ∨ ∃ rule x, (strainAt i).degradation k = some rule ∧
      rule.bound ((strainAt i).rules (rangeAt i) none) = some x ∧ x.isNonneg := by
  have meets := (Strain.facts (isSound_strain sound (start.cell i).mark.strain)).degradation k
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
  exact locallyLipschitz_mul
    ((readsOf sound i).growthRate (absent := none) (by simp) x_eq).lipschitz
    (locallyLipschitz_shareOf sound i)

/-- No cell shrinks. -/
theorem growthOf_nonneg (inRange : InRange limits reach start) (s : Sensed start)
    (i : start.alive) : 0 ≤ growthOf s i := by
  obtain ⟨x, x_eq, sign⟩ := exists_growthBound sound (start.cell i).mark.strain
  exact mul_nonneg (((readsOf sound i).growthRate (absent := none) (by simp) x_eq).nonneg
    sign (Alike.self inRange, s)) (model.loadResponse.nonneg _ (load_pushOf_nonneg _ i))

/-- What a rule states varies continuously if its bound is known. -/
private theorem locallyLipschitz_valueOf_of_meets (i : start.alive)
    {rule : Option (Rule model.names)}
    (meets : Strain.meets rule ((strainAt i).rules (rangeAt i) none) fun _ => true) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      (strainAt i).valueOf (readingOf (start := p.1.state) p.2 i) 0 rule := by
  cases rule with
  | none => exact .const 0
  | some rule =>
    obtain ⟨x, x_eq, _⟩ := (Option.any_eq_true _ _).mp meets
    exact ((readsOf sound i).valueOf (absent := Option.none) (by simp) (fun _ => 0)
      x_eq).lipschitz

/-- **Cells swim at a speed that varies continuously.** -/
theorem locallyLipschitz_swimOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      swimOf (start := p.1.state) p.2 i := by
  unfold swimOf
  simp only [strainAt_alike]
  exact locallyLipschitz_valueOf_of_meets sound i
    (Strain.facts (isSound_strain sound _)).swimming

/-- **They tumble at a rate that varies continuously.** -/
theorem locallyLipschitz_tumbleOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      tumbleOf (start := p.1.state) p.2 i := by
  unfold tumbleOf
  simp only [Alike.holds_eq, strainAt_alike]
  split_ifs
  · exact .const 0
  · exact locallyLipschitz_max_zero
      (locallyLipschitz_valueOf_of_meets sound i
        (Strain.facts (isSound_strain sound _)).tumbling)

/-- **Their reactions happen at rates that vary continuously.** -/
theorem locallyLipschitz_reactOf (i : start.alive) (strain : Fin model.names.strains)
    (j : Fin model.names.reactions) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      reactOf (start := p.1.state) p.2 i strain j := by
  classical
  cases stated : (model.strain strain).reactions j with
  | none =>
    simp only [reactOf, stated, Option.elim_none]
    exact .const 0
  | some reaction =>
    have alike (p : Alike limits reach start × Sensed start) :
        reactOf (start := p.1.state) p.2 i strain j =
          if (start.cell i).mark.strain = strain ∧
              reaction.IsAllowed (start.cell i).mark.property then
            max ((model.strain strain).valueOf (readingOf (start := p.1.state) p.2 i) 0
              reaction.propensity) 0
          else 0 := by
      unfold reactOf
      rw [stated]
      exact if_congr (Iff.of_eq (congrArg₂ (fun s held => s = strain ∧ reaction.IsAllowed held)
        (p.1.strain_eq i) (p.1.property_eq i))) rfl rfl
    simp only [alike]
    split_ifs with own
    · obtain ⟨rfl, _⟩ := own
      exact locallyLipschitz_max_zero (locallyLipschitz_valueOf_of_meets sound i
        ((Strain.facts (isSound_strain sound _)).propensity j reaction stated))
    · exact .const 0

omit sound in
/-- **Neighbors change their strains at rates that vary continuously.** -/
theorem locallyLipschitz_meetOf (i : start.alive) (target : Fin model.names.strains) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      meetOf (start := p.1.state) p.2 i target := by
  have alike (p : Alike limits reach start × Sensed start) :
      meetOf (start := p.1.state) p.2 i target = (strainAt i).meeting target
        (placeOf (start := p.1.state) p.2.2) (fun j => (start.cell j).mark.strain) i := by
    unfold meetOf
    rw [strainAt_alike, funext p.1.strain_eq]
  simp only [alike]
  exact (strainAt i).locallyLipschitz_meeting target _ locallyLipschitz_placeOf

/-- **They shed at rates that vary continuously.** -/
theorem locallyLipschitz_shedOf (i : start.alive) (m : Fin model.names.strains) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      shedOf (start := p.1.state) p.2 i m := by
  unfold shedOf
  simp only [strainAt_alike, div_eq_mul_inv]
  exact locallyLipschitz_mul (locallyLipschitz_max_zero (locallyLipschitz_valueOf_of_meets sound i
    ((Strain.facts (isSound_strain sound _)).shedding m)))
      (locallyLipschitz_mul (locallyLipschitz_B i) (.const _))

/-- **The rates of the random events vary continuously.** -/
theorem locallyLipschitz_hazardOf (i : start.alive) (sort : model.names.Chance) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      hazardOf (start := p.1.state) p.2 i sort := by
  cases sort
  exacts [locallyLipschitz_tumbleOf sound i, locallyLipschitz_reactOf sound i _ _,
    locallyLipschitz_meetOf i _, locallyLipschitz_shedOf sound i _]

/-- A rate that the check accepts varies continuously. -/
theorem locallyLipschitz_rateOf {i : start.alive}
    {rule : Strain model.names → Option (Rule model.names)} {v : model.names.Quantity}
    (keeps : (strainAt i).keepsNonneg (rangeAt i) (rule (strainAt i)) v) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      rateOf (start := p.1.state) p.2 i (rule (strainAt (start := p.1.state) i)) := by
  unfold rateOf
  simp only [growthOf_alike, strainAt_alike]
  exact (readsOf sound i).locallyLipschitz_valueOf keeps

omit sound in
/-- What does not depend on the fluid varies continuously with it too. -/
theorem _root_.LocallyLipschitz.at_any {A W S F : Type*} [PseudoEMetricSpace A]
    [PseudoEMetricSpace W] [PseudoEMetricSpace S] [PseudoEMetricSpace F] {f : A × S → F}
    (hf : LocallyLipschitz f) : LocallyLipschitz fun p : A × W × S => f (p.1, p.2.2) :=
  hf.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz)

omit sound in
/-- The axis of a cell, as contacts see it, varies continuously. -/
theorem locallyLipschitz_axis (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      heldInBall 1 (axisOf (start := p.1.state) p.2.2 i) :=
  (lipschitzWith_heldInBall zero_le_one).locallyLipschitz.comp
    (locallyLipschitz_toLp fun j => locallyLipschitz_number_alike (i, .axis j))

omit sound in
/-- A vector and a multiple of another vary continuously together. -/
private theorem locallyLipschitz_add_smul {X : Type*} [PseudoEMetricSpace X] {v p : X → ℝ³}
    {c : X → ℝ} (hv : LocallyLipschitz v) (hc : LocallyLipschitz c) (hp : LocallyLipschitz p) :
    LocallyLipschitz fun x => v x + c x • p x :=
  locallyLipschitz_toLp (f := fun x j => v x j + c x * p x j) fun j =>
    (locallyLipschitz_coordinate hv j).add
      (locallyLipschitz_mul hc (locallyLipschitz_coordinate hp j))

/-- **The velocity that carries a cell** varies continuously, with that of the fluid as well. -/
theorem locallyLipschitz_carryOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × ℝ³ × Sensed start =>
      carryOf (start := p.1.state) p.2.2 i p.2.1 :=
  locallyLipschitz_add_smul (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
    (LocallyLipschitz.at_any (W := ℝ³) (locallyLipschitz_swimOf sound i))
    (LocallyLipschitz.at_any (W := ℝ³) (locallyLipschitz_axis i))

/-- The velocity of a cell varies continuously. -/
theorem locallyLipschitz_driftOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × ℝ³ × Sensed start =>
    driftOf (start := p.1.state) p.2.2 i p.2.1 := by
  have carries := locallyLipschitz_carryOf (limits := limits) (reach := reach) sound i
  have pushes (p : Alike limits reach start × ℝ³ × Sensed start) :=
    p.1.pushOf_eq i p.2.2.2
  unfold driftOf
  simp only [Alike.holds_eq, pushes]
  split_ifs
  · exact .const 0
  · exact locallyLipschitz_steady (fun R => Contacts.isSteady_drift (viscosity_pos model)
      (friction_nonneg model) limits.thinnest_pos (isRegular_of_isSound sound limits)
        (fun x => model.crowding_nonneg x i)
        (fun R => model.isSteady_crowding limits.thinnest_pos R i) R
        (fun j => (start.cell j).mark.who) i)
        (LipschitzWith.prod_fst.locallyLipschitz.prodMk
          (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz) carries

/-- The turn of its axis varies continuously, with the gradient of the velocity of the fluid as
well. -/
theorem locallyLipschitz_turnOf (i : start.alive) :
    LocallyLipschitz fun p : Alike limits reach start × (ℝ³ →L[ℝ] ℝ³) × Sensed start =>
    turnOf (start := p.1.state) p.2.2.2 i p.2.1 := by
  have pushes (p : Alike limits reach start × (ℝ³ →L[ℝ] ℝ³) × Sensed start) :=
    p.1.pushOf_eq i p.2.2.2
  unfold turnOf
  simp only [Alike.holds_eq, pushes]
  split_ifs
  · exact .const 0
  · exact locallyLipschitz_steady (fun R => Contacts.isSteady_turn (viscosity_pos model)
      (friction_nonneg model) limits.thinnest_pos (isRegular_of_isSound sound limits)
        (fun x => model.crowding_nonneg x i)
        (fun R => model.isSteady_crowding limits.thinnest_pos R i) R
        (fun j => (start.cell j).mark.who) i)
        (LipschitzWith.prod_fst.locallyLipschitz.prodMk
          (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz)
        (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz

/-- **The numbers change at rates that vary continuously**, with the colony, with what the cells
feel of the fluid, and with what the colony senses. -/
theorem locallyLipschitz_changeOf :
    LocallyLipschitz (β := Number start → ℝ)
      fun p : Alike limits reach start × (start.alive → Felt) × Sensed start =>
      changeOf (start := p.1.state) p.2.1 p.2.2 := by
  refine locallyLipschitz_pi fun ⟨i, n⟩ => ?_
  -- what one cell feels, beside the colony and what it senses
  have feels {V : Type} [PseudoEMetricSpace V] {part : Felt → V} (one : LipschitzWith 1 part) :
      LocallyLipschitz fun p : Alike limits reach start × (start.alive → Felt) × Sensed start =>
        (p.1, part (p.2.1 i), p.2.2) :=
    LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((one.comp ((LipschitzWith.eval i).comp
        (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd))).locallyLipschitz.prodMk
          (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz)
  cases n with
  | place j =>
    simp only [changeOf]
    exact locallyLipschitz_coordinate
      ((locallyLipschitz_driftOf sound i).comp (feels LipschitzWith.prod_fst)) j
  | axis j =>
    simp only [changeOf]
    exact locallyLipschitz_coordinate
      ((locallyLipschitz_turnOf sound i).comp (feels LipschitzWith.prod_snd)) j
  | length =>
    simp only [changeOf]
    exact ((locallyLipschitz_mul (locallyLipschitz_growthOf sound i)
      (((locallyLipschitz_lengthOf i).add (locallyLipschitz_compressionOf i)).add
        (locallyLipschitz_mul (.const 2) (locallyLipschitz_r i)))).sub
          (locallyLipschitz_pressOf sound i)).at_any
  | compression =>
    simp only [changeOf]
    exact (locallyLipschitz_pressOf sound i).at_any
  | species q =>
    simp only [changeOf]
    exact (locallyLipschitz_mul (locallyLipschitz_rateOf sound
      (rule := fun strain => strain.expression q) (keeps_expression sound _ q))
        (locallyLipschitz_B i)).at_any
  | waited sort =>
    simp only [changeOf]
    exact (locallyLipschitz_hazardOf sound i sort).at_any

/-- **What the cells give varies continuously.** -/
theorem locallyLipschitz_givesOf :
    LocallyLipschitz (β := start.alive → Fin model.names.signals → ℝ)
      fun p : Alike limits reach start × Sensed start => givesOf (start := p.1.state) p.2 :=
  locallyLipschitz_pi fun _ => locallyLipschitz_pi fun k => locallyLipschitz_rateOf sound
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
    exact ((readsOf sound i).valueOf (absent := Option.none) (by simp) (fun _ => 0)
      x_eq).lipschitz

omit sound in
/-- What varies continuously in all colonies alike does so in one. -/
theorem _root_.LocallyLipschitz.at_self {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {f : Alike limits reach start × E → F} (hf : LocallyLipschitz f)
    (inRange : InRange limits reach start) :
    LocallyLipschitz fun s => f (Alike.self inRange, s) :=
  hf.comp (LocallyLipschitz.const _ |>.prodMk .id)

/-! ### What the cells feel -/

omit sound in
/-- The place of a cell follows its numbers. -/
theorem exists_dist_centerOf_le (i : start.alive) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z z' : Number start → ℝ, dist (centerOf z i) (centerOf z' i) ≤ C * ‖z - z'‖ := by
  have numbers : LipschitzWith 1 fun (z : Number start → ℝ) (j : Fin 3) => z (i, .place j) :=
    .of_dist_le_mul fun z z' => by
      rw [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist z z' _
  have whole := (PiLp.lipschitzWith_toLp 2 fun _ : Fin 3 => ℝ).comp numbers
  exact ⟨_, NNReal.coe_nonneg _, fun z z' =>
    (whole.dist_le_mul z z').trans_eq (congrArg _ (dist_eq_norm _ _))⟩

omit sound in
/-- **What the cells feel is bounded, and follows their numbers and their radii**, in all colonies
alike and at all times. -/
theorem exists_feltOf_sub_le (limits : model.Limits) (reach : ℝ) (start : model.State) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t (alike alike' : Alike limits reach start) (z z' : Number start → ℝ) i,
      ‖feltOf (start := alike.state) z i t‖ ≤ K ∧
        ‖feltOf (start := alike.state) z i t - feltOf (start := alike'.state) z' i t‖ ≤
          K * (‖z - z'‖ + |(alike.cell i).rest.r - (alike'.cell i).rest.r|) := by
  obtain ⟨K, K_nonneg, near⟩ :=
    model.exists_felt_sub_le (greatest := limits.thickest) limits.thinnest_pos
  choose C C_nonneg moves using exists_dist_centerOf_le (start := start)
  have C_le (i : start.alive) : C i ≤ ∑ i, C i :=
    Finset.single_le_sum (fun i _ => C_nonneg i) (Finset.mem_univ i)
  have sum_nonneg : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => C_nonneg i
  refine ⟨K * (∑ i, C i + 1), by positivity, fun t alike alike' z z' i => ?_⟩
  obtain ⟨le, close⟩ := near t (cellOf (start := alike.state) z i).pressed
    (cellOf (start := alike'.state) z' i).pressed (alike.inRange.orderly.thick i)
      ((alike.inRange.greatest_radius i).trans (limits.le_thickest _))
        (alike'.inRange.orderly.thick i)
          ((alike'.inRange.greatest_radius i).trans (limits.le_thickest _))
  refine ⟨le.trans (le_mul_of_one_le_right K_nonneg (by linarith)), close.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K_nonneg
  have place : dist (centerOf z i) (centerOf z' i) ≤ (∑ i, C i) * ‖z - z'‖ :=
    (moves i z z').trans (mul_le_mul_of_nonneg_right (C_le i) (norm_nonneg _))
  change dist (centerOf z i) (centerOf z' i) +
    |(alike.cell i).rest.r - (alike'.cell i).rest.r| ≤ _
  nlinarith [norm_nonneg (z - z'),
    mul_nonneg sum_nonneg (abs_nonneg ((alike.cell i).rest.r - (alike'.cell i).rest.r))]

omit sound in
/-- What the cells feel is bounded, whatever their numbers are. -/
theorem feltOf_le (inRange : InRange limits reach start) (z : ℝ → Number start → ℝ) (a : ℝ) :
    ∃ U : ℝ, ∀ t i, ‖feltOf (z t) i (a + t)‖ ≤ U :=
  (exists_feltOf_sub_le limits reach start).imp fun _ near t i =>
    (near.2 (a + t) (Alike.self inRange) (Alike.self inRange) (z t) (z t) i).1

omit sound in
/-- **What the cells feel is a rate that depends on the time**, and on their numbers. -/
theorem isTimedRate_feltOf (inRange : InRange limits reach start) :
    IsTimedRate fun t (s : Sensed start) (i : start.alive) => feltOf s.2 i t := by
  obtain ⟨K, K_nonneg, near⟩ := exists_feltOf_sub_le limits reach start
  let self := Alike.self inRange
  refine ⟨fun R => ⟨K, K_nonneg, fun t s s' _ _ => ?_⟩, ⟨K, fun t => ?_⟩, fun s => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    refine (near t self self s.2 s'.2 i).2.trans (mul_le_mul_of_nonneg_left ?_ K_nonneg)
    rw [sub_self, abs_zero, add_zero]
    exact norm_snd_le (s - s')
  · exact (pi_norm_le_iff_of_nonneg K_nonneg).mpr fun i => (near t self self _ 0 i).1
  · exact stronglyMeasurable_pi fun i => model.stronglyMeasurable_felt _

/-- **The weights of a colony that moves**, in a device of the volume `μ`: those by which its cells
read the signals, and those by which they cover the space around them. -/
structure Weights (start : model.State) (μ : Measure ℝ³) where
  /-- the weights by which a cell reads and exchanges signals -/
  near : (Number start → ℝ) → start.alive → Weight μ
  /-- the weights by which it covers the space around it -/
  around : (Number start → ℝ) → start.alive → Weight μ
  /-- they vary with the numbers -/
  near_varies : ∀ i, Weight.Varies fun z => near z i
  /-- so do these -/
  around_varies : ∀ i, Weight.Varies fun z => around z i

/-- A cell without a length gains one. -/
theorem changeOf_length_nonneg (inRange : InRange limits reach start)
    (w : start.alive → Felt) (s : Sensed start)
    (i : start.alive) (gone : s.2 (i, .length) = 0) : 0 ≤ changeOf w s (i, .length) := by
  have grows := mul_nonneg (growthOf_nonneg sound inRange s i) (cellOf s.2 i).rest.L_pos.le
  have no_length : lengthOf s.2 i = 0 := by rw [lengthOf, gone, max_self]
  suffices presses : pressOf s.2 i ≤ 0 from sub_nonneg.mpr (presses.trans grows)
  unfold pressOf
  split_ifs
  · change yieldRate (lengthOf s.2 i) _ _ _ (yieldDelay
      (alongIn _ (lengthOf s.2 i) (start.cell i).rest.r (crowdOf s.2 i))
        (lengthOf s.2 i + 2 * (start.cell i).rest.r) _) ≤ 0
    have delay := delay_nonneg s.2 i
    unfold yieldRate
    rw [no_length] at delay ⊢
    rw [zero_mul, zero_div, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (compressionOf_nonneg _ i)) delay
  · exact le_rfl

omit sound in
/-- A cell without a compression is only pressed shorter. -/
theorem changeOf_compression_nonneg (w : start.alive → Felt) (s : Sensed start) (i : start.alive)
    (gone : s.2 (i, .compression) = 0) : 0 ≤ changeOf w s (i, .compression) := by
  change 0 ≤ pressOf s.2 i
  have none : compressionOf s.2 i = 0 := by
    unfold compressionOf
    rw [gone, max_self, ite_self]
  unfold pressOf
  split_ifs
  · change 0 ≤ yieldRate (lengthOf s.2 i) (compressionOf s.2 i) _ _
      (yieldDelay (alongIn _ (lengthOf s.2 i) _ _) _ _)
    unfold yieldRate
    rw [none, sub_zero]
    exact div_nonneg (div_nonneg (mul_nonneg (lengthOf_nonneg _ i) (load_pushOf_nonneg _ i))
      (Rat.cast_pos.mpr model.mechanics.axialStiffness.2).le) (delay_nonneg s.2 i)
  · exact le_rfl

/-- **The cells of a document between events**, in a device of the volume `μ`. The numbers change
with what the cells feel of the fluid, which follows the clock and the numbers. -/
noncomputable def moving (inRange : InRange limits reach start) {μ : Measure ℝ³}
    (weights : Weights start μ) :
    MovingColony μ (Fin model.names.signals) start.alive (Number start) where
  near := weights.near
  around := weights.around
  signed j := j.2.IsSigned
  near_varies := weights.near_varies
  around_varies := weights.around_varies
  change := changeAt
  gives := givesOf
  breaks := breaksOf
  change_timed := .through (f := fun p : (start.alive → Felt) × Sensed start => changeOf p.1 p.2)
    ((locallyLipschitz_changeOf sound).at_self inRange) (isTimedRate_feltOf inRange)
  gives_lipschitz := (locallyLipschitz_givesOf sound).at_self inRange
  breaks_lipschitz := (locallyLipschitz_breaksOf sound).at_self inRange
  change_nonneg t s j unsigned gone := by
    obtain ⟨i, _ | _ | _ | _ | q | _⟩ := j
    · exact absurd trivial unsigned
    · exact absurd trivial unsigned
    · exact changeOf_length_nonneg sound inRange _ s i gone
    · exact changeOf_compression_nonneg _ s i gone
    · refine mul_nonneg (rateOf_nonneg sound inRange (keeps_expression sound _ q) fun _ => ?_)
        (cellOf s.2 i).rest.B_pos.le
      change max (s.2 (i, .species q)) 0 / _ = 0
      rw [gone, max_self, zero_div]
    · exact absurd trivial unsigned
  gives_nonneg s i k gone := by
    refine rateOf_nonneg sound inRange (keeps_exchange sound _ k) fun _ => ?_
    change max (s.1 i k) 0 = 0
    rw [gone, max_self]
  breaks_nonneg s i k := by
    refine mul_nonneg ?_ (cellOf s.2 i).rest.B_pos.le
    rcases exists_degradation (i := i) (k := k) sound with none | ⟨rule, x, rule_eq, x_eq, sign⟩
    · rw [none]
      exact le_rfl
    · rw [rule_eq]
      exact ((readsOf sound i).valueOf (absent := Option.none) (by simp) (fun _ => 0)
        x_eq).nonneg sign (Alike.self inRange, s)

end Model

end MicroSimulator
