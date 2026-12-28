module

public import MicroSimulator.Document.Meaning.Basic /- Model.coupled -/
public import MicroSimulator.Document.Meaning.Start /- IsStart -/
public import MicroSimulator.WellPosedness.Equations.Rates /- Sight -/

/-!
# Colonies in range

The proof is about the states that a run of a sound document can reach. `State.IsOrderly` says that
the names, the waits, and the compressions of the cells are in order. A daughter then has a name
that no living cell has, and so has what a cell sheds. `Model.Limits` holds the numbers that do not
change in a history, such as the least and the greatest radius of a cell, and `Model.InRange` what a
state has to meet for the check to speak of it: no level is negative, the radii and the properties
are in the range of the strain, and no cell lies farther out than the *reach* of the colony, which
bounds its biomass as well.

In such a colony each cell reads what the check takes to be known, `Model.InRange.sight`. So its
walls push with no jump, `Model.isRegular_of_isSound`, and no cell shrinks,
`Model.InRange.growing_nonneg`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

/-! ### Orderly states -/

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ η M : Type*} (state : State device κ ξ η M)

/-- **Orderly states.** No cell is thinner than `r₀`, the compression of each is in order, no wait
is negative, and a living cell descends from another only through what that one has shed. -/
structure IsOrderly [Encodable η] (r₀ : ℝ) : Prop where
  /-- no cell is thinner -/
  thick : ∀ i, r₀ ≤ (state.cell i).rest.r
  /-- the compression of a cell is in order -/
  pressed : ∀ i, (state.cell i).IsPressed
  /-- no wait is negative -/
  waited_nonneg : ∀ i sort, 0 ≤ (state.cell i).waited sort
  /-- a cell that descends from another comes from what a random event of that one shed -/
  apart : ∀ i j : state.alive, ∀ k rest, (j : Name) = (i : Name) ++ k :: rest →
    ∃ sort, ∃ count < (state.cell i).chances sort, k = Name.shedNumber (Encodable.encode sort) count

variable {state} {r₀ : ℝ}

section Orderly

variable [Encodable η]

/-- The daughters of a cell of an orderly state have new names. -/
theorem IsOrderly.isFresh (orderly : state.IsOrderly r₀) (i : state.alive) : state.IsFresh i :=
  fun second mem =>
    have ⟨_, _, _, same⟩ := orderly.apart i ⟨_, mem⟩ second.toNat [] rfl
    Name.toNat_ne_shedNumber _ _ _ same

/-- **What a cell of an orderly state sheds next has a new name.** -/
theorem IsOrderly.shed_notMem (orderly : state.IsOrderly r₀) (i : state.alive) (sort : η) :
    Name.shed i (Encodable.encode sort) ((state.cell i).chances sort) ∉ state.alive := fun mem => by
  obtain ⟨sort', count, less, same⟩ := orderly.apart i ⟨_, mem⟩ _ [] rfl
  obtain ⟨sort_eq, count_eq⟩ := Name.shedNumber_inj.mp same
  cases Encodable.encode_injective sort_eq
  omega

/-- The biomass of a cell of an orderly state is at least `2πr₀³`. -/
theorem IsOrderly.le_B (orderly : state.IsOrderly r₀) (r₀_pos : 0 < r₀) (i : state.alive) :
    2 * Real.pi * r₀ ^ 3 ≤ (state.cell i).rest.B :=
  (state.cell i).rest.le_B r₀_pos.le (orderly.thick i)

/-- An orderly state has biomass for all its cells. -/
theorem IsOrderly.card_le (orderly : state.IsOrderly r₀) (r₀_pos : 0 < r₀) :
    2 * Real.pi * r₀ ^ 3 * state.alive.card ≤ state.biomass := by
  have := Finset.card_nsmul_le_sum Finset.univ (fun i => (state.cell i).rest.B) _
    fun i _ => orderly.le_B r₀_pos i
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm] at this
  exact this

end Orderly

end State

namespace Model

variable (model : Model)

/-! ### What a history does not change -/

/-- **The limits of a history**: numbers that hold for all cells at all times. -/
structure Limits where
  /-- a radius that no cell is thinner than -/
  thinnest : ℝ
  /-- a radius that no cell is thicker than -/
  thickest : ℝ
  /-- a number above all drawn lengths of strains whose draws have bounds -/
  longest : ℝ
  /-- the strains and properties of the cells -/
  marks : Set (Fin model.names.strains × (Fin model.names.properties → ℝ))
  /-- a cell has a radius -/
  thinnest_pos : 0 < thinnest
  /-- a bound of lengths is not negative -/
  longest_nonneg : 0 ≤ longest
  /-- no strain is thinner -/
  thinnest_le : ∀ s, thinnest ≤ ((model.rangeOf s).leastRadius : ℝ)
  /-- no strain is thicker -/
  le_thickest : ∀ s, ((model.rangeOf s).greatestRadius : ℝ) ≤ thickest
  /-- the thickest cell is one of a strain, so it fits where all strains do -/
  thickest_lt : ∀ W : ℝ, 0 < W → (∀ s, ((model.rangeOf s).greatestRadius : ℝ) < W) → thickest < W
  /-- the drawn lengths are below their bound -/
  sample_le : ∀ s length, (model.strain s).divisionLength = some length →
    (model.rangeOf s).holdsLength → ∀ u, |length.sample u| ≤ longest
  /-- the properties of a daughter are among them where those of her parent are -/
  deals : ∀ mark ∈ marks, ∀ u share second,
    (mark.1, (model.strain mark.1).deals u share mark.2 second) ∈ marks
  /-- a cell among them stays among them when it changes its strain -/
  becomes : ∀ mark ∈ marks, ∀ other, model.becomes mark.1 other → (other, mark.2) ∈ marks
  /-- a cell among them stays among them when a random event happens in it -/
  strikes : ∀ mark : Mark model.names, (mark.strain, mark.property) ∈ marks → ∀ sort,
    (mark.strain, model.propertyAfter mark sort) ∈ marks
  /-- a particle that some cell may shed is among them -/
  sheds : ∀ s m, ((model.strain s).shedding m).isSome → ∀ x u,
    (m, (model.particle m x u).mark.property) ∈ marks
  /-- a particle is as thick as cells of its strain may be -/
  round : ∀ m, ((model.rangeOf m).leastRadius : ℝ) ≤ ((model.strain m).radius : ℚ) ∧
    (((model.strain m).radius : ℚ) : ℝ) ≤ (model.rangeOf m).greatestRadius
  /-- it has no negative level -/
  particle_nonneg : ∀ m x u s, 0 ≤ (model.particle m x u).q s
  /-- cells change their strains only so often -/
  lineal : model.isLineal
  /-- every property is of its pool -/
  pooled : model.isPooled
  /-- a daughter holds no more of a pool than her parent -/
  poolOf_deals : ∀ s p u share held second,
    model.poolOf p ((model.strain s).deals u share held second) ≤ model.poolOf p held
  /-- there are finitely many values of a property below any size -/
  finite : ∀ p, ∀ K : ℝ, {a | (∃ mark ∈ marks, mark.2 p = a) ∧ |a| ≤ K}.Finite
  /-- the properties of each are in the range of its strain -/
  properties : ∀ mark ∈ marks,
    (model.rangeOf mark.1).Holds (model.strain mark.1) mark.2

variable {model} (limits : model.Limits)

/-- **The values that a property may have** in a history. -/
def Limits.values (p : Fin model.names.properties) : Set ℝ :=
  {a | ∃ mark ∈ limits.marks, mark.2 p = a}

/-- No particle is thinner than the thinnest cell. -/
theorem Limits.thinnest_le_radius (m : Fin model.names.strains) :
    limits.thinnest ≤ ((model.strain m).radius : ℚ) :=
  (limits.thinnest_le m).trans (limits.round m).1

/-- None is thicker than the thickest. -/
theorem Limits.radius_le_thickest (m : Fin model.names.strains) :
    (((model.strain m).radius : ℚ) : ℝ) ≤ |limits.thickest| :=
  ((limits.round m).2.trans (limits.le_thickest m)).trans (le_abs_self _)

/-! ### States in range -/

/-- **States in the range of the check**, within the reach of `reach`. -/
structure InRange (reach : ℝ) (state : model.State) : Prop where
  /-- the names, the waits, and the radii are in order -/
  orderly : state.IsOrderly limits.thinnest
  /-- no cell is thinner than its strain -/
  least_radius : ∀ i,
    ((model.rangeOf (state.cell i).mark.strain).leastRadius : ℝ) ≤ (state.cell i).rest.r
  /-- no cell is thicker than its strain -/
  greatest_radius : ∀ i,
    (state.cell i).rest.r ≤ ((model.rangeOf (state.cell i).mark.strain).greatestRadius : ℝ)
  /-- every cell has its length at rest where nothing pushes -/
  unpressed : model.mechanics.enabled = false → ∀ i, (state.cell i).C = 0
  /-- no level of a species is negative -/
  species_nonneg : ∀ i s, 0 ≤ (state.cell i).q s
  /-- no concentration is negative -/
  c_nonneg : ∀ k, 0 ≤ state.c k
  /-- each signal has a greatest concentration -/
  c_bounded : ∀ k, state.c k ∈ boundedFields model.device.volume
  /-- the strains and properties are among those of the history -/
  mark_mem : ∀ i, ((state.cell i).mark.strain, (state.cell i).mark.property) ∈ limits.marks
  /-- no cell reaches farther, with room for the length at which a daughter divides -/
  place_le : ∀ i, ‖(state.cell i).rest.x‖ + (state.cell i).rest.L + limits.longest ≤ reach
  /-- a length at which a cell divides that has a bound is within the reach -/
  divisionLength_le : ∀ i, (model.rangeOf (state.cell i).mark.strain).holdsLength →
    |(state.cell i).mark.divisionLength| ≤ reach
  /-- no lineage is attached farther out -/
  anchor_le : ∀ i, ‖(state.cell i).mark.anchor‖ ≤ reach
  /-- no pole has more links than it has sites -/
  links_le : ∀ i up, (state.cell i).mark.links up ≤ model.environment.adhesion.sites
  /-- the reach bounds the biomass -/
  biomass_le : state.biomass ≤ Real.pi * limits.thinnest ^ 2 * reach

variable {limits}

namespace InRange

variable {reach : ℝ} {state : model.State}

/-- A colony within a reach is within a farther one. -/
theorem mono (within : InRange limits reach state) {farther : ℝ} (le : reach ≤ farther) :
    InRange limits farther state :=
  { within with
    place_le := fun i => (within.place_le i).trans le
    divisionLength_le := fun i bounded => (within.divisionLength_le i bounded).trans le
    anchor_le := fun i => (within.anchor_le i).trans le
    biomass_le := within.biomass_le.trans (mul_le_mul_of_nonneg_left le (by positivity)) }

/-- A reach is not negative. -/
theorem reach_nonneg (within : InRange limits reach state) : 0 ≤ reach := by
  have pos : 0 < Real.pi * limits.thinnest ^ 2 := by
    have := limits.thinnest_pos
    positivity
  have mass : 0 ≤ state.biomass := (by have := limits.thinnest_pos; positivity : (0 : ℝ) ≤
    2 * Real.pi * limits.thinnest ^ 3 * state.alive.card).trans
      (within.orderly.card_le limits.thinnest_pos)
  exact nonneg_of_mul_nonneg_right (mass.trans within.biomass_le) pos

/-- **A colony whose cells keep their radii, their marks, and their counts of random events** is in
range of some reach, if its other numbers are ones that cells can have. -/
theorem of_cells (inRange : InRange limits reach state) {cell : state.alive → model.names.Cell}
    {c : Fin model.names.signals → Lp ℝ 2 model.device.volume} (t : ℝ)
    (r_eq : ∀ i, (cell i).rest.r = (state.cell i).rest.r)
    (mark_eq : ∀ i, (cell i).mark = (state.cell i).mark)
    (chances_eq : ∀ i, (cell i).chances = (state.cell i).chances)
    (pressed : ∀ i, (cell i).IsPressed) (waited_nonneg : ∀ i sort, 0 ≤ (cell i).waited sort)
    (unpressed : model.mechanics.enabled = false → ∀ i, (cell i).C = 0)
    (species_nonneg : ∀ i s, 0 ≤ (cell i).q s) (c_nonneg : ∀ k, 0 ≤ c k)
    (c_bounded : ∀ k, c k ∈ boundedFields model.device.volume) :
    ∃ far, InRange limits far ⟨t, state.alive, cell, c⟩ := by
  have pos : 0 < Real.pi * limits.thinnest ^ 2 := by
    have := limits.thinnest_pos
    positivity
  let next : model.State := ⟨t, state.alive, cell, c⟩
  let place (i : state.alive) : ℝ := ‖(cell i).rest.x‖ + (cell i).rest.L + limits.longest
  let far : ℝ := reach + ∑ i, |place i| + |next.biomass| / (Real.pi * limits.thinnest ^ 2)
  have first : 0 ≤ ∑ i, |place i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have second : 0 ≤ |next.biomass| / (Real.pi * limits.thinnest ^ 2) := by positivity
  have reach_le : reach ≤ far := by
    simp only [far]
    linarith
  have reach_nonneg := inRange.reach_nonneg
  refine ⟨far, ⟨⟨fun i => (inRange.orderly.thick i).trans_eq (r_eq i).symm, pressed, waited_nonneg,
    fun i j k rest descends => ?_⟩, fun i => ?_, fun i => ?_, unpressed, species_nonneg, c_nonneg,
    c_bounded, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i up => ?_, ?_⟩⟩
  · obtain ⟨sort, count, less, same⟩ := inRange.orderly.apart i j k rest descends
    exact ⟨sort, count, less.trans_eq (congrFun (chances_eq i) sort).symm, same⟩
  · change ((model.rangeOf (cell i).mark.strain).leastRadius : ℝ) ≤ (cell i).rest.r
    rw [mark_eq, r_eq]
    exact inRange.least_radius i
  · change (cell i).rest.r ≤ ((model.rangeOf (cell i).mark.strain).greatestRadius : ℝ)
    rw [mark_eq, r_eq]
    exact inRange.greatest_radius i
  · change ((cell i).mark.strain, (cell i).mark.property) ∈ limits.marks
    rw [mark_eq]
    exact inRange.mark_mem i
  · have := (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |place i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    change place i ≤ far
    simp only [far]
    linarith
  · change (model.rangeOf (cell i).mark.strain).holdsLength → |(cell i).mark.divisionLength| ≤ far
    rw [mark_eq]
    exact fun holds => (inRange.divisionLength_le i holds).trans reach_le
  · change ‖(cell i).mark.anchor‖ ≤ far
    rw [mark_eq]
    exact (inRange.anchor_le i).trans reach_le
  · exact (congrFun (congrArg Mark.links (mark_eq i)) up).trans_le (inRange.links_le i up)
  · have mass : next.biomass ≤ Real.pi * limits.thinnest ^ 2 *
        (|next.biomass| / (Real.pi * limits.thinnest ^ 2)) := by
      rw [mul_div_cancel₀ _ pos.ne']
      exact le_abs_self _
    refine mass.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    simp only [far]
    linarith

end InRange

variable {reach : ℝ} {now : model.Posture}

/-- A colony has at most as many cells as fit its biomass. -/
theorem InRange.card_le (within : InRange limits reach now.toState) :
    (now.alive.card : ℝ) ≤ reach / (2 * limits.thinnest) := by
  have thin := limits.thinnest_pos
  rw [le_div_iff₀ (by positivity)]
  have mass := (within.orderly.card_le thin).trans within.biomass_le
  have pos : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  linarith

/-! ### What a cell sees -/

/-- **The cells bear what pushes them**: each has the length that its compression leaves it, and the
contacts do to it what they do at the places of all. -/
structure Bears (now : model.Posture) : Prop where
  /-- a cell is as long as its compression leaves it -/
  rod_eq : ∀ i, now.rod i = (now.cell i).pressed
  /-- the forces are those of the contacts -/
  forces_eq : ∀ i, now.g i = model.pushing (fun j => (now.cell j).mark) now.rod i

/-- A load presses. -/
theorem Bears.load_nonneg {now : model.Posture} (bears : model.Bears now) (i : now.alive) :
    0 ≤ (now.g i).load := by
  rw [bears.forces_eq i]
  exact Contacts.load_on_nonneg _ _ i _

/-- **The most that the links of a cell pull with.** -/
noncomputable def mostPull (model : Model) : ℝ :=
  2 * (((model.environment.adhesion.sites : ℕ) : ℝ) * model.linkLaw.strength)

/-- It is not negative. -/
theorem mostPull_nonneg : 0 ≤ model.mostPull :=
  mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) model.linkLaw.strength_nonneg)

/-- The links of a cell in range pull with no more. -/
theorem InRange.norm_pulled_le (within : InRange limits reach now.toState) (i : now.alive)
    (x : RodPlace ℝ³) : ‖(model.pulled (now.cell i).mark x).1‖ ≤ model.mostPull :=
  LinkLaw.norm_pull_le (within.links_le i) _ x

/-- What the load on a cell leaves of its growth. -/
noncomputable def shareOf (now : model.Posture) (i : now.alive) : ℝ :=
  model.coupled.f (now.g i).load

/-- **How fast a cell grows** under its load. -/
noncomputable def growing (now : model.Posture) (i : now.alive) : ℝ :=
  (model.strainOf now i).growthRate (model.reading now i) * model.shareOf now i

/-- What a cell sees in a colony in range. -/
noncomputable def InRange.sight {reach : ℝ} {now : model.Posture}
    (within : InRange limits reach now.toState) (bears : model.Bears now) (i : now.alive) :
    Sight (model.strain (now.cell i).mark.strain) (model.rangeOf (now.cell i).mark.strain)
      (now.cell i).mark.strain limits.values where
  reading := model.reading now i
  colony := reach
  share := model.shareOf now i
  radius_eq := (congrArg Rod.r (bears.rod_eq i)).trans rfl
  pressed_le := (congrArg Rod.l (bears.rod_eq i)).trans_le (within.orderly.pressed i).l_le
  share_mem := ⟨model.coupled.f.nonneg _ (bears.load_nonneg i),
    model.coupled.f.le_one _ (bears.load_nonneg i)⟩
  unpressed none := by
    rw [pressed_rangeOf] at none
    exact ⟨congrArg Rod.l ((bears.rod_eq i).trans (Cell.pressed_eq (within.unpressed none i))),
      model.response_eq_one none _⟩
  strain_eq := rfl
  property_mem p := ⟨_, within.mark_mem i, rfl⟩
  least_property := (limits.properties _ (within.mark_mem i)).least
  greatest_property := (limits.properties _ (within.mark_mem i)).greatest
  levels_nonneg v := by
    cases v with
    | signal k =>
      refine (integral_nonneg_of_ae ?_).trans_eq (model.exchangeKernel.read_eq _ _).symm
      filter_upwards [(Lp.coeFn_nonneg _).mpr (within.c_nonneg k)] with x x_nonneg
      exact mul_nonneg (model.exchangeKernel.nonneg _ x) x_nonneg
    | species s => exact within.species_nonneg i s
    | length => exact (now.cell i).rest.l_nonneg
    | biomass => exact le_rfl
    | colony => exact within.reach_nonneg
    | count => exact abs_nonneg _
  least_radius := (within.least_radius i).trans_eq (congrArg Rod.r (bears.rod_eq i)).symm
  greatest_radius := (congrArg Rod.r (bears.rod_eq i)).trans_le (within.greatest_radius i)
  place_le j := by
    have far := within.place_le i
    have L_pos := (now.cell i).rest.L_pos
    have longest := limits.longest_nonneg
    have coordinate : |(now.rod i).x j| ≤ ‖(now.cell i).rest.x‖ := by
      rw [bears.rod_eq i]
      exact PiLp.norm_apply_le (now.cell i).rest.x j
    change |(now.rod i).x j| ≤ reach
    linarith
  divisionLength_le := within.divisionLength_le i
  anchor_le j := (PiLp.norm_apply_le _ j).trans (within.anchor_le i)

/-! ### What a sound document gives -/

/-- The strain of a cell in range is sound. -/
theorem isSound_strain (sound : model.isSound) (s : Fin model.names.strains) :
    (model.strain s).isSound (model.rangeOf s) :=
  (facts sound).strain s

/-- Nothing in a sound model runs away. -/
theorem isTame_of_isSound (sound : model.isSound) : model.isTame :=
  (facts sound).tame

/-- No two ports of a sound model touch. -/
theorem opensApart_of_isSound (sound : model.isSound) : model.opensApart :=
  (facts sound).opens

/-- Fluid gets through a device that is covered. -/
theorem hasWays_of_isCovered (covered : model.isCovered) : model.environment.device.hasWays :=
  (covers_of_isCovered covered).1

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

end Model

end MicroSimulator
