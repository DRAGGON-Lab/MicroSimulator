module

public import MicroSimulator.Cells.TentBound /- exists_tent_le, read_le -/
public import MicroSimulator.Device.Box /- the region of a box -/
public import MicroSimulator.WellPosedness.Boundedness.Count /- IsOrderly -/
public import MicroSimulator.WellPosedness.Equations.Rates /- Sight, exists_growthRate_le -/

/-!
# The census of a colony

A colony has a few numbers that say how large everything in it is, `Model.census`: the amount of
each signal in the device, the greatest level of each species, the greatest length of a cell, and a
number `reach` that no cell lies beyond and that bounds the biomass. For each property it has the
most that a cell holds of the pool of that property.

Ports carry signals into a device, so the plain amount of a signal grows with what flows. The census
counts every place where a signal stands lower than the highest level of its ports as if it stood
there, `∫ max(c, M)`. What enters through a port never raises that number, and the plain amount is
at most as large.

At every instant these numbers are produced no faster than `Model.production` says. A cell reads no
more of a signal than a multiple of its amount, so its rates are at most multiples of monomials of
the census. `Model.InRange` says what a state must meet for this, and `Limits` holds the numbers
that do not change in a history.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator

open Document Monomial

/-! ### Monomials times a quantity -/

/-- A list that hides no more than another. -/
theorem Monomial.Within.of_subset {κ ξ π : Type*} {list list' : List (Monomial κ ξ π)}
    {q : Document.Quantity κ ξ π → ℝ} {K : ℝ} (within : Within list' q K) (subset : list ⊆ list') :
    Within list q K :=
  fun t t_mem => within t (subset t_mem)

/-- A sum of monomials is at most that of a longer list, up to a multiple. -/
theorem Monomial.exists_total_le_of_subset {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π]
    {list list' : List (Monomial κ ξ π)} (subset : list ⊆ list') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, 0 ≤ q → total list q ≤ C * total list' q := by
  refine ⟨list.length, by positivity, fun q q_nonneg => ?_⟩
  have := List.sum_le_length_nsmul (list.map fun t => t.value q) (total list' q)
    (by simpa using fun t t_mem => value_le_total q_nonneg (subset t_mem))
  simpa [total, nsmul_eq_mul] using this

/-- **A sum of monomials times a quantity** is at most a multiple of the sum of the products. -/
theorem Monomial.exists_total_mul_le {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π]
    [DecidableEq κ] [DecidableEq ξ] [DecidableEq π] (list : List (Monomial κ ξ π))
    (v : Document.Quantity κ ξ π) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, 0 ≤ q → Within (list.map (· + of v)) q K →
      total list q * q v ≤ C * total (list.map (· + of v)) q := by
  induction list with
  | nil => exact ⟨0, le_rfl, fun q _ _ => by simp [total]⟩
  | cons t list step =>
    obtain ⟨C, C_nonneg, rest⟩ := step
    obtain ⟨D, D_nonneg, one⟩ := value_mul_le (s := t) (t := of v) K
    refine ⟨D + C, add_nonneg D_nonneg C_nonneg, fun q q_nonneg within => ?_⟩
    have first := one q q_nonneg (within _ List.mem_cons_self)
    rw [value_of] at first
    have others := rest q q_nonneg (within.of_subset fun _ => List.mem_cons_of_mem _)
    have t_nonneg := value_nonneg (t := t + of v) q_nonneg
    have rest_nonneg := total_nonneg (list := list.map (· + of v)) q_nonneg
    simp only [total, List.map_cons, List.sum_cons] at others rest_nonneg ⊢
    nlinarith [mul_nonneg D_nonneg rest_nonneg, mul_nonneg C_nonneg t_nonneg]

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

/-- **How far a colony may reach for the biomass that it sheds**, per unit of it: far enough for its
biomass and for the place of each particle, which has a biomass of at least `2πr₀³`. -/
noncomputable def Limits.reachPer : ℝ :=
  (Real.pi * limits.thinnest ^ 2)⁻¹ +
    5 * |limits.thickest| * (2 * Real.pi * limits.thinnest ^ 3)⁻¹

/-- It is not negative. -/
theorem Limits.reachPer_nonneg : 0 ≤ limits.reachPer := by
  have := limits.thinnest_pos
  unfold reachPer
  positivity

/-- It is far enough for its biomass. -/
theorem Limits.one_le_reachPer : 1 ≤ Real.pi * limits.thinnest ^ 2 * limits.reachPer := by
  have thin := limits.thinnest_pos
  unfold reachPer
  rw [mul_add, mul_inv_cancel₀ (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

/-- **The reach of a colony after an event**, which is that before it unless a cell sheds. -/
noncomputable def reachAfter (reach : ℝ) (before after : model.State) : ℝ :=
  reach + limits.reachPer * max (after.biomass - before.biomass) 0

/-- An event takes no reach away. -/
theorem le_reachAfter (reach : ℝ) (before after : model.State) :
    reach ≤ reachAfter limits reach before after :=
  le_add_of_nonneg_right (mul_nonneg limits.reachPer_nonneg (le_max_right _ _))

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
  /-- the strains and properties are among those of the history -/
  mark_mem : ∀ i, ((state.cell i).mark.strain, (state.cell i).mark.property) ∈ limits.marks
  /-- no cell reaches farther, with room for the length at which a daughter divides -/
  place_le : ∀ i, ‖(state.cell i).rest.x‖ + (state.cell i).rest.L + limits.longest ≤ reach
  /-- a length at which a cell divides that has a bound is within the reach -/
  divisionLength_le : ∀ i, (model.rangeOf (state.cell i).mark.strain).holdsLength →
    |(state.cell i).mark.divisionLength| ≤ reach
  /-- no lineage is attached farther out -/
  anchor_le : ∀ i, ‖(state.cell i).mark.anchor‖ ≤ reach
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

end InRange

/-! ### The census -/

/-- **The census of a colony** with a reach. -/
noncomputable def census (state : model.State) (reach : ℝ) : model.names.Quantity → ℝ
  | .signal k => model.device.above (model.highest k) (state.c k)
  | .species s => ‖fun i => (state.cell i).q s‖
  | .length => ‖fun i => (state.cell i).rest.L‖
  | .colony => reach
  | .count p => ‖fun i => (model.poolOf p (state.cell i).mark.property : ℝ)‖

/-- Nothing in a census is negative. -/
theorem InRange.census_nonneg {reach : ℝ} {state : model.State}
    (within : InRange limits reach state) : 0 ≤ census state reach := by
  intro v
  cases v with
  | signal k => exact integral_nonneg fun x => (highest_nonneg k).trans (le_max_right _ _)
  | species | length | count => exact norm_nonneg _
  | colony => exact within.reach_nonneg

/-- A box has finite volume. -/
theorem isFiniteMeasure_boxRegion (a b : Fin 3 → ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ³).restrict (boxRegion a b)) :=
  ⟨by simpa using (isBounded_boxRegion a b).measure_lt_top⟩

/-- A device that carries signals is bounded. -/
theorem isBounded_device (covered : model.coversDevice) (k : Fin model.names.signals) :
    Bornology.IsBounded model.device.Ω := by
  have some_signal : model.names.signals ≠ 0 := fun none => (none ▸ k).elim0
  unfold coversDevice at covered
  unfold device
  cases shape : model.environment.device with
  | substrate => simp [shape, some_signal] at covered
  | layout => simp [shape] at covered
  | dish => exact isBounded_dishRegion
  | chamber walls lattice blocks ports =>
    cases lattice with
    | none => simp [shape, some_signal] at covered
    | some lattice =>
      simp only [Shape.region, Lattice.region, Device.box]
      exact isBounded_boxRegion _ _

/-- **A cell reads at most a multiple of the amount** of a signal, the same for all cells. -/
theorem exists_read_le (covered : model.coversDevice) (limits : model.Limits) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ rod : Rod, limits.thinnest ≤ rod.r → rod.r ≤ limits.thickest →
      ∀ k (c : Fin model.names.signals → Lp ℝ 2 model.device.volume), 0 ≤ c k →
        model.exchangeKernel.read rod (c k) ≤ W * model.device.above (model.highest k) (c k) := by
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · exact ⟨1, le_rfl, fun _ _ _ k => none.elim k⟩
  have bounded := isBounded_device covered k₀
  obtain ⟨W, W_nonneg, weight_le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.nearest model.environment.device.region.nearest_mem
    (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos)
    (greatest := 5 / 2 * limits.thickest) (mul_pos (by norm_num : (0 : ℝ) < 5 / 2)
      limits.thinnest_pos)
  refine ⟨max 1 W, le_max_left _ _, fun rod thin thick k c c_nonneg => ?_⟩
  have : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  have nonneg := (Lp.coeFn_nonneg _).mpr c_nonneg
  refine (model.exchangeKernel.read_le (weight_le rod (by linarith) (by linarith)) nonneg
    ((Lp.memLp (c k)).integrable one_le_two)).trans ?_
  exact mul_le_mul (le_max_right _ _) (Device.integral_le_above _ _)
    (integral_nonneg_of_ae nonneg) (zero_le_one.trans (le_max_left _ _))

/-- **The cells bear what pushes them**: each has the length that its compression leaves it, and the
contacts do to it what they do at the places of all. -/
structure Bears (now : model.Posture) : Prop where
  /-- a cell is as long as its compression leaves it -/
  rod_eq : ∀ i, now.rod i = (now.cell i).pressed
  /-- the forces are those of the contacts -/
  forces_eq : ∀ i, now.g i = model.contacts.on (fun j => (now.cell j).mark.strain)
    (fun j => (now.rod j).place) i

/-- A load presses. -/
theorem Bears.load_nonneg {now : model.Posture} (bears : model.Bears now) (i : now.alive) :
    0 ≤ (now.g i).load := by
  rw [bears.forces_eq i]
  exact Contacts.load_on_nonneg _ _ i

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
      refine integral_nonneg_of_ae ?_
      filter_upwards [(Lp.coeFn_nonneg _).mpr (within.c_nonneg k)] with x x_nonneg
      exact mul_nonneg (model.exchangeKernel.nonneg _ x) x_nonneg
    | species s => exact within.species_nonneg i s
    | length => exact (now.cell i).rest.l_nonneg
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

/-- **What a cell reads is at most a multiple of the census.** -/
theorem InRange.levels_le {reach W : ℝ} {now : model.Posture}
    (within : InRange limits reach now.toState) (bears : model.Bears now) (one_le : 1 ≤ W)
    (read_le : ∀ rod : Rod, limits.thinnest ≤ rod.r → rod.r ≤ limits.thickest →
      ∀ k (c : Fin model.names.signals → Lp ℝ 2 model.device.volume), 0 ≤ c k →
        model.exchangeKernel.read rod (c k) ≤ W * model.device.above (model.highest k) (c k))
    (i : now.alive) (v : model.names.Quantity) :
    levels (within.sight bears i).reading (within.sight bears i).colony v ≤
      W * census now.toState reach v := by
  have grow {a : ℝ} (a_nonneg : 0 ≤ a) : a ≤ W * a := le_mul_of_one_le_left a_nonneg one_le
  cases v with
  | signal k =>
    have r_eq := congrArg Rod.r (bears.rod_eq i)
    exact read_le (now.rod i) ((within.orderly.thick i).trans_eq r_eq.symm)
      (r_eq.trans_le ((within.greatest_radius i).trans (limits.le_thickest _))) k now.c
      (within.c_nonneg k)
  | species s =>
    exact ((le_abs_self _).trans (norm_le_pi_norm (fun i => (now.cell i).q s) i)).trans
      (grow (norm_nonneg _))
  | length =>
    refine le_trans ?_ (grow (norm_nonneg _))
    refine le_trans ?_ ((le_abs_self _).trans
      (norm_le_pi_norm (fun i => (now.cell i).rest.L) i))
    change (now.cell i).rest.l ≤ (now.cell i).rest.l + 2 * (now.cell i).rest.r
    linarith [(now.cell i).rest.r_pos]
  | colony => exact grow within.reach_nonneg
  | count p =>
    exact ((abs_le_poolOf limits.pooled p _).trans ((le_abs_self _).trans (norm_le_pi_norm
      (fun i => (model.poolOf p (now.cell i).mark.property : ℝ)) i))).trans (grow (norm_nonneg _))

end Model

end MicroSimulator
