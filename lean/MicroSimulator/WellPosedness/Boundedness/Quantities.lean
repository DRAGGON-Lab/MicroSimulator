module

public import MicroSimulator.Cells.TentBound /- exists_tent_le, read_le -/
public import MicroSimulator.Device.Box /- the region of a box -/
public import MicroSimulator.Transport.Signals.Level /- above -/
public import MicroSimulator.WellPosedness.Equations.InRange /- InRange, sight -/

/-!
# The quantities of a colony

A colony has a few numbers that say how large everything in it is, `Model.quantities`: the amount of
each signal in the device, the greatest level of each species, the greatest length of a cell, the
biomass of all cells, and a number `reach` that no cell lies beyond and that bounds the biomass as
well. For each property it has the most that a cell holds of the pool of that property.

Ports carry signals into a device, so the plain amount of a signal grows with what flows. Its
quantity counts every place where it stands lower than the highest level of its ports as if it stood
there, `∫ max(c, M)`. What enters through a port never raises that number, and the plain amount is
at most as large.

At every instant these numbers are produced no faster than `Model.production` says. A cell reads no
more of a signal than a multiple of its amount, so its rates are at most multiples of monomials of
the quantities.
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

variable {model : Model} (limits : model.Limits)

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

variable {limits}

/-! ### The quantities -/

/-- **The quantities of a colony** with a reach. -/
noncomputable def quantities (state : model.State) (reach : ℝ) : model.names.Quantity → ℝ
  | .signal k => model.device.above (model.highest k) (state.c k)
  | .species s => ‖fun i => (state.cell i).q s‖
  | .length => ‖fun i => (state.cell i).rest.L‖
  | .biomass => state.biomass
  | .colony => reach
  | .count p => ‖fun i => (model.poolOf p (state.cell i).mark.property : ℝ)‖

/-- No quantity is negative. -/
theorem InRange.quantities_nonneg {reach : ℝ} {state : model.State}
    (within : InRange limits reach state) : 0 ≤ quantities state reach := by
  intro v
  cases v with
  | signal k => exact integral_nonneg fun x => (highest_nonneg k).trans (le_max_right _ _)
  | species | length | count => exact norm_nonneg _
  | biomass => exact Finset.sum_nonneg fun i _ => (state.cell i).rest.B_pos.le
  | colony => exact within.reach_nonneg

/-- **The quantities as one cell sees them**: its own counts, and all else of the colony. -/
noncomputable def quantitiesOf (state : model.State) (reach : ℝ) (i : state.alive) :
    model.names.Quantity → ℝ
  | .count p => model.poolOf p (state.cell i).mark.property
  | v => quantities state reach v

/-- A cell sees no more than the colony has. -/
theorem quantitiesOf_le (state : model.State) (reach : ℝ) (i : state.alive)
    (v : model.names.Quantity) : quantitiesOf state reach i v ≤ quantities state reach v := by
  cases v with
  | count p => exact (le_abs_self _).trans (norm_le_pi_norm
      (fun i => (model.poolOf p (state.cell i).mark.property : ℝ)) i)
  | signal | species | length | biomass | colony => exact le_rfl

/-- Nothing that a cell sees is negative. -/
theorem InRange.quantitiesOf_nonneg {reach : ℝ} {state : model.State}
    (within : InRange limits reach state) (i : state.alive) : 0 ≤ quantitiesOf state reach i := by
  intro v
  cases v with
  | count p => exact Nat.cast_nonneg _
  | signal k => exact within.quantities_nonneg (.signal k)
  | species s => exact within.quantities_nonneg (.species s)
  | length => exact within.quantities_nonneg .length
  | biomass => exact within.quantities_nonneg .biomass
  | colony => exact within.quantities_nonneg .colony

/-- A device that carries signals is bounded. -/
theorem isBounded_device (sound : model.isSound) (k : Fin model.names.signals) :
    Bornology.IsBounded model.device.Ω := by
  have some_signal : model.names.signals ≠ 0 := fun none => (none ▸ k).elim0
  have region := (facts sound).region
  unfold hasRegion at region
  change Bornology.IsBounded model.environment.device.region.device.Ω
  cases shape : model.environment.device with
  | substrate => simp [shape, some_signal] at region
  | layout => simp [shape] at region
  | dish => exact isBounded_dishRegion
  | chamber walls lattice blocks ports =>
    cases lattice with
    | none => simp [shape, some_signal] at region
    | some lattice =>
      exact (isBounded_boxRegion lattice.low lattice.high).subset (Wall.cutAll_subset _)

/-- **A cell reads at most a multiple of the amount** of a signal, the same for all cells. -/
theorem exists_read_le (sound : model.isSound) (limits : model.Limits) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ rod : Rod, limits.thinnest ≤ rod.r → rod.r ≤ limits.thickest →
      ∀ k (c : Fin model.names.signals → Lp ℝ 2 model.device.volume), 0 ≤ c k →
        model.exchangeKernel.read rod (c k) ≤ W * model.device.above (model.highest k) (c k) := by
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · exact ⟨1, le_rfl, fun _ _ _ k => none.elim k⟩
  have bounded := isBounded_device sound k₀
  obtain ⟨W, W_nonneg, weight_le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem
    (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos)
    _ (norm_zero_le_tent fun rod => mul_pos (by norm_num) rod.r_pos)
    (greatest := 5 / 2 * limits.thickest) (mul_pos (by norm_num : (0 : ℝ) < 5 / 2)
      limits.thinnest_pos)
  refine ⟨max 1 W, le_max_left _ _, fun rod thin thick k c c_nonneg => ?_⟩
  have : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  have nonneg := (Lp.coeFn_nonneg _).mpr c_nonneg
  refine (model.exchangeKernel.read_le (weight_le rod (by linarith) (by linarith)) nonneg
    ((Lp.memLp (c k)).integrable one_le_two)).trans ?_
  exact mul_le_mul (le_max_right _ _) (Device.integral_le_above _ _)
    (integral_nonneg_of_ae nonneg) (zero_le_one.trans (le_max_left _ _))

/-- **What a cell reads is at most a multiple of the quantity.** -/
theorem InRange.levels_le {reach W : ℝ} {now : model.Posture}
    (within : InRange limits reach now.toState) (bears : model.Bears now) (one_le : 1 ≤ W)
    (read_le : ∀ rod : Rod, limits.thinnest ≤ rod.r → rod.r ≤ limits.thickest →
      ∀ k (c : Fin model.names.signals → Lp ℝ 2 model.device.volume), 0 ≤ c k →
        model.exchangeKernel.read rod (c k) ≤ W * model.device.above (model.highest k) (c k))
    (i : now.alive) (v : model.names.Quantity) :
    levels (within.sight bears i).reading (within.sight bears i).colony v ≤
      W * quantitiesOf now.toState reach i v := by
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
  | biomass =>
    exact mul_nonneg (zero_le_one.trans one_le) (within.quantities_nonneg .biomass)
  | colony => exact grow within.reach_nonneg
  | count p =>
    exact (abs_le_poolOf limits.pooled p _).trans (grow (Nat.cast_nonneg _))

end Model

end MicroSimulator
