module

public import MicroSimulator.Document.Meaning.Opening /- Shape.portArea_le -/
public import MicroSimulator.Document.Meaning.Ports /- Model.fluid -/
public import MicroSimulator.Flow.Steady.Drawn /- supplies_of_sum_intake_le -/
public import MicroSimulator.Flow.Steady.Slab /- IsSteady.sum_intake_le -/

/-!
# No reservoir runs dry

`Model.isSupplied` is a computation on the speeds and pressures that the ports of a document list.
This module proves what it says: at no time do the ports draw more from a reservoir than they return
and its feed replaces, `Model.supplies`.

A port that states a speed carries no more than the check counts for it, `sign_mul_intake_le`. Where
all ports hold pressures, a slab of the chamber lies between those onto the reservoir and the
others, and what flows through it is at most what the check finds, `Model.sum_intake_fluid_le`. The
bound is that of `Device.IsSteady.sum_intake_le`, with the volume of the fluid in the slab,
`Model.volume_slab_le`, and what resists it, `Model.leastResistance_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-! ### A slab of a chamber -/

section Chamber

variable {walls : List Wall} {lattice : Lattice} {blocks : Bool} {ports : List (Port model.names)}
  (device : model.environment.device = .chamber walls (some lattice) blocks ports)
include device

/-- A point of a port lies in what the port opens. -/
theorem mem_opening {n : ℕ} {port : Port model.names} (port_eq : model.portAt n = some port)
    {x : ℝ³} (x_mem : x ∈ model.device.port n) (axis : Fin 3) :
    ((lattice.opening port axis).1 : ℝ) ≤ x axis ∧ x axis ≤ (lattice.opening port axis).2 := by
  suffices ∀ shape : Shape model.names, shape = .chamber walls (some lattice) blocks ports →
      shape.openings[n]? = some port → x ∈ shape.region.device.port n →
        x ∈ lattice.rectangle port from (this _ device port_eq x_mem).2 axis
  rintro _ rfl listed inside
  have opened : x ∈ ports[n]?.elim ∅ lattice.rectangle := Wall.port_cutAll_subset _ n inside
  rwa [show ports[n]? = some port from listed] at opened

/-- **A slab of the chamber holds no more fluid** than its length times its cross-section. -/
theorem volume_slab_le {axis : Fin 3} (axis_mem : axis ∈ ([0, 1] : List (Fin 3))) {a b : ℝ}
    (ordered : a < b) : volume.real (model.device.slab axis a b) ≤ (b - a) *
      (((lattice.top (if axis = 0 then 1 else 0) - lattice.bottom (if axis = 0 then 1 else 0)) *
        lattice.depth model.environment.device.solid : ℚ) : ℝ) := by
  suffices ∀ shape : Shape model.names, shape = .chamber walls (some lattice) blocks ports →
      volume.real (shape.region.device.Ω ∩ {x | x axis ∈ Ioo a b}) ≤ (b - a) *
        (((lattice.top (if axis = 0 then 1 else 0) - lattice.bottom (if axis = 0 then 1 else 0)) *
          lattice.depth shape.solid : ℚ) : ℝ) from this _ device
  rintro _ rfl
  set solid := (Shape.chamber walls (some lattice) blocks ports).solid
  set other : Fin 3 := if axis = 0 then 1 else 0 with other_eq
  let gap := lattice.gap solid
  let low : Fin 3 → ℝ := fun i => if i = axis then a else if i = 2 then gap.1 else lattice.low i
  let high : Fin 3 → ℝ := fun i => if i = axis then b else if i = 2 then gap.2 else lattice.high i
  have inside : (Shape.chamber walls (some lattice) blocks ports).region.device.Ω ∩
      {x | x axis ∈ Ioo a b} ⊆ boxRegion low high := by
    rintro x ⟨x_mem, within⟩ i
    have between := Lattice.mem_gap (lattice := lattice) (walls := solid) subset_rfl x_mem
    have whole : x ∈ boxRegion lattice.low lattice.high := Wall.cutAll_subset _ x_mem
    simp only [low, high]
    split_ifs with along up
    · exact along ▸ within
    · exact up ▸ between
    · exact whole i
  have depth_le : max ((gap.2 : ℝ) - gap.1) 0 ≤ ((lattice.depth solid : ℚ) : ℝ) := by
    refine max_le ?_ (Rat.cast_nonneg.mpr (lattice.depth solid).2.le)
    unfold Lattice.depth
    split_ifs with wide
    · push_cast
      exact le_rfl
    · have : (gap.2 : ℝ) ≤ gap.1 := Rat.cast_le.mpr (not_lt.mp wide)
      push_cast
      linarith
  have width : 0 < lattice.high other - lattice.low other := sub_pos.mpr (lattice.low_lt_high _)
  have size : volume.real (boxRegion low high) = (b - a) *
      ((lattice.high other - lattice.low other) * max ((gap.2 : ℝ) - gap.1) 0) := by
    rw [Measure.real, volume_boxRegion, ENNReal.toReal_prod, Fin.prod_univ_three]
    simp only [ENNReal.toReal_ofReal', low, high]
    have along : max (b - a) 0 = b - a := max_eq_left (sub_nonneg.mpr ordered.le)
    have across := max_eq_left width.le
    rcases List.mem_pair.mp axis_mem with rfl | rfl <;>
    · simp only [other_eq] at across ⊢
      simp only [Fin.isValue, ite_true, ite_false, one_ne_zero, zero_ne_one, along,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide] at across ⊢
      rw [across]
      ring
  have finite : volume (boxRegion low high) ≠ ⊤ := (isBounded_boxRegion low high).measure_lt_top.ne
  refine (measureReal_mono inside finite).trans (size.trans_le ?_)
  have wide : 0 ≤ b - a := sub_nonneg.mpr ordered.le
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left depth_le width.le) wide

end Chamber

/-! ### What pressures drive -/

/-- The check looks at pressures only where the flow does not answer the cells. -/
theorem enabled_eq_false_of_drivesAtMost {j : ℕ} {most : ℚ} (drives : model.drivesAtMost j most) :
    ¬ model.flowFeedback.enabled := by
  unfold drivesAtMost at drives
  split at drives
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at drives
    simp [drives.1.1.1.1]
  · simp at drives

/-- Ports that state the same state one pressure at each time. -/
theorem stated_eq_of_statesOne {group : Finset ℕ} (one : model.statesOne group) {n m : ℕ}
    (n_mem : n ∈ group) (m_mem : m ∈ group) {port : Port model.names}
    (port_eq : model.portAt m = some port) (listed : n ∈ model.numbers) (t : ℝ) :
    model.stated n t = port.value.value t := by
  obtain ⟨own, own_eq⟩ : ∃ own, model.portAt n = some own :=
    ⟨_, List.getElem?_eq_getElem (Finset.mem_range.mp listed)⟩
  rw [stated, own_eq, Option.elim_some,
    of_decide_eq_true one n n_mem m m_mem own own_eq port port_eq]

/-- **The ports draw no more from a reservoir than the check finds** that their pressures drive. -/
theorem sum_intake_fluid_le (opens : model.opensApart)
    (bounded : Bornology.IsBounded model.device.Ω) {j : ℕ} {most : ℚ}
    (drives : model.drivesAtMost j most) (t : ℝ) :
    ∑ n ∈ model.numbers with model.tankAt n = some j, model.device.intake n (model.fluid t) ≤
      most := by
  obtain ⟨P, holds, U, U_eq, steady⟩ := exists_isSteady_fluid opens t
  rw [← U_eq]
  unfold drivesAtMost at drives
  split at drives
  swap
  · simp at drives
  rename_i lattice _ _ device
  simp only [Bool.and_eq_true, decide_eq_true_eq] at drives
  obtain ⟨⟨⟨⟨_, none⟩, one⟩, one'⟩, n, n_mem, m, m_mem, port, port_eq, other, other_eq, axis,
    axis_mem, found⟩ := drives
  set onto := model.numbers.filter fun n => model.tankAt n = some j
  set others := model.numbers.filter fun n => model.tankAt n ≠ some j
  have P_eq (i : ℕ) : P i = model.stated i t := holds i (by simp [none])
  have within (i : ℕ) (i_mem : i ∈ onto) : P i = port.value.value t :=
    (P_eq i).trans (stated_eq_of_statesOne one i_mem n_mem port_eq (Finset.mem_filter.mp i_mem).1 t)
  have outer (i : ℕ) (listed : i ∈ model.numbers) (i_notMem : i ∉ onto) :
      P i = other.value.value t :=
    (P_eq i).trans (stated_eq_of_statesOne one' (Finset.mem_filter.mpr ⟨listed, fun same =>
      i_notMem (Finset.mem_filter.mpr ⟨listed, same⟩)⟩) m_mem other_eq listed t)
  -- the difference between the two sides is no more than the check counts
  set D : ℚ := port.value.mostAbove other.value
  have D_nonneg : 0 ≤ D := port.value.mostAbove_nonneg other.value
  have above : port.value.value t - other.value.value t ≤ (D : ℝ) :=
    port.value.value_sub_value_le other.value t
  have r_pos : 0 < model.leastResistance lattice := by
    have μ_pos := model.environment.viscosity.2
    have depth_pos := (lattice.depth model.environment.device.solid).2
    have height : 0 < lattice.top 2 - lattice.bottom 2 := by
      have := sub_pos.mpr (lattice.low_lt_high 2)
      unfold Lattice.low Lattice.high at this
      exact_mod_cast this
    unfold leastResistance
    split_ifs <;> positivity
  -- where a slab lies between the two groups no more flows than it lets through
  have through {a b : ℚ} (ordered : a < b)
      (sides : (∀ i, ∀ x ∈ model.device.port i, x axis ≤ a ∧ i ∈ onto ∨ b ≤ x axis ∧ i ∉ onto) ∨
        ∀ i, ∀ x ∈ model.device.port i, x axis ≤ a ∧ i ∉ onto ∨ b ≤ x axis ∧ i ∈ onto)
      (fits : model.throughSlab lattice axis (b - a) D ≤ most) :
      ∑ i ∈ onto, model.device.intake i (model.resistance.velocity U) ≤ most := by
    have wide : (0 : ℝ) < b - a := sub_pos.mpr (Rat.cast_lt.mpr ordered)
    have r_pos : (0 : ℝ) < model.leastResistance lattice := Rat.cast_pos.mpr r_pos
    have D_nonneg : (0 : ℝ) ≤ D := Rat.cast_nonneg.mpr D_nonneg
    refine (steady.sum_intake_le port_eq_empty (nonempty_solutes_untied opens) bounded
      (Rat.cast_lt.mpr ordered) (Finset.filter_subset _ _) sides within outer D_nonneg above r_pos
        (leastResistance_le opens device U)).trans (le_trans ?_ (Rat.cast_le.mpr fits))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (volume_slab_le device axis_mem (Rat.cast_lt.mpr ordered)) D_nonneg) (by positivity)).trans
        (le_of_eq ?_)
    unfold throughSlab
    push_cast
    field_simp
  -- a point of a port is where the check has it
  have at_port {first second : Finset ℕ} {a b : ℚ}
      (apart : model.separates lattice axis first second a b)
      (all : ∀ i ∈ model.numbers, i ∈ first ∨ i ∈ second) (i : ℕ) (x : ℝ³)
      (x_mem : x ∈ model.device.port i) : x axis ≤ a ∧ i ∈ first ∨ b ≤ x axis ∧ i ∈ second := by
    have listed : i ∈ model.numbers := by
      by_contra i_notMem
      exact (port_eq_empty i i_notMem).subset x_mem
    obtain ⟨own, own_eq⟩ : ∃ own, model.portAt i = some own :=
      ⟨_, List.getElem?_eq_getElem (Finset.mem_range.mp listed)⟩
    have opened := mem_opening device own_eq x_mem axis
    obtain ⟨_, before, beyond⟩ := of_decide_eq_true apart
    exact (all i listed).imp
      (fun mem => ⟨opened.2.trans (Rat.cast_le.mpr (before i mem own own_eq)), mem⟩)
      fun mem => ⟨(Rat.cast_le.mpr (beyond i mem own own_eq)).trans opened.1, mem⟩
  have split (i : ℕ) (listed : i ∈ model.numbers) : i ∈ onto ∨ i ∈ others := by
    simp only [onto, others, Finset.mem_filter, listed, true_and]
    exact em _
  have out {i : ℕ} (mem : i ∈ others) : i ∉ onto := fun mem' =>
    (Finset.mem_filter.mp mem).2 (Finset.mem_filter.mp mem').2
  rcases found with ⟨apart, fits⟩ | ⟨apart, fits⟩
  · exact through (of_decide_eq_true apart).1
      (.inl fun i x x_mem => (at_port apart split i x x_mem).imp_right (And.imp_right out)) fits
  · exact through (of_decide_eq_true apart).1
      (.inr fun i x x_mem => (at_port apart (fun i listed => (split i listed).symm) i x
        x_mem).imp_left (And.imp_right out)) fits

/-! ### No reservoir runs dry -/

section Sound

variable (opens : model.opensApart)
include opens

/-- What enters by a port that states a speed, times a sign, is no more than the check counts. -/
private theorem sign_mul_intake_le {sign : ℚ} {n : ℕ} (n_mem : n ∈ model.stating) (t : ℝ) :
    sign * (model.stated n t * model.device.portArea n) ≤ (model.mostThrough sign n : ℚ) := by
  obtain ⟨port, port_eq, -⟩ := mem_stating_iff.mp n_mem
  have stands : port.side.axis ≠ 2 := by
    simp only [opensApart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at opens
    exact opens.1.1.1.1.2 port (Shape.mem_ports_of_getElem? port_eq)
  have opened : model.device.portArea n ≤ model.environment.device.openArea port :=
    model.environment.device.portArea_le port_eq stands
  rw [stated, mostThrough, port_eq, Option.elim_some, Option.elim_some, ← mul_assoc, Rat.cast_mul]
  exact mul_le_mul (port.value.sign_mul_value_le sign t) opened ENNReal.toReal_nonneg
    (Rat.cast_nonneg.mpr (port.value.most_nonneg sign))

/-- **No reservoir runs dry** in a flow that keeps to the speeds of the ports, and that the
ports alone drive where the cells do not. -/
theorem supplies (bounded : Bornology.IsBounded model.device.Ω) (supplied : model.isSupplied)
    {u : model.device.Flow} {t : ℝ} (keeps : ∀ n ∈ model.stating,
      model.device.intake n u = model.stated n t * model.device.portArea n)
    (alone : ¬ model.flowFeedback.enabled → u = model.fluid t) :
    model.device.Supplies u.1 := by
  refine Device.supplies_of_sum_intake_le port_eq_empty (nonempty_solutes_untied opens)
    (areApart opens) fun j j_mem => ?_
  obtain ⟨m, onto, -⟩ := mouth_mem j_mem
  have m_mem : m ∈ model.numbers := by
    by_contra m_notMem
    simp [tankAt, portAt_eq_none m_notMem] at onto
  rw [size_mul_renewal, Finset.filter_congr fun n _ => (behind_eq_iff (n := n)).trans
    (and_iff_left j_mem)]
  rcases of_decide_eq_true supplied m m_mem j onto with ⟨most, most_eq, most_le⟩ | drives
  swap
  · rw [alone (enabled_eq_false_of_drivesAtMost drives)]
    exact_mod_cast sum_intake_fluid_le opens bounded drives t
  have most_le : (most : ℝ) ≤ model.feedFlowOf j := by exact_mod_cast most_le
  refine le_trans ?_ most_le
  have all := Device.sum_intake port_eq_empty (nonempty_solutes_untied opens) bounded u
  rw [← Finset.sum_filter_add_sum_filter_not _ fun n => model.tankAt n = some j] at all
  unfold mostDrawn at most_eq
  dsimp only at most_eq
  split_ifs at most_eq with onto_states others_state
  · obtain rfl := Option.some.inj most_eq
    push_cast
    refine Finset.sum_le_sum fun n n_mem => ?_
    rw [keeps n (onto_states n_mem)]
    simpa using sign_mul_intake_le opens (sign := 1) (onto_states n_mem) t
  · obtain rfl := Option.some.inj most_eq
    rw [eq_neg_of_add_eq_zero_left all, ← Finset.sum_neg_distrib]
    push_cast
    refine Finset.sum_le_sum fun n n_mem => ?_
    rw [keeps n (others_state n_mem)]
    simpa using sign_mul_intake_le opens (sign := -1) (others_state n_mem) t
  · simp at most_eq

end Sound

end MicroSimulator.Model
