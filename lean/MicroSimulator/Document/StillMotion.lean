module

public import MicroSimulator.Coupling.MovingCourse /- IsCourse -/
public import MicroSimulator.Document.Evolution /- rod_eq, x_eq -/
public import MicroSimulator.Document.Still /- Model.still -/

/-!
# Solutions of a document are courses

`CoupledModel.IsSolution` demands of a motion each law of the coupled model, and `IsCourse` demands
of numbers and signals the laws of a colony whose cells stay. For a covered document the two are the
same. Nothing pushes a cell, so its place and its axis stay, no event is random, and the fluid is
still. What is left of a cell are its numbers, `Model.numbersOf`, and the cell that has them is the
cell itself, `Model.cellOf_numbersOf`.

`Model.isSolution_motionOf` makes a solution of numbers and signals that obey the laws, and
`Model.numbers_isSolution` finds the laws of the numbers in a solution. For the signals,
`Model.transport_eq` shows that the law of transport is the weak equation of a signal that the cells
change at the rate of `MovingColony.signalRate`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

/-! ### Numbers and cells -/

/-- **The numbers of given cells.** -/
noncomputable def numbersOf
    (cell : start.alive → Cell (Fin model.names.species) (Mark model.names)) : Number start → ℝ :=
  fun j => j.2.elim (cell j.1).rest.l fun q => (cell j.1).q q * (cell j.1).rest.B

/-- **A cell that differs from the start only in its numbers is the one that has them.** -/
theorem cellOf_numbersOf {cell : start.alive → Cell (Fin model.names.species) (Mark model.names)}
    {i : start.alive} (x_eq : (cell i).rest.x = (start.cell i).rest.x)
    (p_eq : (cell i).rest.p = (start.cell i).rest.p)
    (r_eq : (cell i).rest.r = (start.cell i).rest.r) (C_eq : (cell i).C = (start.cell i).C)
    (mark : (cell i).mark = (start.cell i).mark)
    (events : (cell i).events = (start.cell i).events)
    (waited : (cell i).waited = (start.cell i).waited) (q_nonneg : ∀ q, 0 ≤ (cell i).q q) :
    cellOf (numbersOf cell) i = cell i := by
  have rest : rodOf i (cell i).rest.l = (cell i).rest := by
    have l_nonneg := (cell i).rest.l_nonneg
    unfold rodOf
    generalize (cell i).rest = rod at *
    obtain ⟨x, p, l, r, _, _, _⟩ := rod
    simp only at x_eq p_eq r_eq l_nonneg
    subst x_eq p_eq r_eq
    simp only [max_eq_left l_nonneg]
  have B_pos := (cell i).rest.B_pos
  have q_eq : (fun q => max (numbersOf cell (i, some q)) 0 /
      (rodOf i (numbersOf cell (i, none))).B) = (cell i).q := by
    funext q
    change max ((cell i).q q * (cell i).rest.B) 0 / (rodOf i (cell i).rest.l).B = _
    rw [rest, max_eq_left (mul_nonneg (q_nonneg q) B_pos.le), mul_div_cancel_right₀ _ B_pos.ne']
  unfold cellOf
  rw [q_eq]
  change { start.cell i with rest := rodOf i (cell i).rest.l, q := (cell i).q } = cell i
  rw [rest]
  generalize cell i = this at *
  obtain ⟨_, _, _, _, _, _⟩ := this
  simp only at C_eq mark events waited
  subst C_eq mark events waited
  rfl

/-- The cell that has numbers that are not negative has these numbers. -/
theorem numbersOf_cellOf {z : Number start → ℝ} (z_nonneg : 0 ≤ z) : numbersOf (cellOf z) = z := by
  funext j
  obtain ⟨i, _ | q⟩ := j
  · exact max_eq_left (z_nonneg (i, none))
  · change max (z (i, some q)) 0 / (cellOf z i).rest.B * (cellOf z i).rest.B = _
    rw [div_mul_cancel₀ _ (cellOf z i).rest.B_pos.ne']
    exact max_eq_left (z_nonneg (i, some q))

/-! ### What is read along a motion -/

/-- **Motions** of the cells of a state of a document. -/
abbrev MotionFrom (start : model.State) :=
  Motion model.device (Fin model.names.signals) (Fin model.names.species) (Mark model.names)
    start.alive

variable {T t : ℝ} {motion : MotionFrom start}

/-- **The motion has the cells that have the numbers, and the cells sense the numbers and what they
read of the signals**, at a time at which nothing loads them. -/
structure Senses (motion : MotionFrom start) (t : ℝ) (s : Sensed start) : Prop where
  /-- the cells are those that have the numbers -/
  cell_eq : motion.cell t = cellOf s.2
  /-- nothing loads them -/
  rod_eq : ∀ i, motion.rod t i = (motion.cell t i).rest
  /-- they read the signals -/
  read_eq : ∀ i k, model.exchangeKernel.read (start.cell i).rest (motion.c t k).fst = s.1 i k
  /-- what they read is not negative -/
  read_nonneg : ∀ i k, 0 ≤ s.1 i k

namespace Senses

variable {s : Sensed start} (senses : Senses motion t s)
include senses

/-- The reading is that of the document, but for the time, which no rule reads. -/
theorem readingOf_eq (i : start.alive) :
    readingOf s i = { model.reading (motion.posture start.t t) i with t := start.t } := by
  have c_eq (k : Fin model.names.signals) : max (s.1 i k) 0 =
      model.exchangeKernel.read (motion.rod t i) (motion.c t k).fst := by
    rw [max_eq_left (senses.read_nonneg i k), ← senses.read_eq i k, senses.rod_eq i,
      congrFun senses.cell_eq i]
    rfl
  have cell_eq : cellOf s.2 i = motion.cell t i := (congrFun senses.cell_eq i).symm
  unfold readingOf
  simp only [c_eq, cell_eq, ← senses.rod_eq i]
  rfl

/-- The strain of a cell is that of the start. -/
theorem strain_eq (i : start.alive) :
    model.strain (motion.cell t i).mark.strain = strainAt i := by
  rw [congrFun senses.cell_eq i]
  rfl

/-- The cell grows as the coupled model has it. -/
theorem growth_eq (i : start.alive) :
    model.coupled.rules.growth (model.coupled.reading (motion.instant start.t t) i) =
      growthOf s i := by
  unfold growthOf
  rw [senses.readingOf_eq i, ← senses.strain_eq i]
  rfl

/-- The cell gains biomass so. -/
theorem gain_eq (i : start.alive) : model.coupled.gain (motion.instant start.t t) i =
    growthOf s i * (cellOf s.2 i).rest.B := by
  have same : model.coupled.elongation (motion.instant start.t t) i =
      growthOf s i * (motion.cell t i).rest.L := by
    unfold CoupledModel.elongation
    rw [senses.growth_eq i]
    exact mul_one _
  unfold CoupledModel.gain
  rw [same, ← congrFun senses.cell_eq i]
  change Real.pi * (motion.cell t i).rest.r ^ 2 * _ = _
  unfold Rod.B Rod.L
  ring

/-- It lengthens so. -/
theorem elongation_eq (i : start.alive) : model.coupled.elongation (motion.instant start.t t) i =
    changeOf s (i, none) := by
  unfold CoupledModel.elongation
  rw [senses.growth_eq i]
  change growthOf s i * (motion.cell t i).rest.L * 1 = growthOf s i * (cellOf s.2 i).rest.L
  rw [mul_one, congrFun senses.cell_eq i]

/-- The rate of a rule is so. -/
theorem rate_eq (i : start.alive) (rule : Strain model.names → Option (Rule model.names)) :
    (model.strain (motion.cell t i).mark.strain).valueOf
      (model.coupled.reading (motion.instant start.t t) i)
      (model.coupled.gain (motion.instant start.t t) i)
      (rule (model.strain (motion.cell t i).mark.strain)) = rateOf s i (rule (strainAt i)) := by
  unfold rateOf
  rw [senses.gain_eq i, senses.readingOf_eq i, senses.strain_eq i]
  rfl

/-- Its chemistry is so. -/
theorem expression_eq (i : start.alive) (q : Fin model.names.species) :
    model.coupled.rules.expression (model.coupled.reading (motion.instant start.t t) i)
      (model.coupled.gain (motion.instant start.t t) i) q * (motion.cell t i).rest.B =
      changeOf s (i, some q) := by
  refine congrArg₂ (· * ·) (senses.rate_eq i fun strain => strain.expression q) ?_
  rw [congrFun senses.cell_eq i]

/-- It gives so. -/
theorem exchange_eq (i : start.alive) (k : Fin model.names.signals) :
    model.coupled.exchange (motion.instant start.t t) i k = givesOf s i k :=
  senses.rate_eq i fun strain => strain.exchange k

/-- It breaks down so. -/
theorem degradation_eq (i : start.alive) (k : Fin model.names.signals) :
    model.coupled.rules.degradation (model.coupled.reading (motion.instant start.t t) i) k *
      (motion.cell t i).rest.B = breaksOf s i k := by
  unfold breaksOf
  rw [senses.readingOf_eq i, ← senses.strain_eq i, ← congrFun senses.cell_eq i]
  rfl

end Senses

/-! ### Numbers and signals make a motion -/

/-- **The motion of cells that stay**, with the signals `p` and the numbers `z`. -/
noncomputable def motionOf (p : ℝ → Fin model.names.signals → model.device.SoluteField)
    (z : ℝ → Number start → ℝ) : MotionFrom start where
  cell t := cellOf (z t)
  rod t i := (cellOf (z t) i).rest
  g _ _ := ⟨0, 0, 0, 0⟩
  u _ := 0
  c := p

variable {p : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
  {ρ : ℝ → start.alive → Fin model.names.signals → ℝ}

/-- The cells of such a motion sense what they are to sense. -/
theorem senses_motionOf
    (read_eq : ∀ i k, model.exchangeKernel.read (start.cell i).rest (p t k).fst = ρ t i k)
    (read_nonneg : ∀ i k, 0 ≤ ρ t i k) : Senses (motionOf p z) t (ρ t, z t) :=
  ⟨rfl, fun _ => rfl, read_eq, read_nonneg⟩

/-- **Numbers and signals that obey the laws make a solution.** -/
theorem isSolution_motionOf (T_nonneg : 0 ≤ T) (unpressed : ∀ i, (start.cell i).C = 0)
    (q_nonneg : ∀ i q, 0 ≤ (start.cell i).q q)
    (read_eq : ∀ t ∈ Icc 0 T, ∀ i k,
      model.exchangeKernel.read (start.cell i).rest (p t k).fst = ρ t i k)
    (read_nonneg : ∀ t ∈ Icc 0 T, ∀ i k, 0 ≤ ρ t i k)
    (z_start : z 0 = numbersOf start.cell) (z_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (numbers : ∀ j, Integrates T (fun t => z t j) fun t => changeOf (ρ t, z t) j)
    (c_start : ∀ k, (p 0 k).fst = start.c k)
    (square_integrable : ∀ k, MemLp (fun t => p t k) 2 (volume.restrict (Icc 0 T)))
    (c_mem : ∀ k, ∀ᵐ t, t ∈ Icc 0 T → p t k ∈ model.device.solutes nofun)
    (c_nonneg : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ (p t k).fst)
    (transports : ∀ k φ, model.device.IsTestSolute 0 φ →
      Integrates T (fun t => ∫ x in model.device.Ω, (p t k).fst x * φ x)
        fun t => model.coupled.transport ((motionOf p z).instant start.t t) k φ) :
    model.coupled.IsSolution T start (motionOf p z) where
  cell_start := by
    funext i
    change cellOf (z 0) i = _
    rw [z_start]
    exact cellOf_numbersOf rfl rfl rfl rfl rfl rfl rfl (q_nonneg i)
  c_start := c_start
  mark _ _ _ := rfl
  events _ _ _ := rfl
  radius _ _ _ := rfl
  rod_x _ _ _ := rfl
  rod_p _ _ _ := rfl
  rod_r _ _ _ := rfl
  rod_l t _ i := by
    change (cellOf (z t) i).rest.l = (cellOf (z t) i).rest.l - (start.cell i).C
    rw [unpressed i, sub_zero]
  C_nonneg _ _ i := (unpressed i).ge
  contact _ _ _ := rfl
  flow := .of_forall fun _ _ => rfl
  moves i := by
    have still : (fun t => model.coupled.velocity ((motionOf p z).instant start.t t) i) =
        fun _ => 0 := funext fun _ => ite_eq_left trivial
    rw [still]
    exact integrates_const T (start.cell i).rest.x
  turns i := by
    have still : (fun t => model.coupled.turning ((motionOf p z).instant start.t t) i) =
        fun _ => 0 := funext fun _ => ite_eq_left trivial
    rw [still]
    exact integrates_const T (start.cell i).rest.p
  elongates i := by
    refine (numbers (i, none)).congr_ae T_nonneg (fun t t_mem => ?_) (.of_forall fun t t_mem => ?_)
    · exact (max_eq_left (z_nonneg t t_mem (i, none))).symm
    · exact ((senses_motionOf (z := z) (read_eq t t_mem) (read_nonneg t t_mem)).elongation_eq
        i).symm
  yields i := by
    have still : (fun t => model.coupled.yielding ((motionOf p z).instant start.t t) i) =
        fun _ => 0 := by
      funext t
      change ((cellOf (z t) i).rest.l * 0 / _ - (start.cell i).C) / _ = 0
      rw [unpressed i, mul_zero, zero_div, sub_zero, zero_div]
    rw [still]
    exact integrates_const T (start.cell i).C
  expresses i q := by
    refine (numbers (i, some q)).congr_ae T_nonneg (fun t t_mem => ?_)
      (.of_forall fun t t_mem => ?_)
    · exact (congrFun (numbersOf_cellOf (z_nonneg t t_mem)) (i, some q)).symm
    · exact ((senses_motionOf (z := z) (read_eq t t_mem) (read_nonneg t t_mem)).expression_eq
        i q).symm
  species_nonneg t _ i q := div_nonneg (le_max_right _ _) (cellOf (z t) i).rest.B_pos.le
  waits i := integrates_const T (start.cell i).waited
  square_integrable := square_integrable
  c_mem := c_mem
  c_nonneg := c_nonneg
  transports := transports

/-! ### A solution has numbers -/

section Solution

variable (solves : model.coupled.IsSolution T start motion)
include solves

/-- The axis of a cell stays as it is. -/
theorem p_eq (t_mem : t ∈ Icc 0 T) (i : start.alive) :
    (motion.cell t i).rest.p = (start.cell i).rest.p := by
  have still : ∀ s, model.coupled.turning (motion.instant start.t s) i = 0 :=
    fun _ => ite_eq_left trivial
  have := (solves.turns i).eq t t_mem
  simpa [still, solves.cell_start] using this

/-- **The cells of a solution are those that have its numbers.** -/
theorem cell_eq (unpressed : ∀ i, (start.cell i).C = 0) (t_mem : t ∈ Icc 0 T) :
    motion.cell t = cellOf (numbersOf (motion.cell t)) := by
  funext i
  refine (cellOf_numbersOf (x_eq solves t_mem i) (p_eq solves t_mem i)
    (solves.radius t t_mem i)
    ((C_eq solves unpressed t_mem i).trans (unpressed i).symm) (solves.mark t t_mem i)
    (solves.events t t_mem i) ?_
    fun q => solves.species_nonneg t t_mem i q).symm
  have still : ∀ s, model.coupled.events.hazard (motion.posture start.t s) i = 0 := fun _ => rfl
  have := (solves.waits i).eq t t_mem
  simpa [still, solves.cell_start] using this

/-- The numbers of a solution are not negative. -/
theorem numbersOf_nonneg (t_mem : t ∈ Icc 0 T) : 0 ≤ numbersOf (motion.cell t) := by
  rintro ⟨i, _ | q⟩
  · exact (motion.cell t i).rest.l_nonneg
  · exact mul_nonneg (solves.species_nonneg t t_mem i q) (motion.cell t i).rest.B_pos.le

/-- **The cells of a solution sense its numbers** and what they read of its signals. -/
theorem senses_isSolution (unpressed : ∀ i, (start.cell i).C = 0) (t_mem : t ∈ Icc 0 T)
    (read_eq : ∀ i k, model.exchangeKernel.read (start.cell i).rest (motion.c t k).fst = ρ t i k)
    (read_nonneg : ∀ i k, 0 ≤ ρ t i k) : Senses motion t (ρ t, numbersOf (motion.cell t)) :=
  ⟨cell_eq solves unpressed t_mem, fun i => rod_eq solves unpressed t_mem i, read_eq, read_nonneg⟩

/-- **The numbers of a solution change at their rates.** -/
theorem numbers_isSolution (T_nonneg : 0 ≤ T) (unpressed : ∀ i, (start.cell i).C = 0)
    (read_eq : ∀ t ∈ Icc 0 T, ∀ i k,
      model.exchangeKernel.read (start.cell i).rest (motion.c t k).fst = ρ t i k)
    (read_nonneg : ∀ t ∈ Icc 0 T, ∀ i k, 0 ≤ ρ t i k) (j : Number start) :
    Integrates T (fun t => numbersOf (motion.cell t) j) fun t =>
      changeOf (ρ t, numbersOf (motion.cell t)) j := by
  obtain ⟨i, _ | q⟩ := j
  · exact (solves.elongates i).congr T_nonneg fun t t_mem =>
      (senses_isSolution solves unpressed t_mem (read_eq t t_mem)
        (read_nonneg t t_mem)).elongation_eq i
  · exact (solves.expresses i q).congr T_nonneg fun t t_mem =>
      (senses_isSolution solves unpressed t_mem (read_eq t t_mem)
        (read_nonneg t t_mem)).expression_eq i q

end Solution

/-! ### The law of transport -/

variable {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start)
  (sound : model.isSound) [IsFiniteMeasure model.device.volume]
  {near around : start.alive → Weight model.device.volume}

/-- **The law of transport of a covered document** is the weak equation of a signal that the cells
change at their signal rate. -/
theorem transport_eq
    (near_eq : ∀ i, (near i).w = model.exchangeKernel.w (start.cell i).rest)
    (around_eq : ∀ i, (around i).w = model.coupled.crowdKernel.w (start.cell i).rest)
    {s : Sensed start} (senses : Senses motion t s) (still : motion.u t = 0)
    (k : Fin model.names.signals) {φ : ℝ³ → ℝ} (test : model.device.IsTestSolute 0 φ) :
    model.coupled.transport (motion.instant start.t t) k φ =
      -(model.coupled.D k * ∫ x in model.device.Ω, ⟪(motion.c t k).snd x, ∇ φ x⟫) -
        0 * (∫ x in model.device.Ω, (motion.c t k).fst x * φ x) +
        ∫ x in model.device.Ω,
          (Model.still inRange sound near around).signalRate 2 s k (motion.c t k).fst x * φ x := by
  have rest_eq (i : start.alive) : motion.rod t i = (cellOf s.2 i).rest :=
    (senses.rod_eq i).trans (congrArg Cell.rest (congrFun senses.cell_eq i))
  have near_read (i : start.alive) (f : ℝ³ → ℝ) :
      model.exchangeKernel.read (motion.rod t i) f =
        ∫ x in model.device.Ω, (near i).w x * f x := by
    rw [near_eq i, rest_eq i]
    rfl
  -- diffusion
  have spreads : ∫ x in model.device.Ω, ⟪(motion.c t k).fst x • (motion.u t).fst x -
      (model.coupled.D k * model.coupled.slowing (motion.rod t) (fun i => (motion.cell t i).mark) x)
        • (motion.c t k).snd x, ∇ φ x⟫ =
      -(model.coupled.D k * ∫ x in model.device.Ω, ⟪(motion.c t k).snd x, ∇ φ x⟫) := by
    rw [← integral_const_mul, ← integral_neg]
    have none : (motion.u t).fst =ᵐ[model.device.volume] 0 := by
      rw [still]
      exact Lp.coeFn_zero _ _ _
    refine integral_congr_ae ?_
    filter_upwards [none] with x x_none
    change ⟪_ - (model.coupled.D k * 1) • _, _⟫ = _
    rw [x_none, Pi.zero_apply, smul_zero, zero_sub, inner_neg_left, mul_one, inner_smul_left]
    rfl
  -- what the cells break down
  have broken : ∫ x in model.device.Ω, model.coupled.loss (motion.instant start.t t) k x *
      (motion.c t k).fst x * φ x =
      ∑ i, breaksOf s i k * ∫ x in model.device.Ω,
        (around i).w x * ((motion.c t k).fst x * φ x) := by
    have part (i : start.alive) : Integrable (fun x => breaksOf s i k *
        ((around i).w x * ((motion.c t k).fst x * φ x))) model.device.volume :=
      ((test.integrable_mul (motion.c t k).fst).bdd_mul (c := (around i).most)
        (around i).measurable (.of_forall fun x => by
          rw [Real.norm_of_nonneg ((around i).nonneg x)]
          exact (around i).le_most x)).const_mul _
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => part i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    unfold CoupledModel.loss
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have weight : model.coupled.crowdKernel.w (motion.rod t i) x = (around i).w x := by
      rw [around_eq i, rest_eq i]
      rfl
    change _ * _ * model.coupled.crowdKernel.w (motion.rod t i) x * _ * _ = _
    rw [weight, ← senses.degradation_eq i k, mul_assoc, mul_assoc]
    rfl
  rw [(Model.still inRange sound near around).integral_signalRate_mul s k _ test.integrable_mul,
    zero_mul, sub_zero]
  unfold CoupledModel.transport
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) spreads broken) (Finset.sum_congr rfl fun i _ => ?_ :
    _ = ∑ i, (max (givesOf s i k) 0 * (∫ x in model.device.Ω, (near i).w x * φ x) -
      max (-givesOf s i k) 0 / s.1 i k * (∫ x in model.device.Ω,
        (near i).w x * ((motion.c t k).fst x * φ x))))).trans ?_
  · rw [senses.exchange_eq i k]
    change _ * model.exchangeKernel.read (motion.rod t i) φ - _ *
      (model.exchangeKernel.read (motion.rod t i) (fun x => (motion.c t k).fst x * φ x) /
        model.exchangeKernel.read (motion.rod t i) (motion.c t k).fst) = _
    have reads : model.exchangeKernel.read (motion.rod t i) (motion.c t k).fst = s.1 i k := by
      rw [← senses.read_eq i k, rest_eq i]
      rfl
    rw [reads, near_read, near_read]
    ring
  · rw [sub_add, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [neg_sub]
    rfl

end MicroSimulator.Model
