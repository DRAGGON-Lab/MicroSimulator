module

public import MicroSimulator.Foundations.Lipschitz /- exists_le_of_linear -/
public import MicroSimulator.Convergence.Spots /- Spot -/
public import MicroSimulator.WellPosedness.Equations.Moving /- locallyLipschitz_changeOf -/

/-!
# What the cells of a document make of what they read

From what a colony reads of the flow at its spots follow the rates of its numbers, `Model.rateBy`,
and the velocity that each cell gives the fluid, `Model.giveAt`, by the drag of the cell,
`Model.dragOf`. A cell that swims by a signal pushes the fluid by what it hears. All of these follow
the numbers of the cells, what is heard, and what is read, and they are linear in what is read but
for a part that does not depend on it (`Model.rateBy_smul_sub`,
`Model.giveAt_smul_sub`). So one constant bounds how fast they change with what is read, however
large that is. And of a difference in what is read the cells give back no more than they read
(`Model.sum_giveAt_sub_le`).
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

/-- **The drag of a cell** with these numbers on the fluid. -/
noncomputable def dragOf (z : Number start → ℝ) (i : start.alive) : ℝ :=
  meanDragIn (model.environment.viscosity : ℚ) (crowdOf z i) (placeOf z i)

/-- **The drag at a spot**: that of the cell around it, and none beside it. A flow that does not
answer the cells feels none of them. -/
noncomputable def dragAt : Spot start → (Number start → ℝ) → ℝ
  | .inl i, z => if model.answers then dragOf z i else 0
  | .inr _, _ => 0

/-- **The velocity that the cells give at a spot** where they read `φ` and hear `h`, to a flow that
answers them. -/
noncomputable def giveAt : Spot start → (Number start → ℝ) → (Spot start → ℝ³) →
    (start.alive → Fin model.names.signals → ℝ) → ℝ³
  | .inl i, z, φ, h => if model.answers then giveBack (model.holds (start.cell i).mark = true)
      (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) (crowdOf z i) (placeOf z i)
        (swimOf ((h, z) : Sensed start) i) (pushOf z i) (φ (.inl i)) else 0
  | .inr _, _, _, _ => 0

/-- Where the flow does not answer the cells, nothing drags on it. -/
theorem dragAt_of_alone (alone : ¬ model.answers) (c : Spot start) (z : Number start → ℝ) :
    dragAt c z = 0 :=
  match c with
  | .inl _ => ite_eq_right alone
  | .inr _ => rfl

/-- **What a cell feels of the fluid** by what is read at its spots. -/
noncomputable def feltBy (φ : Spot start → ℝ³) (i : start.alive) : Felt :=
  (φ (.inl i), ∑ axis, (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).smulRight
    ((1 / (2 * (start.cell i).rest.r)) • (φ (.inr (i, axis, true)) - φ (.inr (i, axis, false)))))

/-- **How fast each number of the cells changes** where they sense `s` and read `φ` of the flow. -/
noncomputable def rateBy (s : Sensed start) (φ : Spot start → ℝ³) : Number start → ℝ :=
  changeOf (feltBy φ) s

/-! ### They are linear in what is read -/

/-- The drift of a cell is linear in the velocity that carries it, but for what does not depend on
it. -/
private theorem drift_smul_sub (μ κ c : ℝ) (x : RodPlace ℝ³) (g : ContactForce) (t : ℝ)
    (e v v' : ℝ³) :
    drift μ κ c x (t • (v - v') + e) g - drift μ κ c x (0 + e) g =
      t • (drift μ κ c x (v + e) g - drift μ κ c x (v' + e) g) := by
  unfold drift pull
  simp only [map_add, map_smul, map_sub, map_zero]
  module

/-- So is its turn in the gradient of the velocity. -/
private theorem turn_smul_sub (μ κ c : ℝ) (x : RodPlace ℝ³) (g : ContactForce) (t : ℝ)
    (G G' : ℝ³ →L[ℝ] ℝ³) :
    turn μ κ c x (t • (G - G')) g - turn μ κ c x 0 g =
      t • (turn μ κ c x G g - turn μ κ c x G' g) := by
  have jeffery (a : ℝ) (p : ℝ³) :
      jefferyRate a (t • (G - G')) p = t • (jefferyRate a G p - jefferyRate a G' p) := by
    unfold jefferyRate rotationRate strainRate
    simp only [map_smul, map_sub, smul_apply, sub_apply, add_apply, inner_smul_right,
      inner_sub_right, inner_add_right]
    module
  have still (a : ℝ) (p : ℝ³) : jefferyRate a 0 p = 0 := by
    simp [jefferyRate, rotationRate, strainRate]
  unfold turn
  rw [jeffery, still]
  module

/-- What is felt is linear in what is read. -/
private theorem feltBy_smul_sub (t : ℝ) (φ φ' : Spot start → ℝ³) (i : start.alive) :
    feltBy (t • (φ - φ')) i = t • (feltBy φ i - feltBy φ' i) := by
  refine Prod.ext rfl ?_
  simp only [feltBy, Prod.smul_snd, Prod.snd_sub, Pi.smul_apply, Pi.sub_apply,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun axis _ => ?_
  ext x j
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  ring

/-- **The rates of the cells are linear in what they read of the flow**, but for what does not
depend on it. -/
theorem rateBy_smul_sub (s : Sensed start) (t : ℝ) (φ φ' : Spot start → ℝ³) :
    rateBy s (t • (φ - φ')) - rateBy s 0 = t • (rateBy s φ - rateBy s φ') := by
  have none (i : start.alive) : feltBy (0 : Spot start → ℝ³) i = 0 := by
    have := feltBy_smul_sub 0 (0 : Spot start → ℝ³) 0 i
    simpa using this
  funext ⟨i, n⟩
  simp only [rateBy, Pi.sub_apply, Pi.smul_apply]
  cases n with
  | place j =>
    simp only [changeOf, feltBy_smul_sub, none]
    rw [← PiLp.sub_apply, ← PiLp.sub_apply, ← PiLp.smul_apply]
    refine congrArg (fun v : ℝ³ => v j) ?_
    unfold driftOf carryOf
    split_ifs
    · simp
    · exact drift_smul_sub _ _ _ _ _ t _ _ _
  | axis j =>
    simp only [changeOf, feltBy_smul_sub, none]
    rw [← PiLp.sub_apply, ← PiLp.sub_apply, ← PiLp.smul_apply]
    refine congrArg (fun v : ℝ³ => v j) ?_
    unfold turnOf
    split_ifs
    · simp
    · exact turn_smul_sub _ _ _ _ _ t _ _
  | length | compression | species | waited => simp [changeOf]

/-- **So are the velocities that they give.** -/
theorem giveAt_smul_sub (c : Spot start) (z : Number start → ℝ)
    (h : start.alive → Fin model.names.signals → ℝ) (t : ℝ) (φ φ' : Spot start → ℝ³) :
    giveAt c z (t • (φ - φ')) h - giveAt c z 0 h = t • (giveAt c z φ h - giveAt c z φ' h) := by
  match c with
  | .inl i =>
    by_cases answers : model.answers
    · simp only [giveAt, answers, ite_true, giveBack_sub, Pi.smul_apply, Pi.sub_apply,
        Pi.zero_apply, sub_zero, map_smul]
      module
    · simp [giveAt, answers]
  | .inr _ => simp [giveAt]

/-- **The cells give back no more than they read.** -/
theorem sum_giveAt_sub_le (z : Number start → ℝ) (φ φ' : Spot start → ℝ³)
    (h : start.alive → Fin model.names.signals → ℝ) :
    ∑ c, dragAt c z * ‖giveAt c z φ h - giveAt c z φ' h‖ ^ 2 ≤
      ∑ c, dragAt c z * ‖φ c - φ' c‖ ^ 2 := by
  by_cases answers : model.answers
  swap
  · simp [dragAt_of_alone answers]
  simp only [Fintype.sum_sum_type, dragAt, giveAt, answers, ite_true, zero_mul,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  have place := isPlace_placeOf z i
  have crowd := model.crowding_nonneg (placeOf z) i
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_giveBack_sub_le _ (viscosity_pos model) (friction_nonneg model) place crowd _ _ _ _) 2)
      (meanDragIn_nonneg (viscosity_pos model) place crowd)

/-! ### They follow the numbers -/

section Follows

variable {limits : model.Limits} {reach : ℝ} (sound : model.isSound)
  (inRange : InRange limits reach start)

/-- The numbers of the cells, among all that the flow among them follows. -/
private theorem locallyLipschitz_lift : LocallyLipschitz fun z : Number start → ℝ =>
    ((Alike.self inRange, 0, (0, z)) : Alike limits reach start × model.Settings × Sensed start) :=
  (LocallyLipschitz.const _).prodMk ((LocallyLipschitz.const _).prodMk
    ((LocallyLipschitz.const _).prodMk .id))

include inRange in
/-- **The drags of the cells follow their numbers.** -/
theorem locallyLipschitz_dragOf (answers : model.answers) (i : start.alive) :
    LocallyLipschitz fun z : Number start → ℝ => dragOf z i := by
  have whole := locallyLipschitz_ζ (limits := limits) (reach := reach) (start := start) answers i
  exact fun z => whole.comp (locallyLipschitz_lift inRange) z

/-- The fluid resists every cell. -/
theorem dragOf_pos (z : Number start → ℝ) (i : start.alive) : 0 < dragOf z i := by
  have place := isPlace_placeOf z i
  have crowd := model.crowding_nonneg (placeOf z) i
  have := alongIn_pos (viscosity_pos model) place.l_nonneg place.r_pos crowd
  have := acrossIn_pos (viscosity_pos model) place.l_nonneg place.r_pos crowd
  change 0 < meanDragIn _ (model.crowding (placeOf z) i) _
  unfold meanDragIn
  positivity

include inRange in
/-- **There is a least drag**, for cells whose numbers have a bound. -/
theorem exists_le_dragOf (answers : model.answers) (R : ℝ) :
    ∃ least > 0, ∀ z : Number start → ℝ, ‖z‖ ≤ R → ∀ i, least ≤ dragOf z i := by
  have each (i : start.alive) : ∃ m > 0, ∀ z : Number start → ℝ, ‖z‖ ≤ R → m ≤ dragOf z i := by
    rcases (Metric.closedBall (0 : Number start → ℝ) R).eq_empty_or_nonempty with empty | some
    · exact ⟨1, one_pos, fun z z_le => absurd (mem_closedBall_zero_iff.mpr z_le)
        (empty ▸ notMem_empty z)⟩
    obtain ⟨z₀, -, least⟩ := (isCompact_closedBall (0 : Number start → ℝ) R).exists_isMinOn some
      (locallyLipschitz_dragOf inRange answers i).continuous.continuousOn
    exact ⟨_, dragOf_pos z₀ i, fun z z_le =>
      isMinOn_iff.mp least z (mem_closedBall_zero_iff.mpr z_le)⟩
  choose m m_pos le using each
  have S_nonneg : 0 ≤ ∑ i, (m i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (m_pos i)).le
  refine ⟨(1 + ∑ i, (m i)⁻¹)⁻¹, by positivity, fun z z_le i => (le i z z_le).trans' ?_⟩
  refine inv_le_of_inv_le₀ (m_pos i) ?_
  have := Finset.single_le_sum (f := fun i => (m i)⁻¹)
    (fun i _ => (inv_pos.mpr (m_pos i)).le) (Finset.mem_univ i)
  linarith

include inRange in
/-- **The drags at the spots follow the numbers.** -/
theorem locallyLipschitz_dragAt (c : Spot start) :
    LocallyLipschitz fun z : Number start → ℝ => dragAt c z := by
  by_cases answers : model.answers
  swap
  · simpa only [dragAt_of_alone answers] using LocallyLipschitz.const 0
  match c with
  | .inl i => simpa only [dragAt, answers, ite_true] using locallyLipschitz_dragOf inRange answers i
  | .inr _ => exact .const 0

include inRange in
/-- **There is a least drag** among the spots that drag at all, for cells whose numbers have a
bound. -/
theorem exists_le_dragAt (R : ℝ) : ∃ least > 0, ∀ c : Spot start, (∀ z, dragAt c z = 0) ∨
    ∀ z : Number start → ℝ, ‖z‖ ≤ R → least ≤ dragAt c z := by
  by_cases answers : model.answers
  swap
  · exact ⟨1, one_pos, fun c => .inl (dragAt_of_alone answers c)⟩
  obtain ⟨least, least_pos, le⟩ := exists_le_dragOf inRange answers R
  refine ⟨least, least_pos, fun c => ?_⟩
  match c with
  | .inl i => exact .inr fun z z_le => (le z z_le i).trans_eq (ite_eq_left answers).symm
  | .inr _ => exact .inl fun _ => rfl

include sound in
/-- **The velocities that the cells give follow the colony**, what it senses, and what it reads. -/
theorem locallyLipschitz_giveAt_alike (c : Spot start) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start × (Spot start → ℝ³) =>
      giveAt (start := p.1.state) c p.2.1.2 p.2.2 p.2.1.1 := by
  match c with
  | .inr _ => exact .const 0
  | .inl i =>
    by_cases answers : model.answers
    swap
    · simp only [giveAt, answers]
      exact .const 0
    simp only [giveAt, answers, ite_true]
    have lift : LocallyLipschitz fun p : Alike limits reach start × Sensed start ×
        (Spot start → ℝ³) => ((p.1, 0, p.2.1) :
          Alike limits reach start × model.Settings × Sensed start) :=
      LipschitzWith.prod_fst.locallyLipschitz.prodMk ((LocallyLipschitz.const _).prodMk
        (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz)
    have reads : LocallyLipschitz fun p : Alike limits reach start × Sensed start ×
        (Spot start → ℝ³) => p.2.2 (.inl i) :=
      ((LipschitzWith.eval _).comp (LipschitzWith.prod_snd.comp
        LipschitzWith.prod_snd)).locallyLipschitz
    have drags := (locallyLipschitz_ζ (limits := limits) (reach := reach) (start := start)
      answers i).comp lift
    have holds := (locallyLipschitz_R (limits := limits) (reach := reach) (start := start)
      answers i sound).comp lift
    have returns := (locallyLipschitz_returnOf (limits := limits) (reach := reach)
      (start := start) i sound).comp lift
    have over : LocallyLipschitz fun p : Alike limits reach start × Sensed start ×
        (Spot start → ℝ³) => 1 / dragOf (start := p.1.state) p.2.1.2 i :=
      drags.contDiffAt_comp (φ := fun a : ℝ => 1 / a) fun p =>
        contDiffAt_const.div contDiffAt_id (dragOf_pos (start := p.1.state) p.2.1.2 i).ne'
    exact reads.sub (over.smul_vector ((LocallyLipschitz.clm_apply holds reads).add returns))

include sound inRange in
/-- Those of one colony follow what it senses and reads. -/
theorem locallyLipschitz_giveAt (c : Spot start) :
    LocallyLipschitz fun p : Sensed start × (Spot start → ℝ³) => giveAt c p.1.2 p.2 p.1.1 :=
  fun p => (locallyLipschitz_giveAt_alike (limits := limits) (reach := reach) sound c).comp
    ((LocallyLipschitz.const (Alike.self inRange)).prodMk .id) p

/-- What is felt follows the colony and what is read. -/
private theorem locallyLipschitz_feltBy :
    LocallyLipschitz (β := start.alive → Felt)
      fun p : Alike limits reach start × (Spot start → ℝ³) => feltBy (start := p.1.state) p.2 := by
  have reads (c : Spot start) : LocallyLipschitz fun p : Alike limits reach start ×
      (Spot start → ℝ³) => p.2 c :=
    ((LipschitzWith.eval c).comp LipschitzWith.prod_snd).locallyLipschitz
  have radius (i : start.alive) : LocallyLipschitz fun p : Alike limits reach start ×
      (Spot start → ℝ³) => 1 / (2 * (p.1.cell i).rest.r) := by
    have r : LocallyLipschitz fun p : Alike limits reach start × (Spot start → ℝ³) =>
        (p.1.cell i).rest.r := fun p => (locallyLipschitz_r i).comp
      (g := fun p : Alike limits reach start × (Spot start → ℝ³) => (p.1, (0 : Sensed start)))
        (LipschitzWith.prod_fst.locallyLipschitz.prodMk (.const _)) p
    exact r.contDiffAt_comp (φ := fun a : ℝ => 1 / (2 * a)) fun p =>
      contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
        (mul_ne_zero two_ne_zero (p.1.cell i).rest.r_pos.ne')
  have along (i : start.alive) (axis : Fin 3) : LocallyLipschitz
      fun p : Alike limits reach start × (Spot start → ℝ³) =>
        (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).smulRight ((1 / (2 * (p.1.cell i).rest.r)) •
          (p.2 (.inr (i, axis, true)) - p.2 (.inr (i, axis, false)))) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ³ ℝ³
      (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ)).lipschitzWith.locallyLipschitz.comp
        ((radius i).smul_vector ((reads _).sub (reads _)))
  exact locallyLipschitz_pi fun i => (reads (.inl i)).prodMk
    (.finset_sum _ fun axis _ => along i axis)

include sound in
/-- **The rates of the cells follow the colony**, what it senses, and what it reads. -/
theorem locallyLipschitz_rateBy_alike : LocallyLipschitz (β := Number start → ℝ)
    fun p : Alike limits reach start × Sensed start × (Spot start → ℝ³) =>
      rateBy (start := p.1.state) p.2.1 p.2.2 := by
  have rates := locallyLipschitz_changeOf (limits := limits) (reach := reach) (start := start) sound
  have feels : LocallyLipschitz (β := start.alive → Felt) fun p : Alike limits reach start ×
      Sensed start × (Spot start → ℝ³) => feltBy (start := p.1.state) p.2.2 :=
    fun p => locallyLipschitz_feltBy.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz) p
  have senses : LocallyLipschitz fun p : Alike limits reach start × Sensed start ×
      (Spot start → ℝ³) => ((p.1, feltBy (start := p.1.state) p.2.2, p.2.1) :
        Alike limits reach start × (start.alive → Felt) × Sensed start) :=
    LipschitzWith.prod_fst.locallyLipschitz.prodMk (feels.prodMk
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz)
  exact fun p => rates.comp senses p

include sound inRange in
/-- Those of one colony follow what it senses and reads. -/
theorem locallyLipschitz_rateBy : LocallyLipschitz
    fun p : Sensed start × (Spot start → ℝ³) => rateBy p.1 p.2 :=
  fun p => (locallyLipschitz_rateBy_alike (limits := limits) (reach := reach) sound).comp
    ((LocallyLipschitz.const (Alike.self inRange)).prodMk .id) p

end Follows

end MicroSimulator.Model
