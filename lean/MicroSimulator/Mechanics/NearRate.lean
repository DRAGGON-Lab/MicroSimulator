module

public import MicroSimulator.Mechanics.Contact.Problem.Answer /- IsStopped, exists_isStopped -/
public import MicroSimulator.Mechanics.SpringRows /- ColonyLaw.colony, ColonyLaw.spring -/

/-!
# A short substep moves a colony at nearly its rate

The multipliers of a substep are near the springs of its rows, by a multiple of the length of the
substep, of that of the test by which its solve stops, and of how far its joints are past their
strength (`Contact.Problem.Stopping`), and the springs move the cells as the model says
(`SpringRows`). The multiple depends on how stiff the contacts are and how fast
they open. This module bounds both for every colony of cells that are neither too thin nor too long
and that lie within a region, so that one multiple serves them all, `ColonyLaw.exists_near_rate`.
The force that a solve finds in a joint is near its tension, `ColonyLaw.exists_near_tension`.

The bounds are those of the parts. A contact is no more compliant than its spring, but one that is
deeper than what a substep closes is stiffer in proportion, so the depth has to have a bound, and it
has one within a region. A row pushes with at most a unit force, the drag is at least that of the
thinnest cell in open fluid, and what the springs do to a cell is steady. No crowd weakens a bound,
since a crowd only adds drag.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ### What a torque of a row does -/

/-- **A torque across the axis meets only what resists tumbling.** -/
theorem Resistance.turned_torqueOf (cell : Resistance) (F : ℝ³) :
    cell.turned (torqueOf cell.p F) = (1 / cell.tumble) • torqueOf cell.p F := by
  rw [Resistance.turned, axial_apply, inner_torqueOf]
  module

/-- **Fluid turns a cell no faster than itself**, whatever rubs on the cell. -/
theorem Resistance.norm_turned_tumble_le (cell : Resistance) (F : ℝ³) :
    ‖cell.turned (cell.ζTumble • torqueOf cell.p F)‖ ≤ ‖F‖ := by
  have tumble_pos := cell.tumble_pos
  have ζ_pos := cell.ζTumble_pos
  have share : 1 / cell.tumble * cell.ζTumble ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one tumble_pos, Resistance.tumble]
    have := cell.s_nonneg
    exact le_add_of_nonneg_left (by positivity)
  rw [map_smul, cell.turned_torqueOf, smul_smul, mul_comm, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) share).trans ((norm_torqueOf_le _ _).trans_eq ?_)
  rw [cell.unit_p, one_mul]

/-- Fluid turns an axis at most as fast as three times the gradient of its velocity. -/
theorem norm_jefferyRate_le (a : ℝ) (G : ℝ³ →L[ℝ] ℝ³) {p : ℝ³} (short : ‖p‖ ≤ 1) :
    ‖jefferyRate a G p‖ ≤ 3 * ‖G‖ := by
  have G_nonneg := norm_nonneg G
  have adjoint_eq : ‖ContinuousLinearMap.adjoint G‖ = ‖G‖ := LinearIsometryEquiv.norm_map _ _
  have image (M : ℝ³ →L[ℝ] ℝ³) (M_le : ‖M‖ ≤ ‖G‖) : ‖M p‖ ≤ ‖G‖ :=
    (M.le_opNorm p).trans ((mul_le_mul M_le short (norm_nonneg _) G_nonneg).trans_eq (mul_one _))
  have strain := image _ (norm_strainRate_le G)
  have rotation : ‖rotationRate G p‖ ≤ ‖G‖ := by
    refine image _ ?_
    unfold rotationRate
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_sub_le G (ContinuousLinearMap.adjoint G)]
  have part : ‖⟪p, strainRate G p⟫ • p‖ ≤ ‖G‖ := by
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) short).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) short).trans strain
  unfold jefferyRate
  refine (norm_add_le _ _).trans ?_
  have shaped : ‖shapeFactor a • (strainRate G p - ⟪p, strainRate G p⟫ • p)‖ ≤ 2 * ‖G‖ := by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_shapeFactor_le a)).trans ?_
    exact (norm_sub_le _ _).trans (by linarith)
  linarith

/-- A product of two numbers of at most one is at most one. -/
private theorem mul_le_one_of_nonneg {a b : ℝ} (a_le : a ≤ 1) (b_le : b ≤ 1) (b_nonneg : 0 ≤ b) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left b_nonneg a_le).trans b_le

/-- **A lever has a bound**, for a cap of at least the length `least`. -/
theorem contactLever_le {a s l short B least : ℝ} (short_ge : least ≤ short) (least_pos : 0 < least)
    (l_nonneg : 0 ≤ l) (unit : |a| ≤ 1) (s_le : |s| ≤ B) :
    |contactLever a s l short| ≤ B / least + 1 / 2 := by
  have short_pos := least_pos.trans_le short_ge
  have B_nonneg := (abs_nonneg _).trans s_le
  rw [abs_of_nonneg (contactLever_nonneg short_pos)]
  have half : max (a / 2) (-(a / 2)) = |a| / 2 := by rw [← abs_eq_max_neg, abs_div, abs_two]
  rw [contactLever, half]
  refine add_le_add ?_ ?_
  · refine div_le_div₀ B_nonneg (max_le B_nonneg ((le_abs_self _).trans ?_)) least_pos
      (short_ge.trans (le_max_right _ _))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) unit).trans s_le
  · refine (mul_le_of_le_one_left (by positivity) ?_).trans (by linarith)
    have : 0 ≤ min 1 (l / short) := le_min zero_le_one (by positivity)
    linarith

/-- **A contact is compliant** where its stiffness and its depth have bounds. -/
theorem le_recoveredCompliance {k φ D B : ℝ} (k_pos : 0 < k) (k_le : k ≤ B) (φ_le : |φ| ≤ B)
    (D_pos : 0 < D) : B⁻¹ * min 1 (D / B) ≤ recoveredCompliance k⁻¹ φ D := by
  have B_pos := k_pos.trans_le k_le
  have stiff := inv_anti₀ k_pos k_le
  unfold recoveredCompliance
  split_ifs with deep
  · have : 0 < -φ := by linarith
    rw [mul_div_assoc]
    refine mul_le_mul stiff ((min_le_right _ _).trans ?_) (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left D_pos.le this ((neg_le_abs φ).trans φ_le)
  · exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans stiff

/-! ### The bounds of a colony -/

/-- **A colony within a region**: its cells lie within `R` and are neither longer than that nor
thinner than `thin` nor thicker than `thick`, what moves them is at most `R`, and at most `N` links
hold a pole. -/
structure ColonyNow.IsWithin {S κ : Type} (now : ColonyNow S κ) (thin thick R : ℝ) (N : ℕ) :
    Prop where
  /-- the cells are in the region -/
  place_mem : ∀ b, now.place b ∈ rodsWithin ℝ³ thin thick R
  /-- nothing carries them faster -/
  w_le : ∀ b, ‖now.w b‖ ≤ R
  /-- the fluid turns them no faster -/
  G_le : ∀ b, ‖now.G b‖ ≤ R
  /-- they grow no faster -/
  ρ_le : ∀ b, now.ρ b ≤ R
  /-- they are pressed no shorter -/
  C_le : ∀ b, |now.C b| ≤ R
  /-- few links hold them -/
  bound_le : ∀ b up, now.bound b up ≤ N

namespace ColonyLaw

variable {S κ : Type} {thin thick : ℝ} [Fintype κ] [LinearOrder κ] {law : ColonyLaw S}
  {who : κ → S × Tips} {R : ℝ} {N : ℕ}

omit [Fintype κ] in
/-- **The contacts of a colony within a region have bounds**: where they are, how deep, and how
stiff. -/
private theorem exists_touch_le [Finite κ] (law : ColonyLaw S) (thin_pos : 0 < thin)
    (who : κ → S × Tips) (R : ℝ) :
    ∃ B, ∀ now : ColonyNow S κ, now.who = who → (∀ b, now.place b ∈ rodsWithin ℝ³ thin thick R) →
      ∀ (j : Contact κ law) (b : κ), (law.sideAt j b = 0 ∨ |law.placeAt now j b| ≤ B) ∧
        |(law.touchAt now j).φ| ≤ B ∧ (law.touchAt now j).k ≤ B := by
  have pairs (p : κ × κ) (up : Bool) : ∃ B, ∀ q ∈ pairsWithin ℝ³ thin thick R,
      |(law.contacts.pair (who p.1).1 (who p.2).1).firstPlace q (poleSide up)| ≤ B ∧
      |(law.contacts.pair (who p.1).1 (who p.2).1).secondPlace q (poleSide up)| ≤ B ∧
      |‖(law.contacts.pair (who p.1).1 (who p.2).1).between q (poleSide up)‖ -
        PairLaw.width q| ≤ B ∧ (law.contacts.pair (who p.1).1 (who p.2).1).k ≤ B := by
    have one := (law.contacts.pair (who p.1).1 (who p.2).1).isSteady_firstPlace
      (E := ℝ³) (thin := thin) (thick := thick) (R := R) (poleSide up)
    have two := (law.contacts.pair (who p.1).1 (who p.2).1).isSteady_secondPlace
      (E := ℝ³) (thin := thin) (thick := thick) (R := R) (poleSide up)
    have between := (isSteady_center.second.add (two.smul isSteady_axis.second)).sub
      (isSteady_center.first.add (one.smul isSteady_axis.first))
    have gap := between.norm.sub (PairLaw.isSteady_width thin_pos)
    obtain ⟨A, A_le⟩ := one.bounded
    obtain ⟨B, B_le⟩ := two.bounded
    obtain ⟨C, C_le⟩ := gap.bounded
    refine ⟨max (max A B) (max C (law.contacts.pair (who p.1).1 (who p.2).1).k),
      fun q within => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (A_le q within).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (B_le q within).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (C_le q within).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have walls (j : Fin law.touches.length) : ∃ B, ∀ x ∈ rodsWithin ℝ³ thin thick R,
      |(law.touches[j.1] x).1| ≤ B ∧ |(law.touches[j.1] x).2.φ| ≤ B ∧
        (law.touches[j.1] x).2.k ≤ B := by
    obtain ⟨surface, surface_mem, mem⟩ := List.mem_flatMap.mp (List.getElem_mem j.2)
    obtain ⟨B, B_le⟩ := (law.made thin_pos thick surface surface_mem).exists_le R
    exact ⟨B, fun x => B_le _ mem x⟩
  choose P P_le using pairs
  choose W W_le using walls
  obtain ⟨A, A_le⟩ := Finite.exists_le fun j : (κ × κ) × Bool => P j.1 j.2
  obtain ⟨B, B_le⟩ := Finite.exists_le W
  refine ⟨max A B, fun now same within j b => ?_⟩
  subst same
  rcases j with ⟨p, up⟩ | ⟨c, j⟩
  · have le := (A_le (p.1, up)).trans (le_max_left A B)
    obtain ⟨first, second, gap, stiff⟩ := P_le p.1 up (now.both p.1) ⟨within _, within _⟩
    refine ⟨.inr ?_, gap.trans le, stiff.trans le⟩
    simp only [placeAt]
    split_ifs
    exacts [first.trans le, second.trans le]
  · have le := (B_le j).trans (le_max_right A B)
    obtain ⟨-, gap, stiff⟩ := W_le j (now.place c) (within c)
    obtain ⟨place, -, -⟩ := W_le j (now.place b) (within b)
    exact ⟨.inr (place.trans le), gap.trans le, stiff.trans le⟩

omit [Fintype κ] in
/-- A contact pushes a cell on one side, on the other, or not at all. -/
private theorem abs_sideAt_le : ∀ (j : Contact κ law) (b : κ), |law.sideAt j b| ≤ 1
  | .inl (p, up), b => by
    simp only [sideAt]
    split_ifs <;> simp
  | .inr (c, j), b => by
    simp only [sideAt]
    split_ifs <;> simp

/-- A row that does at most `B` to each cell, whose torque is that of a moment along the axis. -/
private def IsRowWithin (now : ColonyNow S κ) (row : ContactRow κ) (B : ℝ) : Prop :=
  ∀ b, ‖row.force b‖ ≤ B ∧ (∃ M, row.torque b = torqueOf (now.rod b).p M ∧ ‖M‖ ≤ B) ∧
    |row.lever b| ≤ B

omit [Fintype κ] in
/-- The row of a contact at most `T` from the center of a cell is one. -/
private theorem isRowWithin_touch {now : ColonyNow S κ} {T B : ℝ} (thin_pos : 0 < thin)
    (j : Contact κ law)
    (thin_le : ∀ b, thin ≤ (now.rod b).r)
    (place : ∀ b, law.sideAt j b = 0 ∨ |law.placeAt now j b| ≤ T) (one_le : 1 ≤ B) (T_le : T ≤ B)
    (lever_le : T / (thin / 10) + 1 / 2 ≤ B) : IsRowWithin now (law.row now (.inl j)) B := by
  intro b
  have B_nonneg : 0 ≤ B := zero_le_one.trans one_le
  have sound := isSound_touchAt (law := law) (now := now) j
  have root_le : √(law.touchAt now j).share ≤ 1 := Real.sqrt_le_one.mpr sound.share_le
  have root_nonneg := Real.sqrt_nonneg (law.touchAt now j).share
  have side := abs_sideAt_le j b
  have force_le : ‖(law.row now (.inl j)).force b‖ ≤ 1 := by
    change ‖(√(law.touchAt now j).share * law.sideAt j b) • (law.touchAt now j).n‖ ≤ 1
    rw [norm_smul, norm_mul, Real.norm_of_nonneg root_nonneg]
    exact mul_le_one_of_nonneg (mul_le_one_of_nonneg root_le side (abs_nonneg _)) sound.n_le
      (norm_nonneg _)
  refine ⟨force_le.trans one_le, ⟨law.placeAt now j b • (law.row now (.inl j)).force b, ?_, ?_⟩, ?_⟩
  · rw [torqueOf_smul, ← torqueOf_smul_left]
    rfl
  · rcases place b with none | place
    · have still : (law.row now (.inl j)).force b = 0 := by
        change (√(law.touchAt now j).share * law.sideAt j b) • (law.touchAt now j).n = 0
        rw [none, mul_zero, zero_smul]
      rwa [still, smul_zero, norm_zero]
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) force_le).trans (place.trans T_le)
  · change |√(law.touchAt now j).share * contactLever (-(law.sideAt j b *
      ⟪(now.rod b).p, (law.touchAt now j).n⟫)) (law.placeAt now j b) (now.rod b).l
        (shortLength (now.rod b).r)| ≤ B
    rw [abs_mul, abs_of_nonneg root_nonneg]
    refine (mul_le_of_le_one_left (abs_nonneg _) root_le).trans ?_
    rcases place b with none | place
    · rwa [none, zero_mul, neg_zero, contactLever_side, abs_zero]
    · refine (contactLever_le (div_le_div_of_nonneg_right (thin_le b) (by norm_num))
        (by positivity) (now.rod b).l_nonneg ?_ place).trans lever_le
      rw [abs_neg, abs_mul]
      refine mul_le_one_of_nonneg side ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      rw [(now.rod b).unit_p, one_mul]
      exact sound.n_le

omit [Fintype κ] [LinearOrder κ] in
/-- A part of an axis is at most one. -/
private theorem abs_axis_le (now : ColonyNow S κ) (b : κ) (axis : Fin 3) :
    |(now.rod b).p axis| ≤ 1 :=
  (PiLp.norm_apply_le (now.rod b).p axis).trans_eq (now.rod b).unit_p

omit [Fintype κ] in
/-- So is a row of links. -/
private theorem isRowWithin_link {now : ColonyNow S κ} {T B : ℝ} (c : κ) (up : Bool) (axis : Fin 3)
    (length_le : |(now.rod c).l / 2| ≤ T) (one_le : 1 ≤ B) (T_le : T ≤ B) :
    IsRowWithin now (law.row now (.inr (.inl (c, up), axis))) B := by
  intro b
  have B_nonneg : 0 ≤ B := zero_le_one.trans one_le
  have side : |poleSide up| = 1 := by cases up <;> simp [poleSide]
  refine ⟨?_, ⟨if b = c then (poleSide up * (now.rod c).l / 2) •
    -(EuclideanSpace.single axis 1 : ℝ³) else 0, ?_, ?_⟩, ?_⟩
  · change ‖(if b = c then -EuclideanSpace.single axis 1 else 0 : ℝ³)‖ ≤ B
    split_ifs <;> simpa
  · change (if b = c then torqueOf ((poleSide up * (now.rod c).l / 2) • (now.rod c).p)
      (-EuclideanSpace.single axis 1) else 0) = _
    split_ifs with own
    · rw [own, torqueOf_smul, torqueOf_smul_left]
    · rw [torqueOf_zero]
  · split_ifs
    · rw [norm_smul, norm_neg, mul_div_assoc, norm_mul, Real.norm_eq_abs, side, one_mul]
      simpa [abs_div] using length_le.trans T_le
    · rwa [norm_zero]
  · change |if b = c then poleSide up / 2 * (now.rod c).p axis else 0| ≤ B
    split_ifs
    · rw [abs_mul, abs_div, side, abs_two]
      linarith [abs_axis_le now c axis]
    · rwa [abs_zero]

omit [Fintype κ] in
/-- And one of a joint. -/
private theorem isRowWithin_joint {now : ColonyNow S κ} {T B : ℝ}
    (p : JoinOf fun b => (now.who b).2) (axis : Fin 3) (length_le : ∀ b, |(now.rod b).L / 2| ≤ T)
    (two_le : 2 ≤ B) (T_le : 2 * T ≤ B) :
    IsRowWithin now (law.row now (.inr (.inr p, axis))) B := by
  intro b
  have T_nonneg : 0 ≤ T := (abs_nonneg _).trans (length_le b)
  refine ⟨?_, ⟨(if b = p.1.1 then ((now.rod p.1.1).L / 2) •
    -(EuclideanSpace.single axis 1 : ℝ³) else 0) + if b = p.1.2 then
      (-((now.rod p.1.2).L / 2)) • (EuclideanSpace.single axis 1 : ℝ³) else 0, ?_, ?_⟩, ?_⟩
  · change ‖((if b = p.1.1 then -EuclideanSpace.single axis 1 else 0 : ℝ³) +
      if b = p.1.2 then EuclideanSpace.single axis 1 else 0)‖ ≤ B
    refine le_trans (norm_add_le_of_le (r₁ := 1) (r₂ := 1) ?_ ?_) (by linarith) <;> split_ifs <;>
      simp
  · change (if b = p.1.1 then torqueOf (((now.rod p.1.1).L / 2) • (now.rod p.1.1).p)
      (-EuclideanSpace.single axis 1) else 0) + (if b = p.1.2 then
        torqueOf (-((now.rod p.1.2).L / 2) • (now.rod p.1.2).p)
          (EuclideanSpace.single axis 1) else 0) = _
    rw [torqueOf_add]
    refine congrArg₂ (· + ·) ?_ ?_ <;> split_ifs with own
    · rw [own, torqueOf_smul, torqueOf_smul_left]
    · rw [torqueOf_zero]
    · rw [own, torqueOf_smul, torqueOf_smul_left]
    · rw [torqueOf_zero]
  · refine (norm_add_le_of_le (r₁ := T) (r₂ := T) ?_ ?_).trans (by linarith) <;> split_ifs
    · simpa [norm_smul, abs_div] using length_le p.1.1
    · rwa [norm_zero]
    · simpa [norm_smul, abs_div] using length_le p.1.2
    · rwa [norm_zero]
  · change |(if b = p.1.1 then (now.rod p.1.1).p axis / 2 else 0) +
      if b = p.1.2 then (now.rod p.1.2).p axis / 2 else 0| ≤ B
    have half (c : κ) : |(now.rod c).p axis / 2| ≤ 1 := by
      rw [abs_div, abs_two]
      linarith [abs_axis_le now c axis]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (b := 1) (d := 1) ?_ ?_)
      (by linarith)) <;> split_ifs
    exacts [half _, by simp, half _, by simp]

omit [Fintype κ] in
/-- **The rows of a colony within a region have bounds**, and so have their springs. -/
private theorem exists_row_le [Finite κ] (law : ColonyLaw S) (thin_pos : 0 < thin)
    (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∃ c₀ > 0, ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N →
      ∀ j, c₀ ≤ (law.row now j).compliance ∧ IsRowWithin now (law.row now j) B := by
  obtain ⟨T₀, T₀_le⟩ := exists_touch_le (thick := thick) law thin_pos who R
  obtain ⟨J, J_le⟩ := Finite.exists_le fun p : κ × κ =>
    (law.contacts.joint (who p.1).1 (who p.2).1).k
  have T_le := le_max_left T₀ 1
  have T_pos : 0 < max T₀ 1 := lt_max_of_lt_right one_pos
  set T := max T₀ 1
  have J'_pos : 0 < max J 1 := lt_max_of_lt_right one_pos
  have D_pos := law.D_pos
  have k_pos := law.links_pos
  have long_nonneg : 0 ≤ |R| + 2 * |thick| := by positivity
  set long := |R| + 2 * |thick|
  have share_nonneg : 0 ≤ T / (thin / 10) := by positivity
  refine ⟨2 + T / (thin / 10) + T + 2 * long, by positivity,
    min (T⁻¹ * min 1 (law.D / T)) (min (((N + 1 : ℕ) : ℝ) * law.links.k)⁻¹ (max J 1)⁻¹),
    by positivity, fun now same within j => ?_⟩
  subst same
  have half_le (b : κ) : |(now.rod b).L / 2| ≤ long ∧ |(now.rod b).l / 2| ≤ long := by
    obtain ⟨-, -, ⟨l_nonneg, l_le⟩, -, r_le⟩ := within.place_mem b
    change 0 ≤ (now.rod b).l at l_nonneg
    change (now.rod b).l ≤ R at l_le
    change (now.rod b).r ≤ thick at r_le
    have r_pos := (now.rod b).r_pos
    have := le_abs_self R
    have := le_abs_self thick
    rw [Rod.L, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    constructor <;> simp only [long] <;> linarith
  rcases j with j | ⟨⟨c, up⟩ | p, axis⟩
  · obtain ⟨-, gap, stiff⟩ := T₀_le now rfl within.place_mem j (Classical.choice ⟨by
      rcases j with ⟨p, _⟩ | ⟨c, _⟩
      exacts [p.1.1, c]⟩)
    exact ⟨(min_le_left _ _).trans (le_recoveredCompliance (isSound_touchAt j).k_pos
      (stiff.trans T_le) (gap.trans T_le) D_pos), isRowWithin_touch (T := T) thin_pos j
        (fun b => (within.place_mem b).2.2.2.1)
        (fun b => (T₀_le now rfl within.place_mem j b).1.imp_right (·.trans T_le))
        (by linarith) (by linarith) (by linarith)⟩
  · have count_pos : 0 < linkCount (now.bound c up) :=
      Nat.cast_pos.mpr (lt_max_of_lt_right one_pos)
    refine ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) k_pos.le)),
        isRowWithin_link c up axis (half_le c).2 (by linarith) (by linarith)⟩
    exact max_le ((within.bound_le c up).trans (Nat.le_succ N)) (Nat.succ_pos N)
  · exact ⟨((min_le_right _ _).trans (min_le_right _ _)).trans (inv_anti₀ (law.joint_pos _ _)
      ((J_le p.1).trans (le_max_left _ _))),
        isRowWithin_joint p axis (fun b => (half_le b).1) (by linarith) (by linarith)⟩

omit [Fintype κ] [LinearOrder κ] in
/-- **What the links of a cell do to it has a bound**, for at most `N` at each pole. -/
private theorem norm_pull_le (links : LinkLaw) {n : Bool → ℕ} (few : ∀ up, n up ≤ N) (a : Bool → ℝ³)
    {x : RodPlace ℝ³} (within : x ∈ rodsWithin ℝ³ thin thick R) :
    ‖links.pull n a x‖ ≤ 2 * (N * links.strength) * (1 + |R|) := by
  have strength_nonneg := links.strength_nonneg
  have link (up : Bool) : ‖(n up : ℝ) • links.force (a up) x up‖ ≤ N * links.strength := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr (few up)) (LinkLaw.norm_force_le _ _ _) (norm_nonneg _)
      (Nat.cast_nonneg _)
  have P_nonneg : 0 ≤ N * links.strength := by positivity
  have R_nonneg := abs_nonneg R
  rw [pull_eq]
  revert link P_nonneg
  generalize (N : ℝ) * links.strength = P
  intro link P_nonneg
  have sum_le {F : Type} [NormedAddCommGroup F] (part : Bool → F) (most : ℝ)
      (part_le : ∀ up, ‖part up‖ ≤ most) (most_le : most ≤ P * (1 + |R|)) :
      ‖∑ up, part up‖ ≤ 2 * P * (1 + |R|) := by
    rw [Fintype.sum_bool]
    exact (norm_add_le_of_le (part_le true) (part_le false)).trans (by linarith)
  have side (up : Bool) : |poleSide up| = 1 := by cases up <;> simp [poleSide]
  have base : P ≤ P * (1 + |R|) := le_mul_of_one_le_right P_nonneg (by linarith)
  refine max_le (sum_le _ P link base) (max_le ?_ ?_)
  · refine sum_le (fun up => (poleSide up * (x.2.2.1 / 2)) • (n up : ℝ) • links.force (a up) x up)
      (|R| * P) (fun up => ?_) (by linarith)
    rw [norm_smul]
    refine mul_le_mul ?_ (link up) (norm_nonneg _) R_nonneg
    obtain ⟨-, -, ⟨l_nonneg, l_le⟩, -⟩ := within
    rw [norm_mul, Real.norm_eq_abs, side, one_mul, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  · refine sum_le (fun up => -(1 / 2 * (poleSide up * ⟪(n up : ℝ) • links.force (a up) x up,
      x.2.1⟫))) P (fun up => ?_) base
    have work := (abs_real_inner_le_norm ((n up : ℝ) • links.force (a up) x up) x.2.1).trans
      ((mul_le_of_le_one_right (norm_nonneg _) within.2.1).trans (link up))
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, side, one_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans work

/-- **What the springs do to a colony within a region has bounds.** -/
private theorem exists_push_le (law : ColonyLaw S) (thin_pos : 0 < thin)
    (regular : law.contacts.IsRegular thin thick) (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N → ∀ b,
      ‖(law.push now b).F‖ ≤ B ∧ ‖(law.push now b).Q‖ ≤ B ∧ |(law.push now b).load| ≤ B := by
  let R' := max R (2 * (N * law.links.strength) * (1 + |R|))
  have steady := law.contacts.isSteady_on thin_pos regular R' who
  choose F F_le using fun b => (steady b).1.bounded
  choose Q Q_le using fun b => (steady b).2.1.bounded
  choose L L_le using fun b => (steady b).2.2.1.bounded
  obtain ⟨A, A_le⟩ := Finite.exists_le F
  obtain ⟨B, B_le⟩ := Finite.exists_le Q
  obtain ⟨C, C_le⟩ := Finite.exists_le L
  refine ⟨max (max A B) (max C 0), le_max_of_le_right (le_max_right _ _),
    fun now same within b => ?_⟩
  subst same
  have within' : now.place ∈ coloniesWithin κ thin thick R' := fun b => by
    obtain ⟨x, p, ⟨l_nonneg, l_le⟩, r⟩ := within.place_mem b
    exact ⟨x.trans (le_max_left _ _), p, ⟨l_nonneg, l_le.trans (le_max_left _ _)⟩, r⟩
  have here : (now.place, law.links.pull (now.bound b) (now.anchor b) (now.place b)) ∈
      coloniesWithin κ thin thick R' ×ˢ {a : Pull | ‖a‖ ≤ R'} :=
    ⟨within', (norm_pull_le law.links (within.bound_le b) _ (within.place_mem b)).trans
      (le_max_right _ _)⟩
  exact ⟨((F_le b _ here).trans (A_le b)).trans ((le_max_left _ _).trans (le_max_left _ _)),
    ((Q_le b _ here).trans (B_le b)).trans ((le_max_right _ _).trans (le_max_left _ _)),
    ((L_le b _ here).trans (C_le b)).trans ((le_max_left _ _).trans (le_max_right _ _))⟩

omit [Fintype κ] [LinearOrder κ] in
/-- **What resists a cell has a floor** in a region, and so has the time that it takes to yield. -/
private theorem exists_floor (law : ColonyLaw S) (thin_pos : 0 < thin) : ∃ m, 0 ≤ m ∧
    ∀ {κ : Type} [Fintype κ] [LinearOrder κ] {R : ℝ} {N : ℕ} (now : ColonyNow S κ),
      now.IsWithin thin thick R N → ∀ b,
        (∀ F, ‖(law.resistance now b).moved F‖ ≤ m * ‖F‖) ∧
        (∀ F, ‖(law.resistance now b).turned (torqueOf (now.rod b).p F)‖ ≤ m * ‖F‖) ∧
        (law.delay now b)⁻¹ ≤ m := by
  have μ_pos := law.μ_pos
  have K_pos := law.K_pos
  have least_pos : 0 < Real.pi * law.μ * thin / 5 := by positivity
  set least := Real.pi * law.μ * thin / 5
  have turns_pos : 0 < Real.pi * law.μ * thin ^ 3 / 8 := by positivity
  have yields_pos : 0 < least * (2 * thin) / (12 * law.K) := by positivity
  refine ⟨3 * least⁻¹ + (Real.pi * law.μ * thin ^ 3 / 8)⁻¹ + (least * (2 * thin) / (12 * law.K))⁻¹,
    by positivity, fun {κ} _ _ {R N} now within b => ?_⟩
  obtain ⟨rubs, along, across, -⟩ := drags_ge (S := Set.univ) (x := fun _ : ℝ => now.place b)
    (g := fun _ => law.push now b) (c := fun _ => now.crowd b) μ_pos thin_pos
      (fun _ _ => within.place_mem b) (fun _ _ => now.crowd_nonneg b) law.friction_nonneg 0 trivial
  have least_inv := inv_pos.mpr least_pos
  have turns_inv := inv_pos.mpr turns_pos
  have yields_inv := inv_pos.mpr yields_pos
  refine ⟨fun F => ?_, fun F => ?_, ?_⟩
  · have slow {ζ : ℝ} (ζ_ge : least ≤ ζ) :
        1 / (rubbing law.friction (now.place b) (law.push now b) + ζ) ∈ Set.Icc 0 least⁻¹ := by
      refine ⟨one_div_nonneg.mpr (by linarith), ?_⟩
      rw [one_div]
      exact inv_anti₀ least_pos (by linarith)
    refine (norm_axial_le (now.rod b).unit_p.le (slow along) (slow across) F).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg F)
  · obtain ⟨slow_nonneg, slow⟩ := one_div_tumbling_le μ_pos law.friction_nonneg thin_pos
      (within.place_mem b) (now.crowd_nonneg b) (law.push now b)
    have torque_le := (norm_torqueOf_le (now.rod b).p F).trans_eq
      (by rw [(now.rod b).unit_p, one_mul])
    rw [show (now.rod b).p = (law.resistance now b).p from rfl, Resistance.turned_torqueOf,
      norm_smul]
    change ‖1 / (rubbing law.friction (now.place b) (law.push now b) * _ / 12 + _)‖ * _ ≤ _
    refine (mul_le_mul ((Real.norm_of_nonneg slow_nonneg).trans_le slow) torque_le
      (norm_nonneg _) turns_inv.le).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg F)
  · have wide : 2 * thin ≤ (now.rod b).l + 2 * (now.rod b).r := by
      have : thin ≤ (now.rod b).r := (within.place_mem b).2.2.2.1
      linarith [(now.rod b).l_nonneg]
    have drag_pos : 0 < alongIn law.μ (now.rod b).l (now.rod b).r (now.crowd b) :=
      least_pos.trans_le along
    have : least * (2 * thin) / (12 * law.K) ≤ law.delay now b := by
      unfold delay yieldDelay
      gcongr
      exact along
    exact (inv_anti₀ yields_pos this).trans (by linarith)

/-- **The rate at which the springs press a cell shorter has a bound.** -/
private theorem abs_press_push_le {now : ColonyNow S κ} {P m : ℝ} (b : κ)
    (within : now.IsWithin thin thick R N) (load_le : |(law.push now b).load| ≤ P)
    (delay : (law.delay now b)⁻¹ ≤ m) :
    |law.presses now b| ≤
      m * (|R| * P / law.K + |R|) := by
  have K_pos := law.K_pos
  have delay_nonneg := (inv_pos.mpr (law.delay_pos now b)).le
  change |((now.rod b).l * (law.push now b).load / law.K - now.C b) / law.delay now b| ≤ _
  rw [div_eq_inv_mul, abs_mul, abs_of_nonneg delay_nonneg]
  refine mul_le_mul delay ((abs_sub _ _).trans (add_le_add ?_ ((within.C_le b).trans
    (le_abs_self R)))) (abs_nonneg _) (delay_nonneg.trans delay)
  have l_le : (now.rod b).l ≤ |R| := (within.place_mem b).2.2.1.2.trans (le_abs_self R)
  rw [abs_div, abs_of_pos K_pos, abs_mul, abs_of_nonneg (now.rod b).l_nonneg]
  gcongr

/-- **So has the velocity that they give it.** -/
private theorem norm_velocity_spring_le {now : ColonyNow S κ} {P m h : ℝ} (b : κ) (h_pos : 0 < h)
    (within : now.IsWithin thin thick R N) (P_nonneg : 0 ≤ P) (m_nonneg : 0 ≤ m)
    (F_le : ‖(law.push now b).F‖ ≤ P)
    (moved : ∀ F, ‖(law.resistance now b).moved F‖ ≤ m * ‖F‖) :
    ‖(law.colony now h_pos).velocity (law.spring now) b‖ ≤ m * P + 3 * |R| := by
  rw [velocity_spring, drifts]
  split_ifs
  · rw [norm_zero]
    positivity
  have still : drift law.μ law.friction (now.crowd b) (now.place b) 0 (law.push now b) =
      (law.resistance now b).moved (law.push now b).F := by
    unfold drift
    rw [pull_zero, add_zero]
    rfl
  have carried := norm_drift_le_add (x := now.place b) law.μ_pos law.friction_nonneg
    (now.rod b).unit_p (now.rod b).l_nonneg (now.rod b).r_pos (now.crowd_nonneg b) (now.w b)
      (law.push now b)
  rw [still] at carried
  have := (moved (law.push now b).F).trans (mul_le_mul_of_nonneg_left F_le m_nonneg)
  linarith [within.w_le b, le_abs_self R]

/-- **And the angular velocity.** -/
private theorem norm_angularVelocity_spring_le {now : ColonyNow S κ} {P m h : ℝ} (b : κ)
    (h_pos : 0 < h) (within : now.IsWithin thin thick R N) (P_nonneg : 0 ≤ P) (m_nonneg : 0 ≤ m)
    (Q_le : ‖(law.push now b).Q‖ ≤ P)
    (turned : ∀ F, ‖(law.resistance now b).turned (torqueOf (now.rod b).p F)‖ ≤ m * ‖F‖) :
    ‖(law.colony now h_pos).angularVelocity (law.spring now) b‖ ≤ m * P + 3 * |R| := by
  rw [Colony.angularVelocity, torque_spring]
  change ‖(if now.fixed b then 0 else (law.resistance now b).turned) _ +
    (if now.fixed b then 0 else (law.resistance now b).turned _)‖ ≤ _
  split_ifs
  · rw [LinearMap.zero_apply, add_zero, norm_zero]
    positivity
  refine norm_add_le_of_le ((turned _).trans (mul_le_mul_of_nonneg_left Q_le m_nonneg)) ?_
  refine ((law.resistance now b).norm_turned_tumble_le _).trans
    ((norm_jefferyRate_le _ _ (now.rod b).unit_p.le).trans ?_)
  linarith [within.G_le b, le_abs_self R]

/-- **The springs move a colony within a region at bounded speeds.** -/
private theorem exists_motion_le (law : ColonyLaw S) (thin_pos : 0 < thin)
    (regular : law.contacts.IsRegular thin thick) (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N → ∀ b,
      |law.presses now b| ≤ B ∧
      ∀ {h : ℝ} (h_pos : 0 < h), h ≤ 1 →
        ‖(law.colony now h_pos).velocity (law.spring now) b‖ ≤ B ∧
        ‖(law.colony now h_pos).angularVelocity (law.spring now) b‖ ≤ B ∧
        |(law.colony now h_pos).lengthRate (law.spring now) b| ≤ B := by
  obtain ⟨P, P_nonneg, P_le⟩ := exists_push_le law thin_pos regular who R N
  obtain ⟨m, m_nonneg, floor⟩ := exists_floor law thin_pos
  have K_pos := law.K_pos
  have R_nonneg := abs_nonneg R
  have E_nonneg : 0 ≤ m * (|R| * P / law.K + |R|) := by positivity
  refine ⟨m * P + 3 * |R| + |R| + (1 + m) * (m * (|R| * P / law.K + |R|)), by positivity,
    fun now same within b => ?_⟩
  obtain ⟨F_le, Q_le, load_le⟩ := P_le now same within b
  obtain ⟨moved, turned, delay⟩ := floor now within b
  have pressed := abs_press_push_le b within load_le delay
  set E := m * (|R| * P / law.K + |R|)
  have delay_nonneg := (inv_pos.mpr (law.delay_pos now b)).le
  have mP_nonneg : 0 ≤ m * P := by positivity
  have mE_nonneg : 0 ≤ m * E := by positivity
  refine ⟨pressed.trans (by linarith), fun {h} h_pos h_le => ⟨?_, ?_, ?_⟩⟩
  · exact (norm_velocity_spring_le b h_pos within P_nonneg m_nonneg F_le moved).trans (by linarith)
  · exact (norm_angularVelocity_spring_le b h_pos within P_nonneg m_nonneg Q_le turned).trans
      (by linarith)
  have near := law.abs_press_spring_sub_le (now := now) h_pos b
  have load := load_spring (law := law) (now := now) h_pos b
  have load_nonneg : 0 ≤ (law.push now b).load := le_max_left _ _
  have grows : |now.ρ b * law.response (law.push now b).load| ≤ |R| := by
    rw [abs_mul, abs_of_nonneg (now.ρ_nonneg b),
      abs_of_nonneg (law.response.nonneg _ load_nonneg)]
    exact (mul_le_of_le_one_right (now.ρ_nonneg b) (law.response.le_one _ load_nonneg)).trans
      ((within.ρ_le b).trans (le_abs_self R))
  have late : h / law.delay now b * |law.presses now b| ≤ m * E := by
    rw [div_eq_mul_inv]
    refine mul_le_mul ?_ pressed (abs_nonneg _) m_nonneg
    exact (mul_le_of_le_one_left delay_nonneg h_le).trans delay
  rw [← load] at grows
  -- a cell without a length does not yield
  have yields : (law.colony now h_pos).elastic b * ((law.colony now h_pos).load (law.spring now) b -
      (law.colony now h_pos).held b) = 0 ∨ (law.colony now h_pos).elastic b *
        ((law.colony now h_pos).load (law.spring now) b - (law.colony now h_pos).held b) =
          (law.colony now h_pos).elastic b * (law.colony now h_pos).load (law.spring now) b -
            recoveryRate (now.C b) h (law.delay now b) := by
    rcases eq_or_ne (now.rod b).l 0 with none | some
    · left
      change yieldPerLoad (now.rod b).l _ _ _ * _ = 0
      rw [none, yieldPerLoad, zero_div, zero_mul]
    · right
      rw [mul_sub]
      exact congrArg (_ - ·) (yieldPerLoad_mul_heldLoad some K_pos.ne')
  change |now.ρ b * law.response ((law.colony now h_pos).load (law.spring now) b) - _| ≤ _
  have parts := abs_le.mp (near.trans late)
  have whole := abs_le.mp pressed
  have growth := abs_le.mp grows
  rcases yields with same | same <;> rw [same] <;> refine abs_le.mpr ⟨?_, ?_⟩ <;>
    linarith [parts.1, parts.2, whole.1, whole.2, growth.1, growth.2]

/-- **A colony within a region has the bounds** that its springs need. -/
private theorem exists_isBounded (law : ColonyLaw S) (thin_pos : 0 < thin)
    (regular : law.contacts.IsRegular thin thick)
    (answers : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' →
      |law.response F - law.response F'| ≤ K * |F - F'|)
    (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∃ c₀ > 0, ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N →
      ∀ {h : ℝ} (h_pos : 0 < h), h ≤ 1 →
        (law.colony now h_pos).IsBounded (law.spring now) A c₀ := by
  obtain ⟨B, B_nonneg, c₀, c₀_pos, rows⟩ := exists_row_le law thin_pos who R N
  obtain ⟨M, M_nonneg, motion⟩ := exists_motion_le law thin_pos regular who R N
  obtain ⟨m, m_nonneg, floor⟩ := exists_floor law thin_pos
  obtain ⟨K, K_nonneg, follows⟩ := answers
  have K_pos := law.K_pos
  have R_nonneg := abs_nonneg R
  have one : 0 ≤ Fintype.card κ * (3 * (B * M)) := by positivity
  have two : 0 ≤ m * B := by positivity
  have three : 0 ≤ |R| * K := by positivity
  have four : 0 ≤ |R| / law.K * m := by positivity
  refine ⟨Fintype.card κ * (3 * (B * M)) + m * B + B + |R| * K + |R| / law.K * m, by positivity,
    c₀, c₀_pos, fun now same within h h_pos h_le => ?_⟩
  refine
    { stiff := fun j => (rows now same within j).1
      opening_le := fun j => ?_
      moved_le := fun j b => ?_
      turned_le := fun j b => ?_
      lever_le := fun j b => ((rows now same within j).2 b).2.2.trans (by linarith)
      answers := fun b F F' F_nonneg F'_nonneg => ?_
      elastic_le := fun b => ?_ }
  · refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (3 * (B * M)) fun b _ => ?_).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ]))) (by linarith)
    obtain ⟨force, ⟨arm, torque_eq, arm_le⟩, lever⟩ := (rows now same within j).2 b
    obtain ⟨v, ω, rate⟩ := (motion now same within b).2 h_pos h_le
    have torque : ‖(law.row now j).torque b‖ ≤ B := by
      rw [torque_eq]
      refine (norm_torqueOf_le _ _).trans ?_
      rwa [(now.rod b).unit_p, one_mul]
    have first := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul force v (norm_nonneg _) B_nonneg)
    have second := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul torque ω (norm_nonneg _) B_nonneg)
    have third := (abs_mul _ _).trans_le (mul_le_mul lever rate (abs_nonneg _) B_nonneg)
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add first second))
      third).trans_eq (by ring))
  · change ‖(if now.fixed b then 0 else (law.resistance now b).moved) _‖ ≤ _
    split_ifs
    · rw [LinearMap.zero_apply, norm_zero]
      positivity
    · refine ((floor now within b).1 _).trans ((mul_le_mul_of_nonneg_left
        ((rows now same within j).2 b).1 m_nonneg).trans (by linarith))
  · change ‖(if now.fixed b then 0 else (law.resistance now b).turned) _‖ ≤ _
    split_ifs
    · rw [LinearMap.zero_apply, norm_zero]
      positivity
    · obtain ⟨-, ⟨arm, torque_eq, arm_le⟩, -⟩ := (rows now same within j).2 b
      change ‖(law.resistance now b).turned ((law.row now j).torque b)‖ ≤ _
      rw [torque_eq]
      exact ((floor now within b).2.1 _).trans
        ((mul_le_mul_of_nonneg_left arm_le m_nonneg).trans (by linarith))
  · change |now.ρ b * law.response F - now.ρ b * law.response F'| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (now.ρ_nonneg b)]
    refine (mul_le_mul ((within.ρ_le b).trans (le_abs_self R)) (follows F F' F_nonneg F'_nonneg)
      (abs_nonneg _) R_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have delay_pos := law.delay_pos now b
    have l_le : (now.rod b).l ≤ |R| := (within.place_mem b).2.2.1.2.trans (le_abs_self R)
    change yieldPerLoad (now.rod b).l law.K h (law.delay now b) ≤ _
    rw [yieldPerLoad, ← div_div, div_eq_mul_inv]
    refine (mul_le_mul (div_le_div_of_nonneg_right l_le K_pos.le)
      ((inv_anti₀ delay_pos (by linarith)).trans (floor now within b).2.2)
        (by positivity) (by positivity)).trans (by linarith)

/-- **A solve of a substep** of length `h` stops at the multipliers `g`, for a test of the length
`δ`. The joints between cells are loose in it. -/
def Solves (law : ColonyLaw S) (now : ColonyNow S κ) {h : ℝ} (h_pos : 0 < h) (δ : ℝ)
    (g : Contact κ law ⊕ Group now × Fin 3 → ℝ) : Prop :=
  (law.colony now h_pos).IsStopped (fun group => group.isRight = true) g δ

omit [Fintype κ] in
/-- Every row is a spring. -/
private theorem compliance_pos (law : ColonyLaw S) (now : ColonyNow S κ) :
    ∀ j, 0 < (law.row now j).compliance
  | .inl j => recoveredCompliance_pos (inv_pos.mpr (isSound_touchAt j).k_pos) law.D_pos
  | .inr (.inl _, _) => inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (lt_max_of_lt_right one_pos))
      law.links_pos)
  | .inr (.inr _, _) => inv_pos.mpr (law.joint_pos _ _)

/-- **Every colony has multipliers at which a solve stops**, for a test of any length. -/
theorem exists_solves (law : ColonyLaw S) (continuous : ContinuousOn law.response (Set.Ici 0))
    (now : ColonyNow S κ) {h : ℝ} (h_pos : 0 < h) {δ : ℝ} (δ_nonneg : 0 ≤ δ) :
    ∃ g, law.Solves now h_pos δ g :=
  Colony.exists_isStopped _ _ (law.compliance_pos now) (fun _ => continuous) δ_nonneg

/-- What stops a solve stops one with a longer test. -/
theorem Solves.mono {now : ColonyNow S κ} {h δ δ' : ℝ} {h_pos : 0 < h}
    {g : Contact κ law ⊕ Group now × Fin 3 → ℝ} (solves : law.Solves now h_pos δ g)
    (le : δ ≤ δ') : law.Solves now h_pos δ' g where
  pulls := solves.pulls
  closed j := (neg_le_neg le).trans (solves.closed j)
  shut j pulls := (solves.shut j pulls).trans le
  rests group held := by
    obtain ⟨carries, a, a_pos, soft, moved⟩ := solves.rests group held
    exact ⟨carries, a, a_pos, soft, moved.trans (mul_le_mul_of_nonneg_left le a_pos.le)⟩
  meets group free := (solves.meets group free).trans le

/-- **The joints hold** but for `ε`: none is pulled further past its strength than that. -/
def Holds (law : ColonyLaw S) (now : ColonyNow S κ) (ε : ℝ) : Prop :=
  ∀ b, law.contacts.past now.who now.place b ≤ ε

omit [LinearOrder κ] in
/-- So its tension is at most that much more than its strength. -/
theorem Holds.tension_le {now : ColonyNow S κ} {ε : ℝ} (holds : law.Holds now ε)
    (p : JoinOf fun b => (now.who b).2) :
    (law.jointAt now p).tension (now.both p) ≤ (law.jointAt now p).strength + ε := by
  have most := (Finset.le_sup' (fun j => if (now.who p.1.1).2.Joins (now.who j).2 then
    (law.contacts.joint (now.who p.1.1).1 (now.who j).1).tension (now.place p.1.1, now.place j) -
      (law.contacts.joint (now.who p.1.1).1 (now.who j).1).strength else -1)
        (Finset.mem_univ p.1.2)).trans (holds p.1.1)
  simp only [ite_eq_left p.2] at most
  linarith

/-- **How a cell moves** under the multipliers `g` of a substep of length `h`: its velocity, the
turn of its axis, how fast its length at rest grows, and how fast its load presses it shorter, less
how fast its compression recovers. -/
noncomputable def motion (law : ColonyLaw S) (now : ColonyNow S κ) {h : ℝ} (h_pos : 0 < h)
    (g : Contact κ law ⊕ Group now × Fin 3 → ℝ) (b : κ) : ℝ³ × ℝ³ × ℝ × ℝ :=
  let colony := law.colony now h_pos
  (colony.velocity g b, torqueOf (colony.angularVelocity g b) (now.rod b).p,
    now.ρ b * law.response (colony.load g b),
    colony.elastic b * colony.load g b - recoveryRate (now.C b) h (law.delay now b))

section Parts

variable (law : ColonyLaw S) (now : ColonyNow S κ) {h : ℝ} (h_pos : 0 < h)
  (g : Contact κ law ⊕ Group now × Fin 3 → ℝ) (b : κ)

/-- **The angular velocity of a cell** under the multipliers `g`. -/
noncomputable def spin : ℝ³ := (law.colony now h_pos).angularVelocity g b

/-- **How fast its load makes its length yield**, but for what the compression recovers. -/
noncomputable def yielding : ℝ :=
  (law.colony now h_pos).elastic b * (law.colony now h_pos).load g b

/-- The turn of an axis is what the angular velocity makes of it. -/
theorem motion_turns : (law.motion now h_pos g b).2.1 =
    torqueOf (law.spin now h_pos g b) (now.rod b).p :=
  rfl

/-- A cell is pressed shorter by what yields, less what recovers. -/
theorem motion_presses : (law.motion now h_pos g b).2.2.2 =
    law.yielding now h_pos g b - recoveryRate (now.C b) h (law.delay now b) :=
  rfl

/-- No load makes a cell shrink. -/
theorem motion_grows_nonneg : 0 ≤ (law.motion now h_pos g b).2.2.1 :=
  mul_nonneg (now.ρ_nonneg b) (LoadResponse.nonneg _ _ (le_max_right _ _))

/-- Nor does one make it longer. -/
theorem yielding_nonneg : 0 ≤ law.yielding now h_pos g b :=
  mul_nonneg ((law.colony now h_pos).elastic_nonneg b) (le_max_right _ _)

end Parts

/-- **How it moves by the model.** -/
noncomputable def rate (law : ColonyLaw S) (now : ColonyNow S κ) (b : κ) : ℝ³ × ℝ³ × ℝ × ℝ :=
  (law.drifts now b, law.turns now b, law.grows now b, law.presses now b)

/-- **The solves of a colony within a region give nearly the rate of the model**: how a cell moves
in a substep of length `h` differs from it by at most `A (h + δ + ε)`, if the solve stops by a test
of the length `δ` and the joints hold but for `ε`. -/
def IsNearRate (law : ColonyLaw S) (who : κ → S × Tips) (thin thick R : ℝ) (N : ℕ) (A : ℝ) : Prop :=
  ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N →
    ∀ {h δ ε : ℝ} (h_pos : 0 < h), h ≤ 1 → 0 ≤ δ → 0 ≤ ε → law.Holds now ε →
      ∀ {g : Contact κ law ⊕ Group now × Fin 3 → ℝ}, law.Solves now h_pos δ g → ∀ b,
        ‖law.motion now h_pos g b - law.rate now b‖ ≤ A * (h + δ + ε)

omit [Fintype κ] in
/-- **A joint that is past its strength by `ε` has a spring that is short by `ε / k`** of what would
hold it. -/
private theorem norm_gap_sub_le (joint : JointLaw) (k_pos : 0 < joint.k) {ε : ℝ} (ε_nonneg : 0 ≤ ε)
    {q : RodPlace ℝ³ × RodPlace ℝ³} (holds : joint.tension q ≤ joint.strength + ε) :
    ‖JointLaw.gap q - joint.k⁻¹ • joint.force q‖ ≤ joint.k⁻¹ * ε := by
  have inv_nonneg := (inv_pos.mpr k_pos).le
  have split : JointLaw.gap q - joint.k⁻¹ • joint.force q =
      joint.k⁻¹ • (joint.k • JointLaw.gap q - joint.force q) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ k_pos.ne', one_smul]
  rw [split, norm_smul, Real.norm_of_nonneg inv_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ inv_nonneg
  have size : ‖joint.k • JointLaw.gap q‖ = joint.tension q := by
    rw [norm_smul, Real.norm_of_nonneg k_pos.le, JointLaw.tension]
  rw [JointLaw.force]
  rcases le_or_gt ‖joint.k • JointLaw.gap q‖ joint.strength with inside | outside
  · rwa [heldInBall_eq inside, sub_self, norm_zero]
  · have pos := joint.strength_nonneg.trans_lt outside
    have share : joint.strength * ‖joint.k • JointLaw.gap q‖⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ pos).mpr (by rw [one_mul]; exact outside.le)
    rw [heldInBall, min_eq_right share]
    generalize joint.k • JointLaw.gap q = v at *
    have cut : v - (joint.strength * ‖v‖⁻¹) • v = (1 - joint.strength * ‖v‖⁻¹) • v := by module
    rw [cut, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
      inv_mul_cancel_right₀ pos.ne']
    linarith

omit [Fintype κ] in
/-- The rows of a colony within a region push with bounds. -/
private theorem row_le {now : ColonyNow S κ} {B : ℝ} {j : Contact κ law ⊕ Group now × Fin 3}
    (within : IsRowWithin now (law.row now j) B) (b : κ) :
    ‖(law.row now j).force b‖ ≤ B ∧ ‖(law.row now j).torque b‖ ≤ B := by
  obtain ⟨force, ⟨arm, torque_eq, arm_le⟩, -⟩ := within b
  refine ⟨force, ?_⟩
  rw [torque_eq]
  refine (norm_torqueOf_le _ _).trans ?_
  rwa [(now.rod b).unit_p, one_mul]

/-- **The multipliers at which a solve stops are near the springs of the model**, for all colonies
within a region. -/
private theorem exists_solves_near (law : ColonyLaw S) (thin_pos : 0 < thin)
    (regular : law.contacts.IsRegular thin thick)
    (answers : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' →
      |law.response F - law.response F'| ≤ K * |F - F'|)
    (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N →
      ∀ {h δ ε : ℝ} (h_pos : 0 < h), h ≤ 1 → 0 ≤ δ → 0 ≤ ε → law.Holds now ε →
        ∀ {g : Contact κ law ⊕ Group now × Fin 3 → ℝ}, law.Solves now h_pos δ g →
          ∀ j, |g j - law.spring now j| ≤ C * (h + δ + ε) := by
  obtain ⟨A, A_nonneg, c₀, c₀_pos, bounded⟩ := exists_isBounded law thin_pos regular answers who R N
  obtain ⟨B, B_nonneg, _, _, rows⟩ := exists_row_le law thin_pos who R N
  obtain ⟨J, J_le⟩ := Finite.exists_le fun p : κ × κ =>
    (law.contacts.joint (who p.1).1 (who p.2).1).k⁻¹
  let n : ℝ := Fintype.card (Contact κ law ⊕ (κ × Bool ⊕ JoinOf fun b => (who b).2) × Fin 3)
  have n_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let P := Colony.stoppingFactor n (Fintype.card κ) A B c₀
  have P_nonneg : 0 ≤ P := by
    simp only [P, Colony.stoppingFactor]
    positivity
  refine ⟨n * (A + |J| + P) / c₀ + c₀⁻¹, by positivity,
    fun now same within h δ ε h_pos h_le δ_nonneg ε_nonneg holds g solution j => ?_⟩
  subst same
  have near := Colony.abs_sub_le_of_isStopped (bounded now rfl within h_pos h_le) c₀_pos
    (fun j => row_le (rows now rfl within j).2) h_le solution δ_nonneg
      (by positivity : 0 ≤ |J| * ε) (isSprings_spring h_pos) (by
    rintro (e | p) loose axis
    · exact absurd loose (by simp)
    · have short := norm_gap_sub_le (law.jointAt now p) (law.joint_pos _ _) ε_nonneg
        (holds.tension_le p)
      have part := (PiLp.norm_apply_le _ axis).trans short
      refine le_trans (le_of_eq_of_le ?_ part) (mul_le_mul_of_nonneg_right
        ((J_le p.1).trans (le_abs_self J)) ε_nonneg)
      change |JointLaw.gap (now.both p) axis + (law.jointAt now p).k⁻¹ *
        -(law.jointAt now p).force (now.both p) axis| = |JointLaw.gap (now.both p) axis -
          (law.jointAt now p).k⁻¹ * (law.jointAt now p).force (now.both p) axis|
      rw [mul_neg, sub_eq_add_neg]) j
  have first : h * A + |J| * ε + P * δ ≤ (A + |J| + P) * (h + δ + ε) := by
    have J_nonneg := abs_nonneg J
    nlinarith [mul_nonneg A_nonneg δ_nonneg, mul_nonneg A_nonneg ε_nonneg,
      mul_nonneg J_nonneg h_pos.le, mul_nonneg J_nonneg δ_nonneg, mul_nonneg P_nonneg h_pos.le,
      mul_nonneg P_nonneg ε_nonneg]
  have second : δ ≤ h + δ + ε := by linarith
  calc _ ≤ n * (h * A + |J| * ε + P * δ) / c₀ + c₀⁻¹ * δ := near
    _ ≤ n * ((A + |J| + P) * (h + δ + ε)) / c₀ + c₀⁻¹ * (h + δ + ε) := by gcongr
    _ = _ := by ring

/-- **A short substep moves a colony at nearly the rate of the model.** For all colonies within a
region one multiple of its length `h`, of the length `δ` at which its solve stops, and of how far
its joints are past their strength bounds how far off are the velocity of each cell, the turn of its
axis, its growth under the load, and the rate at which this presses it shorter. -/
theorem exists_near_rate (law : ColonyLaw S) (thin_pos : 0 < thin)
    (regular : law.contacts.IsRegular thin thick)
    (answers : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' →
      |law.response F - law.response F'| ≤ K * |F - F'|)
    (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ law.IsNearRate who thin thick R N A := by
  obtain ⟨A, A_nonneg, c₀, c₀_pos, bounded⟩ := exists_isBounded law thin_pos regular answers who R N
  obtain ⟨M, M_nonneg, motion⟩ := exists_motion_le law thin_pos regular who R N
  obtain ⟨m, m_nonneg, floor⟩ := exists_floor law thin_pos
  obtain ⟨E, E_nonneg, solves⟩ := exists_solves_near law thin_pos regular answers who R N
  let n : ℝ := Fintype.card (Contact κ law ⊕ (κ × Bool ⊕ JoinOf fun b => (who b).2) × Fin 3)
  have n_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let C := n * (A * E)
  have C_nonneg : 0 ≤ C := by positivity
  refine ⟨C + A * C + m * M, by positivity,
    fun now same within h δ ε h_pos h_le δ_nonneg ε_nonneg holds g solution b => ?_⟩
  subst same
  have here := bounded now rfl within h_pos h_le
  have near := solves now rfl within h_pos h_le δ_nonneg ε_nonneg holds solution
  obtain ⟨v, ω, growth, yielding⟩ := Colony.near_springs here near b
  have total : 0 ≤ h + δ + ε := by positivity
  set D := E * (h + δ + ε) with D_def
  change _ ≤ n * (A * D) at v
  change _ ≤ n * (A * D) at ω
  change _ ≤ A * (n * (A * D)) at growth
  change _ ≤ A * (n * (A * D)) at yielding
  have error : n * (A * D) ≤ C * (h + δ + ε) := le_of_eq (by simp only [D_def, C]; ring)
  have error' : A * (n * (A * D)) ≤ A * C * (h + δ + ε) :=
    (mul_le_mul_of_nonneg_left error A_nonneg).trans_eq (by ring)
  have AC_nonneg : 0 ≤ A * C * (h + δ + ε) := by positivity
  have mM_nonneg : 0 ≤ m * M * (h + δ + ε) := by positivity
  have C_total : 0 ≤ C * (h + δ + ε) := by positivity
  rw [velocity_spring] at v
  refine max_le (v.trans (error.trans (by linarith))) (max_le ?_ (max_le ?_ ?_))
  · change ‖torqueOf ((law.colony now h_pos).angularVelocity g b) (now.rod b).p -
      law.turns now b‖ ≤ _
    rw [← torqueOf_angularVelocity_spring h_pos b]
    have split : torqueOf ((law.colony now h_pos).angularVelocity g b) (now.rod b).p -
        torqueOf ((law.colony now h_pos).angularVelocity (law.spring now) b) (now.rod b).p =
        torqueOf ((law.colony now h_pos).angularVelocity g b -
          (law.colony now h_pos).angularVelocity (law.spring now) b) (now.rod b).p := by
      simp [torqueOf]
    rw [split]
    refine (norm_torqueOf_le _ _).trans ?_
    rw [(now.rod b).unit_p, mul_one]
    exact ω.trans (error.trans (by linarith))
  · rw [load_spring] at growth
    exact growth.trans (error'.trans (by linarith))
  · have late := law.abs_press_spring_sub_le (now := now) h_pos b
    have pressed := (motion now rfl within b).1
    have delay := (floor now within b).2.2
    have delay_nonneg := (inv_pos.mpr (law.delay_pos now b)).le
    have small : h / law.delay now b * |law.presses now b| ≤ m * M * (h + δ + ε) := by
      calc _ ≤ h * m * M := by
            rw [div_eq_mul_inv]
            gcongr
        _ ≤ m * M * (h + δ + ε) := by
          nlinarith [mul_nonneg (mul_nonneg m_nonneg M_nonneg) δ_nonneg,
            mul_nonneg (mul_nonneg m_nonneg M_nonneg) ε_nonneg]
    -- the loads differ, and what the compression recovers does not
    have yielding : |((law.colony now h_pos).elastic b * (law.colony now h_pos).load g b -
        recoveryRate (now.C b) h (law.delay now b)) - ((law.colony now h_pos).elastic b *
          (law.colony now h_pos).load (law.spring now) b -
            recoveryRate (now.C b) h (law.delay now b))| ≤ A * (n * (A * D)) := by
      refine le_of_eq_of_le (congrArg abs ?_) yielding
      ring
    refine (abs_sub_le _ _ _).trans ((add_le_add (yielding.trans error')
      (late.trans small)).trans (by linarith))

/-- **What a solve finds has bounds** for all colonies within a region: how fast it turns a cell,
and how fast its load makes the length of a cell yield, for each unit of the length. -/
theorem exists_solves_le (law : ColonyLaw S) (thin_pos : 0 < thin)
    (regular : law.contacts.IsRegular thin thick)
    (answers : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' →
      |law.response F - law.response F'| ≤ K * |F - F'|)
    (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N →
      ∀ {h δ : ℝ} (h_pos : 0 < h), h ≤ 1 → 0 ≤ δ → δ ≤ 1 → law.Holds now 1 →
        ∀ {g : Contact κ law ⊕ Group now × Fin 3 → ℝ}, law.Solves now h_pos δ g → ∀ b,
          ‖law.spin now h_pos g b‖ ≤ M ∧ law.yielding now h_pos g b ≤ M * (now.rod b).l := by
  obtain ⟨A, A_nonneg, c₀, _, bounded⟩ := exists_isBounded law thin_pos regular answers who R N
  obtain ⟨V, V_nonneg, motion⟩ := exists_motion_le law thin_pos regular who R N
  obtain ⟨P, P_nonneg, push_le⟩ := exists_push_le law thin_pos regular who R N
  obtain ⟨m, m_nonneg, floor⟩ := exists_floor law thin_pos
  obtain ⟨E, E_nonneg, solves⟩ := exists_solves_near law thin_pos regular answers who R N
  have K_pos := law.K_pos
  let n : ℝ := Fintype.card (Contact κ law ⊕ (κ × Bool ⊕ JoinOf fun b => (who b).2) × Fin 3)
  have n_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let far := n * (A * (E * 3))
  have far_nonneg : 0 ≤ far := by positivity
  refine ⟨far + V + m / law.K * (P + far), by positivity,
    fun now same within h δ h_pos h_le δ_nonneg δ_le holds g solution b => ?_⟩
  subst same
  have rest_nonneg : 0 ≤ m / law.K * (P + far) := by positivity
  have here := bounded now rfl within h_pos h_le
  have near (j) : |g j - law.spring now j| ≤ E * 3 :=
    (solves now rfl within h_pos h_le δ_nonneg zero_le_one holds solution j).trans
      (mul_le_mul_of_nonneg_left (by linarith) E_nonneg)
  obtain ⟨-, ω, -, -⟩ := Colony.near_springs here near b
  have ω : _ ≤ far := ω
  unfold spin yielding
  constructor
  · have := norm_le_norm_add_norm_sub' ((law.colony now h_pos).angularVelocity g b)
      ((law.colony now h_pos).angularVelocity (law.spring now) b)
    linarith [((motion now rfl within b).2 h_pos h_le).2.1]
  · have loads : |(law.colony now h_pos).load g b -
        (law.colony now h_pos).load (law.spring now) b| ≤ far := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * (E * 3))
        fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (here.lever_le j b) (near j) (abs_nonneg _) A_nonneg
    rw [load_spring] at loads
    have load_le : (law.colony now h_pos).load g b ≤ P + far := by
      linarith [(abs_le.mp loads).2, (le_abs_self _).trans (push_le now rfl within b).2.2]
    have delay_pos := law.delay_pos now b
    have l_nonneg := (now.rod b).l_nonneg
    have soft : (law.colony now h_pos).elastic b ≤ m / law.K * (now.rod b).l := by
      change yieldPerLoad (now.rod b).l law.K h (law.delay now b) ≤ _
      have : (h + law.delay now b)⁻¹ ≤ m :=
        (inv_anti₀ delay_pos (by linarith)).trans (floor now within b).2.2
      rw [yieldPerLoad, ← div_div, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
    refine (mul_le_mul soft load_le (le_max_right _ _) (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) l_nonneg

/-- **The force that a solve finds in a joint is nearly its tension**, by where the cells are, also
past its strength. So where a run lets a joint go by the force of its solve, it does so where the
model does, but for the length `h` of the substep and that of the test. -/
theorem exists_near_tension (law : ColonyLaw S) (thin_pos : 0 < thin)
    (regular : law.contacts.IsRegular thin thick)
    (answers : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' →
      |law.response F - law.response F'| ≤ K * |F - F'|)
    (who : κ → S × Tips) (R : ℝ) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ now : ColonyNow S κ, now.who = who → now.IsWithin thin thick R N →
      ∀ {h δ : ℝ} (h_pos : 0 < h), h ≤ 1 → 0 ≤ δ → δ ≤ 1 → law.Holds now 1 →
        ∀ {g : Contact κ law ⊕ Group now × Fin 3 → ℝ}, law.Solves now h_pos δ g →
          ∀ p : JoinOf fun b => (now.who b).2,
            |‖groupForce g (.inr p)‖ - (law.jointAt now p).tension (now.both p)| ≤
              A * (h + δ) := by
  obtain ⟨A, A_nonneg, c₀, c₀_pos, bounded⟩ := exists_isBounded law thin_pos regular answers who R N
  obtain ⟨B, B_nonneg, _, _, rows⟩ := exists_row_le law thin_pos who R N
  obtain ⟨E, E_nonneg, solves⟩ := exists_solves_near law thin_pos regular answers who R N
  obtain ⟨J, J_le⟩ := Finite.exists_le fun p : κ × κ =>
    (law.contacts.joint (who p.1).1 (who p.2).1).k
  let n : ℝ := Fintype.card (Contact κ law ⊕ (κ × Bool ⊕ JoinOf fun b => (who b).2) × Fin 3)
  have n_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let P := A + Fintype.card κ * (2 * (B + A * A) * (n * (A * (E * 3))))
  have P_nonneg : 0 ≤ P := by positivity
  refine ⟨|J| * (3 * (1 + P)), by positivity,
    fun now same within h δ h_pos h_le δ_nonneg δ_le holds g solution p => ?_⟩
  subst same
  have near (j) : |g j - law.spring now j| ≤ E * 3 :=
    (solves now rfl within h_pos h_le δ_nonneg zero_le_one holds solution j).trans
      (mul_le_mul_of_nonneg_left (by linarith) E_nonneg)
  have part (axis) := Colony.abs_offset_add_le (bounded now rfl within h_pos h_le)
    (fun j => row_le (rows now rfl within j).2) solution near (group := .inr p) rfl axis
  have k_pos := law.joint_pos (now.who p.1.1).1 (now.who p.1.2).1
  have k_le : (law.jointAt now p).k ≤ |J| := (J_le p.1).trans (le_abs_self J)
  set k := (law.jointAt now p).k
  set v := JointLaw.gap (now.both p)
  -- the spring of the joint, but for the test and the motion
  have whole : ‖v + k⁻¹ • groupForce g (.inr p)‖ ≤ 3 * (δ + h * P) := by
    have most_nonneg : 0 ≤ δ + h * P := by positivity
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have each (axis : Fin 3) :
        ‖(v + k⁻¹ • groupForce g (.inr p)) axis‖ ^ 2 ≤ (δ + h * P) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (part axis) 2
    rw [Fin.sum_univ_three]
    nlinarith [each 0, each 1, each 2, sq_nonneg (δ + h * P)]
  have scaled : k • (v + k⁻¹ • groupForce g (.inr p)) = groupForce g (.inr p) - -(k • v) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ k_pos.ne', one_smul]
    abel
  have tension : (law.jointAt now p).tension (now.both p) = ‖-(k • v)‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg k_pos.le, JointLaw.tension]
  rw [tension]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← scaled, norm_smul, Real.norm_of_nonneg k_pos.le]
  have total : δ + h * P ≤ (1 + P) * (h + δ) := by
    nlinarith [mul_nonneg P_nonneg δ_nonneg, h_pos.le]
  calc k * ‖v + k⁻¹ • groupForce g (.inr p)‖ ≤ |J| * (3 * ((1 + P) * (h + δ))) := by
        gcongr
        exact whole.trans (by linarith)
    _ = _ := by ring

end ColonyLaw

end MicroSimulator
