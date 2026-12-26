module

public import MicroSimulator.Coupling.Model.SeenSignals /- abs_transport_le -/
public import MicroSimulator.Mechanics.Contact.Force.Bodies /- norm_le_sum_abs -/
public import MicroSimulator.WellPosedness.Boundedness.Readings /- exists_seeing -/
public import MicroSimulator.WellPosedness.Boundedness.Speeds /- exists_speed_le -/

/-!
# Traits of a cell that change slowly

A condition may compare what a cell reads of a signal, as in a colony that senses its density. A
signal that starts steep can change as fast as one likes where the cell is, so there is no greatest
speed for what the cell reads. But it cannot be high at one instant and low at another soon after.
A cell is therefore watched by other traits:

* its species and properties, its center, biomass, length, and radius, `exists_speed_le`;
* how much of each signal a few smooth fields see, `exists_seen_le`.

Each changes at a bounded speed in a colony whose quantities and concentrations are bounded. They
tell what the cell reads up to a small error, by `exists_seeing`. So two cells of which one reads
much and the other little differ in one of them by some gap. The same holds of all that follows the
levels of a cell without a jump, since a bounded colony bounds its levels, `exists_levels_le`. That
is `exists_watch`.

Cells may slow the diffusion of a signal, since what they leave of it has no jumps in the fluid,
`exists_shareAmong_follows`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document Monomial

variable {model : Model} {limits : model.Limits}

/-! ### How fast the traits change -/

/-- A cell under its load displaces less than its biomass. -/
theorem sum_capsuleVolume_le {now : model.Posture} (orderly : now.IsOrderly limits.thinnest)
    (bears : model.Bears now) : ∑ i, (now.rod i).capsuleVolume ≤ now.biomass := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [bears.rod_eq i]
  refine (Rod.capsuleVolume_lt_B _).le.trans ?_
  have shorter := (orderly.pressed i).l_le
  have r_pos := (now.cell i).rest.r_pos
  unfold Rod.B
  change Real.pi * (now.cell i).rest.r ^ 2 * (_ + 2 * (now.cell i).rest.r) ≤ _
  gcongr

/-- **What the cells break down** of a signal has one rate above it everywhere, while the quantities
of their colony are at most `K`. -/
theorem exists_loss_le (limits : model.Limits) (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω) (k : Fin model.names.signals) (K : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (reach : ℝ) (now : Instant model.device (Fin model.names.signals)
      (Fin model.names.species) model.names.Chance (Mark model.names))
      (_ : InRange limits reach now.toState) (_ : model.Bears now.toPosture),
      (∀ v, quantities now.toState reach v ≤ K) → ∀ x, |model.coupled.loss now k x| ≤ L := by
  obtain ⟨Λ, Λ_nonneg, handles⟩ := exists_handling_le limits sound K
  have R_pos : (0 : ℝ) < (model.degradationRadius : ℚ) :=
    Rat.cast_pos.mpr model.degradationRadius.2
  obtain ⟨W, W_nonneg, W_le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem
    (fun _ => (model.degradationRadius : ℚ)) (fun _ => R_pos) _
    (norm_zero_le_tent fun _ => R_pos) (greatest := (model.degradationRadius : ℚ)) R_pos
  refine ⟨Λ * |K| * W, by positivity, fun reach now range bears le x => ?_⟩
  have each (i : now.alive) : |model.coupled.rules.degradation (model.coupled.reading now i) k *
      (now.cell i).rest.B * model.coupled.crowdKernel.w (now.rod i) x| ≤
        Λ * (now.cell i).rest.B * W := by
    have B_pos := (now.cell i).rest.B_pos
    rw [abs_mul, abs_mul, abs_of_pos B_pos,
      abs_of_nonneg (model.coupled.crowdKernel.nonneg (now.rod i) x)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (handles _ _ range bears le i k).2 B_pos.le)
      (W_le (now.rod i) le_rfl le_rfl x) (model.coupled.crowdKernel.nonneg _ x) (by positivity)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => each i)).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have mass : ∑ i, (now.cell i).rest.B ≤ |K| := (le .biomass).trans (le_abs_self K)
  gcongr

/-- **How much of a signal a field inside the fluid sees** changes at a bounded speed, while the
quantities of the colony are at most `K` and its concentrations at most `M`. -/
theorem exists_seen_le (limits : model.Limits) (sound : model.isSound)
    (k : Fin model.names.signals) {φ : ℝ³ → ℝ}
    (field : model.device.IsInside φ) (K : ℝ) {M : ℝ} (M_nonneg : 0 ≤ M) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂model.device.volume, |(motion.c t k).fst x| ≤ M) →
      ∀ t ∈ Icc 0 T, |∫ x, (motion.c t k).fst x * φ x ∂model.device.volume -
        ∫ x, start.c k x * φ x ∂model.device.volume| ≤ V * t := by
  have bounded := isBounded_device sound k
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  obtain ⟨A, φ_le, slope_le, follows⟩ := field.exists_le
  obtain ⟨C, share⟩ := exists_shareAmong_follows (model := model) bounded
  obtain ⟨U, U_nonneg, flow⟩ := exists_flow_le limits sound K
  obtain ⟨L, L_nonneg, lose⟩ := exists_loss_le limits sound bounded k K
  obtain ⟨E, E_nonneg, handles⟩ := exists_handling_le limits sound K
  have D_nonneg : 0 ≤ model.coupled.D k := (model.coupled.D_pos k).le
  have thin := limits.thinnest_pos
  refine ⟨A * ((√(model.device.volume.real univ) * U +
      (3 * (1 + C * ‖K‖₊) * model.coupled.D k + L) * model.device.volume.real univ) * M +
        |K| / (2 * limits.thinnest) * E), by positivity,
    fun T reach start motion solves inRange le small t t_mem => ?_⟩
  have law := (solves.transports k φ field.isTestSolute).eq t t_mem
  rw [← solves.c_start k, law, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg t_mem.1])
  filter_upwards [solves.flow, solves.c_mem k] with s flowing inside s_mem
  rw [uIoc_of_le t_mem.1] at s_mem
  have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩
  have range := inRange_postureAt solves sound inRange s_mem'
  have bears := bears solves s_mem'
  have cells : (start.alive.card : ℝ) ≤ |K| / (2 * limits.thinnest) := range.card_le.trans
    (div_le_div_of_nonneg_right ((le s s_mem' .colony).trans (le_abs_self K)) (by positivity))
  refine (model.coupled.abs_transport_le (motion.instant start.t s) (K := C * ‖K‖₊) field
    φ_le slope_le follows (inside s_mem')
    (share _ _ _ ((sum_capsuleVolume_le range.orderly bears).trans
      ((le s s_mem' .biomass).trans (le_abs_self K)))) setIntegral_exchangeKernel_le_one
    (solves.c_nonneg k s s_mem') (small s s_mem') M_nonneg
    (flow _ _ (motion.instant start.t s) range bears (flowing s_mem') (le s s_mem'))
    (lose _ (motion.instant start.t s) range bears (le s s_mem')) (E := E) fun i => ?_).trans ?_
  · unfold CoupledModel.exchange
    rw [gain_eq (motion := motion) s i]
    exact (handles _ _ range bears (le s s_mem') i k).1
  · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right cells E_nonneg)) A.coe_nonneg

/-! ### The traits -/

/-- **The traits by which a cell is watched**, where some fields see the signals. -/
inductive Trait (names : Vocabulary) (fields : Set (ℝ³ → ℝ)) where
  /-- a level that the cell has by itself -/
  | level (v : Own (Fin names.species) (Fin names.properties))
  /-- how much of a signal a field sees -/
  | seen (k : Fin names.signals) (φ : fields)

/-- **The value of a trait** of a cell in the signals `c`. -/
noncomputable def traitOf (fields : Set (ℝ³ → ℝ))
    (c : Fin model.names.signals → Lp ℝ 2 model.device.volume) (cell : model.names.Cell) :
    Trait model.names fields → ℝ
  | .level v => cell.levels v
  | .seen k φ => ∫ x, c k x * φ.1 x ∂model.device.volume

/-- **Cells that may be watched**: with their centers within `far`, with their radii between two
numbers, and among signals that are nowhere above `M`. -/
structure InSight (least greatest far M : ℝ)
    (c : Fin model.names.signals → Lp ℝ 2 model.device.volume) (cell : model.names.Cell) :
    Prop where
  /-- the center is not too far out -/
  far_le : ‖cell.rest.x‖ ≤ far
  /-- the radius is not too small -/
  thick : least ≤ cell.rest.r
  /-- nor is it too great -/
  thin : cell.rest.r ≤ greatest
  /-- the signals are bounded -/
  bounded : ∀ k, ∀ᵐ x ∂model.device.volume, |c k x| ≤ M

/-- **The fields tell what cells read** up to `δ`: two cells in sight whose traits all differ by
less than `gap` read values of every signal that differ by less than `δ`. -/
def Tell (fields : Set (ℝ³ → ℝ)) (least greatest far M gap δ : ℝ) : Prop :=
  ∀ c c' (cell cell' : model.names.Cell),
    InSight least greatest far M c cell → InSight least greatest far M c' cell' →
    (∀ v, |traitOf fields c cell v - traitOf fields c' cell' v| < gap) → ∀ k,
      |model.exchangeKernel.read cell.rest (c k) - model.exchangeKernel.read cell'.rest (c' k)| < δ

/-- **Finitely many fields tell what cells read**, up to any difference `δ`. Where there are no
signals none are needed. -/
theorem exists_fields
    (bounded : Fin model.names.signals → Bornology.IsBounded model.device.Ω) {least : ℝ}
    (greatest far : ℝ) (least_pos : 0 < least) {M : ℝ} (M_nonneg : 0 ≤ M) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ fields : Set (ℝ³ → ℝ), fields.Finite ∧ (∀ φ ∈ fields, model.device.IsInside φ) ∧
      ∃ gap > 0, gap ≤ δ ∧ Tell (model := model) fields least greatest far M gap δ := by
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · exact ⟨∅, finite_empty, by simp, δ, δ_pos, le_rfl, fun _ _ _ _ _ _ _ => none.elim⟩
  replace bounded := bounded k₀
  obtain ⟨K, K_nonneg, near⟩ :=
    exists_integral_exchangeKernel_sub_le (model := model) bounded greatest least_pos
  obtain ⟨fields, finite, inside, sees⟩ := exists_seeing (model := model) bounded greatest far
    least_pos (show 0 < δ / (8 * (M + 1)) by positivity)
  set ε := δ / (8 * (M + 1)) with ε_eq
  have small : M * ε ≤ δ / 8 := by
    rw [ε_eq, show M * (δ / (8 * (M + 1))) = M / (M + 1) * (δ / 8) by field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨fields, finite, inside, δ / (4 * (1 + 4 * M * K)), by positivity, ?_,
    fun c c' cell cell' sight sight' alike k => ?_⟩
  · refine div_le_self δ_pos.le ?_
    have := mul_nonneg M_nonneg K_nonneg
    linarith
  set gap := δ / (4 * (1 + 4 * M * K)) with gap_eq
  have whole : gap + M * (K * (4 * gap)) = δ / 4 := by
    rw [gap_eq]
    field_simp
  obtain ⟨φ, φ_mem, φ_near⟩ := sees cell.rest sight.far_le sight.thick sight.thin
  have field := inside φ φ_mem
  -- the field is near the weights of the other cell as well
  have place : dist cell'.rest.x cell.rest.x + |cell'.rest.r - cell.rest.r| ≤ 4 * gap := by
    have each (j : Fin 3) : |(cell.rest.x - cell'.rest.x) j| < gap := alike (.level (.center j))
    have round : |cell.rest.r - cell'.rest.r| < gap := alike (.level .radius)
    rw [dist_comm, dist_eq_norm, abs_sub_comm]
    linarith [norm_le_sum_abs (cell.rest.x - cell'.rest.x), each 0, each 1, each 2]
  have φ_near' : ∫ x in model.device.Ω, |model.exchangeKernel.w cell'.rest x - φ x| ≤
      K * (4 * gap) + ε := by
    have weights (rod : Rod) :
        Integrable (model.exchangeKernel.w rod) (volume.restrict model.device.Ω) :=
      (model.exchangeKernel.integrable rod).restrict
    have value : Integrable φ (volume.restrict model.device.Ω) :=
      (field.smooth.continuous.integrable_of_hasCompactSupport field.compact).restrict
    have first := ((weights cell'.rest).sub (weights cell.rest)).abs
    have second := ((weights cell.rest).sub value).abs
    refine ((integral_mono ((weights cell'.rest).sub value).abs (first.add second)
      fun x => abs_sub_le _ _ _).trans_eq (integral_add first second)).trans
        (add_le_add ((near _ _ sight'.thick sight'.thin sight.thick sight.thin).trans
          (mul_le_mul_of_nonneg_left place K_nonneg)) φ_near)
  have one := abs_read_sub_le field φ_near M_nonneg (sight.bounded k)
  have two := abs_read_sub_le field φ_near' M_nonneg (sight'.bounded k)
  have seen : |∫ x, c k x * φ x ∂model.device.volume - ∫ x, c' k x * φ x ∂model.device.volume| <
      gap := alike (.seen k ⟨φ, φ_mem⟩)
  rw [mul_add] at two
  rw [abs_lt]
  rw [abs_le] at one two
  rw [abs_lt] at seen
  constructor <;> linarith [one.1, one.2, two.1, two.2, seen.1, seen.2]

/-! ### Watches -/

/-- An event that leaves a cell whole leaves its traits. -/
theorem traitOf_changed (fields : Set (ℝ³ → ℝ)) (now : model.Posture) (i : now.alive)
    (c : Fin model.names.signals → Lp ℝ 2 model.device.volume) :
    traitOf fields c (model.changed now i) = traitOf fields c (now.cell i) :=
  funext fun v => by cases v <;> rfl

/-- **A cell by its own levels and what some fields see** of the signals, for levels up to `R`. -/
noncomputable def watch (fields : Set (ℝ³ → ℝ)) {least greatest far M gap R : ℝ}
    (gap_pos : 0 < gap) (gap_le : gap ≤ (exists_gap model R).choose)
    (tell : Tell (model := model) fields least greatest far M gap (exists_gap model R).choose) :
    model.Watch where
  Trait := Trait model.names fields
  trait := traitOf fields
  Shows level τ := (AreLevels level ∧ ∀ v, |level v| ≤ R) ∧ ∃ c cell,
    InSight least greatest far M c cell ∧ τ = traitOf fields c cell ∧
      level = Sum.elim (fun k => model.exchangeKernel.read cell.rest (c k)) cell.levels
  gap := gap
  gap_pos := gap_pos
  apart := by
    rintro _ _ _ _ ⟨⟨levels, small⟩, c, cell, sight, rfl, rfl⟩
      ⟨⟨levels', small'⟩, c', cell', sight', rfl, rfl⟩ s s' change listed change' listed'
      a a_mem b b_mem opposed holds holds'
    obtain ⟨v, differs⟩ := (exists_gap model R).choose_spec.2 _ _ _ listed _ listed' _ a_mem
      _ b_mem opposed _ _ levels levels' small small' holds holds'
    by_contra! none
    cases v with
    | inl k => exact absurd differs (not_le.mpr (tell c c' cell cell' sight sight' none k))
    | inr v => exact absurd (gap_le.trans differs) (not_le.mpr (none (.level v)))
  keeps now i c := traitOf_changed fields now i c

/-- What a cell reads of the signals is what it reads at rest, since a load moves neither its center
nor its radius. -/
private theorem levelsOf_reading {now : model.Posture} {i : now.alive}
    (rod_eq : now.rod i = (now.cell i).pressed) : levelsOf (model.reading now i) =
      Sum.elim (fun k => model.exchangeKernel.read (now.cell i).rest (now.c k))
        (now.cell i).levels := by
  have center (j : Fin 3) : (now.rod i).x j = (now.cell i).rest.x j := by rw [rod_eq]; rfl
  refine funext fun v => ?_
  rcases v with k | s | p | j | _ | _ | _
  · change model.exchangeKernel.read (now.rod i) (now.c k) = _
    rw [rod_eq]
    rfl
  · rfl
  · rfl
  · fin_cases j
    exacts [center 0, center 1, center 2]
  · rfl
  · exact congrArg Rod.l rod_eq
  · change (now.rod i).r = _
    rw [rod_eq]
    rfl

/-- **The levels of the cells of a bounded colony** are in order, and have one bound. -/
private theorem exists_levels_le (limits : model.Limits) (sound : model.isSound) (K : ℝ) :
    ∃ R : ℝ, ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
      (_ : model.Bears now), (∀ v, quantities now.toState reach v ≤ K) → ∀ i,
        AreLevels (levelsOf (model.reading now i)) ∧
          ∀ v, |levelsOf (model.reading now i) v| ≤ R := by
  obtain ⟨W, one_le, read_le⟩ := exists_read_le sound limits
  refine ⟨W * |K| + |limits.thickest|, fun reach now range bears le i => ?_⟩
  have r_pos := (now.cell i).rest.r_pos
  have B_pos := (now.cell i).rest.B_pos
  have l_nonneg := (now.cell i).pressed.l_nonneg
  have reads k := read_nonneg (model := model) (range.c_nonneg k) (now.cell i).rest
  rw [levelsOf_reading (bears.rod_eq i)]
  refine ⟨⟨reads, range.species_nonneg i, B_pos.le, l_nonneg, r_pos.le⟩, ?_⟩
  have large {a : ℝ} (a_le : a ≤ K) : a ≤ W * |K| + |limits.thickest| := by
    have := le_mul_of_one_le_left (abs_nonneg K) one_le
    linarith [le_abs_self K, abs_nonneg limits.thickest]
  have thin : (now.cell i).rest.r ≤ limits.thickest :=
    (range.greatest_radius i).trans (limits.le_thickest _)
  have far := range.place_le i
  have longest := limits.longest_nonneg
  have L_pos := (now.cell i).rest.L_pos
  have reach_le : reach ≤ K := le .colony
  rintro (k | s | p | j | _ | _ | _)
  · change |model.exchangeKernel.read (now.cell i).rest (now.c k)| ≤ _
    rw [abs_of_nonneg (reads k)]
    refine (read_le _ (range.orderly.thick i) thin k _ (range.c_nonneg k)).trans
      ((mul_le_mul_of_nonneg_left ((le (.signal k)).trans (le_abs_self K)) (by linarith)).trans ?_)
    exact le_add_of_nonneg_right (abs_nonneg _)
  · exact large ((norm_le_pi_norm (fun i => (now.cell i).q s) i).trans (le (.species s)))
  · exact large ((abs_le_poolOf limits.pooled p _).trans (((le_abs_self _).trans (norm_le_pi_norm
      (fun i => (model.poolOf p (now.cell i).mark.property : ℝ)) i)).trans (le (.count p))))
  · refine large ((PiLp.norm_apply_le (now.cell i).rest.x j).trans ?_)
    linarith
  · refine large ((abs_of_pos B_pos).trans_le ?_)
    exact (B_le_biomass (state := now.toState) i).trans (le .biomass)
  · refine large ((abs_of_nonneg l_nonneg).trans_le ?_)
    have shorter := (range.orderly.pressed i).l_le
    have x_nonneg := norm_nonneg (now.cell i).rest.x
    unfold Rod.L at far
    linarith
  · change |(now.cell i).rest.r| ≤ _
    rw [abs_of_pos r_pos]
    have : 0 ≤ W * |K| := by positivity
    linarith [le_abs_self limits.thickest]

/-- **Every cell of a bounded colony can be watched.** While the quantities of a colony are at most
`K` and its concentrations at most `M`, there are traits which tell opposed claims apart and change
at a bounded speed. -/
theorem exists_watch (limits : model.Limits) (sound : model.isSound) (K : ℝ) {M : ℝ}
    (M_nonneg : 0 ≤ M) : ∃ (watch : model.Watch) (V : ℝ), 0 ≤ V ∧
      (∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
        (_ : model.Bears now), (∀ v, quantities now.toState reach v ≤ K) →
        (∀ k, ∀ᵐ x ∂model.device.volume, |now.c k x| ≤ M) → ∀ i,
          watch.Shows (levelsOf (model.reading now i)) (watch.trait now.c (now.cell i))) ∧
      ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
        model.coupled.IsSolution T start motion → InRange limits reach start →
        (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
        (∀ t ∈ Icc 0 T, ∀ k, ∀ᵐ x ∂model.device.volume, |(motion.c t k).fst x| ≤ M) →
        ∀ t ∈ Icc 0 T, ∀ i v,
          |watch.trait (fun k => (motion.c t k).fst) (motion.cell t i) v -
            watch.trait start.c (start.cell i) v| ≤ V * t := by
  obtain ⟨V, V_nonneg, own⟩ := exists_speed_le limits sound K
  obtain ⟨R, levels⟩ := exists_levels_le limits sound K
  obtain ⟨fields, finite, inside, gap, gap_pos, gap_le, tell⟩ :=
    exists_fields (isBounded_device sound) limits.thickest K limits.thinnest_pos M_nonneg
      (exists_gap model R).choose_spec.1
  choose! S S_nonneg sees using fun k φ (φ_mem : φ ∈ fields) =>
    exists_seen_le limits sound k (inside φ φ_mem) K M_nonneg
  have part_nonneg k : ∀ φ ∈ finite.toFinset, 0 ≤ S k φ := fun φ mem =>
    S_nonneg k φ (finite.mem_toFinset.mp mem)
  have sum_nonneg k : 0 ≤ ∑ φ ∈ finite.toFinset, S k φ := Finset.sum_nonneg (part_nonneg k)
  have all_nonneg : 0 ≤ ∑ k, ∑ φ ∈ finite.toFinset, S k φ :=
    Finset.sum_nonneg fun k _ => sum_nonneg k
  refine ⟨watch fields gap_pos gap_le tell, V + ∑ k, ∑ φ ∈ finite.toFinset, S k φ,
    by positivity, fun reach now range bears le small i =>
      ⟨levels reach now range bears le i, now.c, now.cell i, ⟨?_,
      range.orderly.thick i, (range.greatest_radius i).trans (limits.le_thickest _), small⟩, rfl,
        levelsOf_reading (bears.rod_eq i)⟩,
    fun T reach start motion solves inRange le small t t_mem i v => ?_⟩
  · have := range.place_le i
    have reached : reach ≤ K := le .colony
    have := (now.cell i).rest.L_pos
    have := limits.longest_nonneg
    linarith
  have t_nonneg := t_mem.1
  rcases v with v | ⟨k, φ⟩
  · exact (own T reach start motion solves inRange le t t_mem i v).trans
      (mul_le_mul_of_nonneg_right (by linarith) t_nonneg)
  · refine (sees k φ φ.2 T reach start motion solves inRange le (fun t t_mem => small t t_mem k)
      t t_mem).trans (mul_le_mul_of_nonneg_right ?_ t_nonneg)
    have first := Finset.single_le_sum (part_nonneg k) (finite.mem_toFinset.mpr φ.2)
    have second := Finset.single_le_sum (fun k _ => sum_nonneg k) (Finset.mem_univ k)
    linarith

end MicroSimulator.Model
