import MicroSimulator

/-!
# A colony that grows and divides

The definitions of the coupled model can be met. A coccus of radius one in boundless, still fluid
grows at the rate one. Its length at rest follows `dR/dt = R + 2`, so from zero it is `2 eᵗ - 2`,
and it divides when that is `2`, at the time `log 2`, into two cocci. This is a history of the
model, `isHistory`, for all draws whose waits take some time.
-/

open MicroSimulator MeasureTheory Set

namespace Colony

/-- Boundless space, in which no port opens. -/
abbrev space : Device Empty := Device.space

/-- A cell has the same weight at every place within one of its center. -/
noncomputable def ball : Kernel space where
  w rod := (Metric.ball rod.x 1).indicator fun _ => (volume.real (Metric.ball rod.x 1))⁻¹
  nonneg _ _ := indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) _
  supported _ x outside := absurd (mem_univ x) outside
  integrable _ := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  integral_eq_one rod _ := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_inv_cancel₀]
    exact (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
      measure_ball_lt_top.ne).ne'

open Classical in
/-- A cell divides in the middle when its length is the width of its two new caps. -/
noncomputable def dividing : Events space Empty Empty Unit Unit where
  Kind := Unit
  hazard _ _ _ := 0
  margin now i _ := (now.cell i).pressed.l - 2 * (now.cell i).rest.r
  jump now i _ :=
    if long_enough : 2 * (now.cell i).rest.r ≤ (now.cell i).pressed.l then
      now.toState.divide i ⟨1 / 2, by norm_num, by norm_num, long_enough⟩ 0 nofun fun _ => ()
    else now.toState.change i ()
  chance now i sort _ := now.toState.strike i ((now.cell i).tumbled sort _ (now.cell i).rest.unit_p)
  OnEdge _ _ _ _ := False
  hazard_nonneg _ _ _ := le_rfl
  jump_eq _ _ _ _ _ _ := rfl
  after_jump now i _ fresh := by
    split_ifs
    · exact now.toState.isAfterEvent_divide i _ _ _ _ fresh
    · exact now.toState.isAfterEvent_change i _
  after_chance now i _ _ :=
    now.toState.isAfterChance_strike i ((now.cell i).isStruck_tumbled _ _)

/-- Cells that grow at the rate one in still fluid, touch nothing, and divide. -/
noncomputable def model : CoupledModel space Empty Empty Unit Unit where
  rules := ⟨fun _ => 1, fun _ => 0, fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun⟩
  Fixed _ := False
  contact := .none
  drag := .crowded 1 0 (fun _ _ => 0) one_pos le_rfl fun _ _ => le_rfl
  flow := .still
  dragKernel := ball
  besideKernel _ _ := ball
  exchangeKernel := ball
  crowdKernel := ball
  f := .none
  stiffness := 1
  D := nofun
  slowing _ _ _ := 1
  level := nofun
  feed := nofun
  events := dividing
  stiffness_pos := one_pos
  D_pos := nofun
  slowing_pos _ _ _ := one_pos
  slowing_le_one _ _ _ := le_rfl
  level_nonneg := nofun

/-- A rod that has grown at the rate one for the time `t`. -/
noncomputable def grown (rod : Rod) (t : ℝ) : Rod :=
  { rod with
    l := (rod.l + 2 * rod.r) * Real.exp (max t 0) - 2 * rod.r
    l_nonneg := by
      have one_le := Real.one_le_exp (le_max_right t 0)
      nlinarith [rod.l_nonneg, rod.r_pos] }

/-- The motion of a colony whose cells grow where they are. -/
noncomputable def growing (start : State space Empty Empty Unit Unit) :
    Motion space Empty Empty Unit Unit start.alive where
  cell t i := { start.cell i with rest := grown (start.cell i).rest t }
  rod t i := grown (start.cell i).rest t
  g _ _ := ⟨0, 0, 0, 0⟩
  u _ := 0
  c _ := nofun

/-- A quantity whose rate is zero stays. -/
theorem integrates_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (a : E)
    {rate : ℝ → E} (still : ∀ t, rate t = 0) : Integrates T (fun _ => a) rate := by
  obtain rfl : rate = fun _ => 0 := funext still
  exact ⟨intervalIntegrable_const, fun t _ => by simp⟩

/-- Still fluid reads as still. -/
theorem read_zero (rod : Rod) :
    ball.read rod ((0 : Lp ℝ³ 2 space.volume) : ℝ³ → ℝ³) = 0 := by
  rw [ball.read_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ³ 2 space.volume] with x zero
  change ball.w rod x • (0 : Lp ℝ³ 2 space.volume) x = 0
  rw [zero, Pi.zero_apply, smul_zero]

/-- A cell of this model reads the same on all its sides, and feels no gradient. -/
theorem shear_eq_zero (now : Instant space Empty Empty Unit Unit) (i : now.alive) :
    model.shear (now.rod i) now.u = 0 := by
  refine Finset.sum_eq_zero fun axis _ => ?_
  change ContinuousLinearMap.smulRight _
    (_ • (ball.read (now.rod i) now.u - ball.read (now.rod i) now.u)) = 0
  rw [sub_self, smul_zero, ContinuousLinearMap.smulRight_zero]

/-- **The motion obeys the laws of the model**, from every start whose cells have their length at
rest, and for every time. -/
theorem isSolution_growing (start : State space Empty Empty Unit Unit)
    (unpressed : ∀ i, (start.cell i).C = 0) (T : ℝ) :
    model.IsSolution T start (growing start) where
  cell_start := by
    funext i
    simp [growing, grown]
  c_start := nofun
  mark _ _ _ := rfl
  chances _ _ _ := rfl
  radius _ _ _ := rfl
  rod_x _ _ _ := rfl
  rod_p _ _ _ := rfl
  rod_r _ _ _ := rfl
  rod_l _ _ i := by
    change _ = _ - (start.cell i).C
    rw [unpressed i, sub_zero]
    rfl
  yields i := by
    refine integrates_zero T (start.cell i).C fun t => ?_
    change (_ * 0 / _ - (start.cell i).C) / _ = 0
    rw [unpressed i, mul_zero, zero_div, sub_zero, zero_div]
  C_nonneg _ _ i := (unpressed i).ge
  contact _ _ _ := rfl
  flow := .of_forall fun _ _ => rfl
  moves i := by
    refine integrates_zero T _ fun t => ?_
    have still := read_zero (grown (start.cell i).rest t)
    unfold CoupledModel.velocity
    refine (ite_eq_right (show ¬ model.Fixed _ from not_false)).trans ?_
    refine (DragBalance.v_swimming_free _ _ rfl (by
      change wallFriction 0 _ _ = 0
      simp [wallFriction])).trans ?_
    change ball.read (grown (start.cell i).rest t) ((0 : Lp ℝ³ 2 space.volume) : ℝ³ → ℝ³) +
      (0 : ℝ) • (grown (start.cell i).rest t).p = 0
    rw [zero_smul, add_zero, still]
  turns i := by
    refine integrates_zero T _ fun t => ?_
    unfold CoupledModel.turning
    refine (ite_eq_right (show ¬ model.Fixed _ from not_false)).trans ?_
    have flat := shear_eq_zero ((growing start).instant start.t t) i
    change (1 / _ : ℝ) • ((_ : ℝ) • jefferyRate _
      (model.shear (((growing start).instant start.t t).rod i)
        ((growing start).instant start.t t).u) _ +
        ((0 : ℝ³) - inner ℝ _ (0 : ℝ³) • _)) = 0
    rw [flat]
    simp [jefferyRate, rotationRate, strainRate]
  elongates i := by
    set rod := (start.cell i).rest
    have rate : ∀ t, model.elongation ((growing start).instant start.t t) i =
        (rod.l + 2 * rod.r) * Real.exp (max t 0) := by
      intro t
      change 1 * ((rod.l + 2 * rod.r) * Real.exp (max t 0) - 2 * rod.r + 2 * rod.r) * 1 = _
      ring
    simp only [rate]
    refine ⟨Continuous.intervalIntegrable (by fun_prop) _ _, fun t t_mem => ?_⟩
    have before : ∫ s in (0 : ℝ)..t, (rod.l + 2 * rod.r) * Real.exp (max s 0) =
        ∫ s in (0 : ℝ)..t, (rod.l + 2 * rod.r) * Real.exp s := by
      refine intervalIntegral.integral_congr fun s s_mem => ?_
      rw [uIcc_of_le t_mem.1] at s_mem
      simp only [max_eq_left s_mem.1]
    rw [before, intervalIntegral.integral_const_mul, integral_exp]
    change (rod.l + 2 * rod.r) * Real.exp (max t 0) - 2 * rod.r =
      (rod.l + 2 * rod.r) * Real.exp (max 0 0) - 2 * rod.r + _
    rw [max_eq_left t_mem.1, max_self, Real.exp_zero]
    ring
  expresses _ := nofun
  species_nonneg _ _ _ := nofun
  waits _ _ := integrates_zero T _ fun _ => rfl
  c_continuous := nofun
  square_integrable := nofun
  c_mem := nofun
  c_nonneg := nofun
  c_bounded := nofun
  transports := nofun

/-- A coccus of radius one. -/
noncomputable def coccus : Rod where
  x := 0
  p := EuclideanSpace.single 0 1
  l := 0
  r := 1
  unit_p := by simp
  l_nonneg := le_rfl
  r_pos := one_pos

/-- The colony of one founder. -/
noncomputable def founder : State space Empty Empty Unit Unit where
  t := 0
  alive := {[0]}
  cell _ := ⟨coccus, 0, nofun, (), 0, 0⟩
  c := nofun

/-- The only cell that is alive at the start. -/
def only : founder.alive := ⟨[0], Finset.mem_singleton_self _⟩

/-- What a cell of the founder's length is after the time `log 2`. -/
theorem l_grown (t : ℝ) (t_nonneg : 0 ≤ t) : (grown coccus t).l = 2 * Real.exp t - 2 := by
  change (0 + 2 * 1) * Real.exp (max t 0) - 2 * 1 = _
  rw [max_eq_left t_nonneg]
  ring

/-- The first stretch: the founder grows for the time `log 2`. -/
noncomputable def growth : Stretch space Empty Empty Unit Unit :=
  ⟨founder, Real.log 2, growing founder⟩

/-- The second stretch: its daughters, at the instant of their birth. -/
noncomputable def birth : Stretch space Empty Empty Unit Unit :=
  let daughters := dividing.jump (growth.posture growth.length) only fun _ => 0
  ⟨daughters, 0, growing daughters⟩

/-- The founder has room for two daughters after the time `log 2`. -/
theorem long_enough : 2 * (grown coccus (Real.log 2)).r ≤
    ((growth.posture growth.length).cell only).pressed.l := by
  rw [Cell.pressed_eq (cell := (growth.posture growth.length).cell only) rfl]
  refine le_of_le_of_eq ?_ (l_grown _ (Real.log_nonneg one_le_two)).symm
  rw [Real.exp_log two_pos]
  change (2 : ℝ) * 1 ≤ _
  norm_num

/-- The founder divides in the middle. -/
theorem daughters_eq : dividing.jump (growth.posture growth.length) only (fun _ => 0) =
    (growth.posture growth.length).toState.divide only
      ⟨1 / 2, by norm_num, by norm_num, long_enough⟩ 0 nofun fun _ => () :=
  dite_eq_left long_enough

/-- The daughters are cocci as the founder was, and have waited for nothing. No load has
pressed them. -/
theorem daughter_eq : ∀ i, ((dividing.jump (growth.posture growth.length) only
    fun _ => 0).cell i).rest.l = 0 ∧ ((dividing.jump (growth.posture growth.length) only
    fun _ => 0).cell i).rest.r = 1 ∧ ((dividing.jump (growth.posture growth.length) only
    fun _ => 0).cell i).waited = 0 ∧ ((dividing.jump (growth.posture growth.length) only
    fun _ => 0).cell i).C = 0 := by
  rw [daughters_eq]
  intro i
  have size : ((growth.posture growth.length).cell only).pressed.l = 2 := by
    rw [Cell.pressed_eq (cell := (growth.posture growth.length).cell only) rfl]
    refine (l_grown _ (Real.log_nonneg one_le_two)).trans ?_
    rw [Real.exp_log two_pos]
    norm_num
  have half (α : ℝ) : max (α * (((growth.posture growth.length).cell only).pressed.l - 2 * 1) +
      α * 0) 0 = 0 := by
    rw [size]
    norm_num
  have i_mem := i.2
  simp only [State.divide] at i_mem ⊢
  split_ifs with h₁ h₂ h₃
  · exact ⟨half (1 / 2), rfl, rfl, mul_zero _⟩
  · exact ⟨half (1 - 1 / 2), rfl, rfl, mul_zero _⟩
  · have founder_only : (i : Name) = only := Finset.mem_singleton.mp h₃
    simp only [Finset.mem_insert, h₁, h₂, false_or, Finset.mem_erase] at i_mem
    exact absurd founder_only i_mem.1
  · simp only [Finset.mem_insert, h₁, h₂, false_or, Finset.mem_erase] at i_mem
    exact absurd i_mem.2 h₃

/-- The history of the colony. -/
noncomputable def stretches : ℕ → Stretch space Empty Empty Unit Unit
  | 0 => growth
  | _ + 1 => birth

/-- **A founder has a history** up to the time `log 2`, at which it divides, whatever the draws, as
long as every wait takes some time. -/
theorem isHistory (draws : Draws Unit) (waits : ∀ i, 0 < (draws i).1) :
    model.IsHistory draws founder (Real.log 2) 1 stretches where
  starts := rfl
  length_nonneg
    | 0, _ => Real.log_nonneg one_le_two
    | _ + 1, _ => le_rfl
  solves
    | 0, _ => isSolution_growing _ (fun _ => rfl) _
    | _ + 1, _ => isSolution_growing _ (fun i => (daughter_eq i).2.2.2) _
  quiet
    | 0, _, t, t_mem, i => by
      rintro ⟨_ | _, due⟩
      · change 0 ≤ ((growth.posture t).cell i).pressed.l - 2 * 1 at due
        rw [Cell.pressed_eq (cell := (growth.posture t).cell i) rfl,
          show ((growth.posture t).cell i).rest.l = _ from l_grown t t_mem.1] at due
        have small := (Real.lt_log_iff_exp_lt two_pos).mp t_mem.2
        linarith
      · exact absurd (sub_nonneg.mp due) (not_le.mpr (waits _))
    | _ + 1, _, _, t_mem, _ => absurd t_mem.2 (not_lt.mpr t_mem.1)
  jumps
    | 0, _ => by
      have room : ∃ kind, 0 ≤ dividing.margin (growth.posture growth.length) only kind :=
        ⟨(), sub_nonneg.mpr long_enough⟩
      refine ⟨only, ⟨⟨.inl (), sub_nonneg.mpr long_enough⟩, fun i less => ?_⟩,
        (ite_eq_left room).symm⟩
      have same : i = only := Subtype.ext (Finset.mem_singleton.mp i.2)
      exact absurd less (same ▸ lt_irrefl _)
    | _ + 1, less => absurd less (by omega)
  ends := by
    refine (add_zero _).trans ((congrArg State.t daughters_eq).trans ?_)
    change (0 : ℝ) + Real.log 2 = _
    ring
  settled i := by
    obtain ⟨l_eq, r_eq, waited_eq, C_eq⟩ := daughter_eq i
    rintro ⟨_ | _, due⟩
    · have none : (((stretches 1).posture (stretches 1).length).cell i).pressed =
          (((stretches 1).posture (stretches 1).length).cell i).rest := Cell.pressed_eq C_eq
      replace due : 0 ≤ (((stretches 1).posture (stretches 1).length).cell i).pressed.l -
        2 * (((stretches 1).posture (stretches 1).length).cell i).rest.r := due
      rw [none] at due
      change 0 ≤ (_ + 2 * _) * Real.exp (max 0 0) - 2 * _ - 2 * _ at due
      rw [l_eq, max_self, Real.exp_zero] at due
      have r_pos : 0 < (((stretches 1).posture (stretches 1).length).cell i).rest.r := Rod.r_pos _
      linarith
    · refine absurd (sub_nonneg.mp due) (not_le.mpr ?_)
      change Cell.waited _ _ < _
      exact (congrFun waited_eq _).trans_lt (waits _)

end Colony
