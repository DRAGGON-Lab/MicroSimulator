import MicroSimulator

/-!
# The hypotheses can be met

A theorem whose hypotheses no case satisfies is true and says nothing. Each example here builds a
case that satisfies those of a main theorem.
-/

open MicroSimulator Matrix

/-! ## Cells and transport -/

/-- A rod along the first axis, four radii long. -/
noncomputable def rod : Rod where
  x := 0
  p := EuclideanSpace.single 0 1
  l := 4
  r := 1
  unit_p := by simp
  l_nonneg := by norm_num
  r_pos := one_pos

/-- It has room to divide in the middle. -/
noncomputable example : Division rod where
  α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num
  long_enough := by norm_num [rod]

/-- Two sites that share a face, with no flow and no loss. -/
def twoSites : TransportGrid Bool where
  k i j := if i = j then 0 else 1
  u _ _ := 0
  lam _ := 0
  k_symm i j := by simp [eq_comm]
  k_nonneg i j := by split_ifs <;> norm_num
  u_antisymm _ _ := neg_zero.symm
  lam_nonneg _ := le_rfl

/-- A backward Euler step of it: a third of what one site holds crosses to the other. -/
example : twoSites.IsBackwardEuler 1 (fun i => if i then 1 else 0) 0
    (fun i => if i then 2 / 3 else 1 / 3) := by
  intro i
  cases i <;> norm_num [twoSites, TransportGrid.rate, TransportGrid.upwindFlux]

/-- A signal that stands at one everywhere, in fluid at rest. -/
noncomputable def uniformSignal (K : Set ℝ³ := Metric.closedBall 0 1) :
    SmoothSignal K 1 fun _ _ _ => 0 where
  D := 1
  c _ _ := 1
  rate _ _ := 0
  slope _ _ _ := 0
  curve _ _ _ := 0
  loss _ _ := 0
  made _ _ := 0
  D_nonneg := zero_le_one
  hasDeriv_time _ _ _ _ := hasDerivWithinAt_const _ _ _
  hasDeriv_slope _ _ _ _ _ := hasDerivWithinAt_const _ _ _
  hasDeriv_curve _ _ _ _ _ := hasDerivWithinAt_const _ _ _
  continuous_c := continuousOn_const
  continuous_rate := continuousOn_const
  continuous_slope _ := continuousOn_const
  continuous_curve _ := continuousOn_const
  equation _ _ _ _ := by simp

/-- One site between six walls. -/
def oneSite : TransportGrid Unit where
  k _ _ := 0
  u _ _ := 0
  lam _ := 0
  k_symm _ _ := rfl
  k_nonneg _ _ := le_rfl
  u_antisymm _ _ := neg_zero.symm
  lam_nonneg _ := le_rfl

/-- A run of one step on it that starts at the signal and stays there. -/
example : SmoothSignal.IsRun (σ := Empty) (.largest Unit) 1
    (fun _ : Unit => uniformSignal) (fun _ _ => Empty.elim)
    (fun _ : Unit => 0) (fun _ => 1) (fun _ _ => .wall) (fun _ _ => oneSite) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) 1 1 1 fun _ _ _ => 1 where
  Δt_pos := one_pos
  Δt_le := le_rfl
  ends := by norm_num
  laid _ _ :=
    { D_nonneg := fun _ _ => zero_le_one
      h_pos := fun _ => one_pos
      once := fun _ _ _ _ one => nomatch one
      back := fun _ _ _ one => nomatch one
      k_eq := fun _ _ => by simp [oneSite]
      u_eq := fun _ _ => by simp [oneSite]
      lam_eq := fun _ => by simp [oneSite, sideLoss]
      still := fun _ _ _ => rfl }
  h_le _ := le_rfl
  fits _ :=
    { mem := fun _ => by simp
      site := fun _ _ _ here => nomatch here
      port := fun _ _ _ here => nomatch here
      wall := fun _ d _ => ⟨fun _ _ => rfl, fun s s_mem => by
        rw [Metric.mem_closedBall, dist_along, abs_of_nonneg s_mem.1]
        linarith [s_mem.2]⟩ }
  one_le := by simp [SiteNorm.size, SiteNorm.largest]
  conserves _ _ _ := by simp
  lam_nonneg _ _ _ := le_rfl
  loses _ _ _ := by simp [uniformSignal, SiteNorm.size, SiteNorm.largest]
  steps _ _ _ := by
    simp [oneSite, TransportGrid.rate, TransportGrid.upwindFlux, sideFeed, SiteNorm.size,
      SiteNorm.largest]
  starts _ := by simp [uniformSignal, SiteNorm.size, SiteNorm.largest]

/-- A cell that reads the signal with the same weight everywhere and leaves it alone. -/
def onlooker (K : Set ℝ³) : Exchange Unit Unit K 1 where
  w _ _ _ := 1
  release _ _ _ _ := 0
  uptake _ _ _ _ := 0
  most := 0
  follows := 0
  continuous_w _ := continuousOn_const
  continuous_release _ _ := continuous_const
  continuous_uptake _ _ := continuous_const
  release_le _ _ _ _ := by simp
  uptake_le _ _ _ _ := by simp
  follows_nonneg := le_rfl
  release_near _ _ _ _ _ _ _ := by simp
  uptake_near _ _ _ _ _ _ _ := by simp

/-- It makes a species at a rate of one per unit of time. -/
noncomputable def making (K : Set ℝ³ := Metric.closedBall 0 1) :
    Attendance Unit Unit ℝ ℝ K 1 (onlooker K) fun _ => (uniformSignal K).c where
  z t := t
  seen _ := 0
  weight _ _ _ := 1
  f _ _ _ _ := 1
  r := 1
  L := 0
  Λ := 0
  r_pos := one_pos
  L_nonneg := le_rfl
  Λ_nonneg := le_rfl
  w_eq _ _ _ := rfl
  law := ⟨intervalIntegrable_const, fun t _ => by simp⟩
  continuous := continuousOn_const
  follows _ _ _ _ _ _ _ _ _ _ := by simp
  weighs _ _ _ _ _ _ _ := by simp

/-- One step of it. -/
example : making.IsRun (signals := fun _ => uniformSignal) (fun _ : Unit => 0) (fun _ => 0)
    (fun _ _ _ => 1) 1 1 1 (fun _ _ _ => 1) (fun _ => 0) fun n => n where
  begins := by simp [making]
  inside _ := by simp
  weighs _ _ _ _ _ := by simp [making]
  moves n _ _ := by simp [making]

/-- It sees the fluid at rest. -/
example : making.IsCarried (signals := fun _ => uniformSignal) (.meanSquare Unit 1) (fun _ => 0)
    (fun _ _ _ => 0) 0 1 1 1 (fun _ => 0) fun n => n where
  sees _ _ _ := by simp [making]
  flows _ _ _ := by simp [SiteNorm.size_meanSquare]

/-! ## Flow -/

/-- Any grid whose faces are dragged has one flow for every forcing, whatever its walls. -/
example (g : FluidGrid ℝ) (f : g.shape.Face → ℝ) :
    ∃! u, ∃ p, g.A 1 *ᵥ u + g.G *ᵥ p = f ∧ g.D *ᵥ u = 0 :=
  FluidGrid.existsUnique_flow
    (fun x => add_nonneg (FluidGrid.hold_nonneg x) (by unfold FluidGrid.dragOn; split_ifs <;> simp))
    (FluidGrid.isHeld_of_drag_pos fun _ => one_pos) f

/-- A box of two sites along each axis, closed on all sides. -/
def closedBox : FluidGrid ℝ := .around ⟨2, 2, 2⟩ (fun _ => 1) (fun _ => false) fun _ => false

/-- Fluid at rest. -/
def restingFlow : SmoothFlow Set.univ where
  u _ _ := 0
  slope _ _ _ := 0
  curve _ _ _ := 0
  p _ := 0
  rise _ _ := 0
  d _ := 0
  s _ _ := 0
  measurable := MeasurableSet.univ
  hasSlope _ _ _ _ := hasDerivWithinAt_const _ _ _
  hasCurve _ _ _ _ := hasDerivWithinAt_const _ _ _
  hasRise _ _ _ := hasDerivWithinAt_const _ _ _
  continuous_u _ := continuousOn_const
  continuous_slope _ _ := continuousOn_const
  continuous_curve _ _ := continuousOn_const
  continuous_rise _ := continuousOn_const
  continuous_d := continuousOn_const
  continuous_s _ := continuousOn_const
  momentum _ _ _ := by simp
  incompressible _ _ := by simp

/-- It is a flow in the box, where no fluid crosses the edge of the grid. -/
theorem closedBox_fits : closedBox.Fits 0 restingFlow 0 where
  inside _ _ _ := .of_forall fun _ _ => Set.mem_univ _
  below _ _ _ _ := .of_forall fun _ => rfl
  above _ _ _ _ := .of_forall fun _ => rfl
  deep axis := by fin_cases axis <;> decide
  clear := by decide
  core _ _ _ _ := Set.mem_univ _
  face _ _ := .of_forall fun _ => Set.mem_univ _
  between _ _ _ _ _ _ := .of_forall fun _ _ _ => Set.mem_univ _
  wall _ _ _ _ := .of_forall fun _ => ⟨0, by simp [closedBox, FluidGrid.around],
    fun _ _ => Set.mem_univ _, rfl⟩
  port _ _ _ _ := .of_forall fun _ _ _ => Set.mem_univ _
  leaves _ _ _ _ := .of_forall fun _ => rfl
  held_below _ _ _ := ⟨rfl, fun _ _ => Set.mem_univ _⟩
  held_above _ _ _ := ⟨rfl, fun _ _ => Set.mem_univ _⟩

/-- Every axis of the box is sheltered. -/
theorem closedBox_isSheltered (axis : Fin 3) : closedBox.IsSheltered axis where
  deep := by fin_cases axis <;> decide
  closed := by fin_cases axis <;> decide

/-- No force acts on its faces where none acts at its sites. -/
theorem unpushed (x : closedBox.shape.Face) : closedBox.meanBeside 0 x = 0 := by
  unfold FluidGrid.meanBeside
  split <;> simp

/-- A solve in it that finds no flow. The lengths and volumes are those of the box. -/
theorem closedBox_isSolve (d : ℝ) (fine : 3 ≤ d) (thin : (∏ axis, closedBox.h axis) *
    ∑ x, (if closedBox.carries x then ∑ e, closedBox.holdToward x e else 0) ≤ d) :
    closedBox.IsSolve 0 restingFlow 0 0 0 3
      ((∏ axis, closedBox.h axis) * ∑ x, if closedBox.carries x then 1 else 0) d d 0 0 where
  h_pos _ := one_pos
  h_le := by simpa [closedBox, FluidGrid.around] using fine
  fits := closedBox_fits
  sheltered := ⟨0, closedBox_isSheltered 0, by
    norm_num [closedBox, FluidGrid.around, Shape.dim]⟩
  volume_le := le_rfl
  layer_le := thin
  drag_nonneg _ := le_rfl
  dragged _ _ := .of_forall fun _ => by
    have : 0 ≤ d := by linarith
    simpa [restingFlow] using this
  pushed _ _ := .of_forall fun _ => by
    have : 0 ≤ d := by linarith
    simpa [restingFlow, unpushed] using this
  idle _ _ := rfl
  balance x carries := by
    have : 0 ≤ d := by linarith
    have none (side : Option closedBox.shape.Sites) :
        side.elim (0 : ℝ) (0 : closedBox.shape.Sites → ℝ) = 0 := by cases side <;> rfl
    simpa [FluidGrid.force, unpushed, FluidGrid.pressureAt, none] using this
  no_divergence := by simp

/-- A run whose cells see the fluid at rest in it. -/
example : ∃ V d, (making Set.univ).IsSolved (flow := fun _ => restingFlow)
    (signals := fun _ => uniformSignal Set.univ) closedBox 0 0 0 0 3 V 0 d 1 1 0 0 (fun _ => 0)
    fun n => n := by
  let layer : ℝ := (∏ axis, closedBox.h axis) *
    ∑ x, (if closedBox.carries x then ∑ e, closedBox.holdToward x e else 0)
  have d_nonneg : 0 ≤ max 3 layer := le_max_of_le_left (by norm_num)
  refine ⟨(∏ axis, closedBox.h axis) * ∑ x, if closedBox.carries x then 1 else 0, max 3 layer,
    fun n _ _ => ?_, fun n _ _ => ?_⟩
  · rw [zero_mul, zero_add]
    exact closedBox_isSolve _ (le_max_left _ _) (le_max_right _ _)
  · simp [making]

/-- One column between two ports at one pressure, with cells that push: it carries a flux. -/
example : CarriesFlux 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) 0 0 0 1 where
  first := by norm_num
  between := by simp
  last := by norm_num

/-! ## Contact -/

/-- What resists a cell along the first axis, with no surface on it. -/
noncomputable def dragged : Resistance where
  p := EuclideanSpace.single 0 1
  ζAlong := 1
  ζAcross := 2
  ζSpin := 1
  ζTumble := 2
  s := 0
  L := 6
  r := 1
  unit_p := by simp
  ζAlong_pos := one_pos
  ζAcross_pos := two_pos
  ζSpin_pos := one_pos
  ζTumble_pos := two_pos
  s_nonneg := le_rfl

/-- A wall that pushes its cap along the axis with a spring. -/
noncomputable def wall : ContactRow Unit where
  force _ := -dragged.p
  torque _ := 0
  lever _ := 1 / 2
  offset := -1
  compliance := 1
  compliance_nonneg := zero_le_one

/-- One axis of the links that pull the other pole of the cell outward. -/
noncomputable def linked (axis : Fin 3) : ContactRow Unit :=
  linkRow () dragged.p dragged.L (-1) axis 0 1 zero_le_one

/-- The cell grows against the wall, held by a link, and stops growing at the load `1`. -/
noncomputable def againstWall : Colony Unit Unit Unit where
  h := 1
  row := Sum.elim (fun _ => wall) fun x => linked x.2
  hold _ := 1
  capacity _ := 1
  resistance _ := dragged
  fixed _ := false
  V _ := 0
  Ω _ := 0
  ρ _ := 1
  f _ := LoadResponse.linear 0 1 one_pos
  elastic _ := 1
  held _ := 0
  h_pos := one_pos
  ρ_nonneg _ := zero_le_one
  elastic_nonneg _ := zero_le_one
  hold_nonneg _ := zero_le_one
  capacity_nonneg _ := zero_le_one

/-- It has one motion. -/
example : ∃! g, againstWall.problem.IsSolution g :=
  againstWall.existsUnique_isSolution (by rintro (_ | _) <;> exact one_pos)
    fun _ => (LoadResponse.continuous_linear one_pos).continuousOn

/-- Its springs: the wall pushes with the overlap, and the links hold where they are. -/
example : againstWall.problem.IsSprings (Sum.elim (fun _ => 1) 0)
    fun j => (againstWall.row j).offset := by
  refine isSprings_of (c := fun _ => 1) (fun _ => one_pos) (fun _ => one_pos) (fun _ _ => rfl)
    (fun _ => by norm_num [againstWall, wall]) fun _ => ?_
  have force : groupForce (Sum.elim (fun _ => 1) 0 : Unit ⊕ Unit × Fin 3 → ℝ) () = 0 := by
    ext axis
    simp [groupForce]
  have offset : groupForce (fun j => (againstWall.row j).offset) () = 0 := by
    ext axis
    simp [groupForce, againstWall, linked, linkRow]
  rw [force, offset, smul_zero, sub_zero, limited, norm_zero]
  exact (ite_eq_left (zero_le_one' ℝ)).symm

/-- The same cell, away from all contact, carried along its axis. -/
noncomputable def carried : Colony Empty Empty Unit where
  h := 1
  row := Sum.elim Empty.elim fun x => x.1.elim
  hold := Empty.elim
  capacity := Empty.elim
  resistance _ := dragged
  fixed _ := false
  V _ := dragged.p
  Ω _ := 0
  ρ _ := 0
  f _ := LoadResponse.none
  elastic _ := 0
  held _ := 0
  h_pos := one_pos
  ρ_nonneg _ := le_rfl
  elastic_nonneg _ := le_rfl
  hold_nonneg := nofun
  capacity_nonneg := nofun

/-- Where it is after the time `t`. -/
noncomputable def carriedTo (t : ℝ) : Places Unit := fun _ => (t • dragged.p, dragged.p, 4, 0)

/-- What it does in that time, whatever the multipliers of its rows, of which it has none. -/
theorem rates_carried (g : Empty ⊕ Empty × Fin 3 → ℝ) (p : Unit → ℝ³) :
    carried.rates g p = fun _ => (dragged.p, 0, 0, 0) := by
  funext b
  have turns : torqueOf (carried.angularVelocity g b) (p b) = 0 := by
    simp [Colony.angularVelocity, Colony.torque, carried, torqueOf]
  simp only [Colony.rates, turns]
  simp [Colony.velocity, Colony.force, carried]

/-- One substep of it. -/
example : Colony.IsSubstepped (fun _ _ _ => (dragged.p, 0, 0, 0)) carriedTo 1 1 0 1 1 1
    (fun n => n) (fun n => carriedTo n) (fun _ => carried) (fun _ => 0) where
  t_zero := Nat.cast_zero
  t_succ n _ := by simp [carried]
  short _ _ := le_rfl
  ends := by simp
  starts := by simp
  unit _ _ _ := dragged.unit_p
  solves _ _ := ⟨⟨nofun, nofun⟩, 0, nofun, fun _ _ => by simp⟩
  springs _ _ _ := ⟨0, ⟨nofun, nofun, nofun, nofun, nofun, fun _ _ _ _ _ => by simp [carried],
    fun _ => le_rfl⟩, ⟨⟨nofun, nofun⟩, fun _ _ => by simp⟩, by simp [rates_carried]⟩
  moves n _ := by
    have step : carriedTo (n + 1 : ℕ) - carriedTo n = fun _ => (dragged.p, 0, 0, 0) := by
      funext
      simp [carriedTo, add_smul, ← Prod.zero_eq_mk]
    rw [step, rates_carried, show carried.h = 1 from rfl, one_smul, sub_self, norm_zero]
    norm_num

/-- A quantity that rises at a constant speed. -/
def rising : Stage ℝ where
  f _ _ := 1
  x s := s
  T := 2
  r := 1
  K := 0
  T_nonneg := zero_le_two
  r_pos := one_pos
  K_nonneg := le_rfl
  law := ⟨intervalIntegrable_const, fun t _ => by simp⟩
  continuous := continuousOn_const
  follows _ _ _ _ := by simp

/-- It crosses the threshold at one. -/
example : rising.IsCrossed (fun y => y - 1) 1 where
  τ_pos := one_pos
  τ_lt := one_lt_two
  continuous := by fun_prop
  before _ s_mem := sub_neg.mpr s_mem.2
  after _ s_mem := sub_pos.mpr s_mem.1

/-- Two steps find it there. -/
example : rising.IsRun (fun y => y - 1) (1 / 2) 2 (fun n => n / 2) fun n => n / 2 where
  steps :=
    { t_zero := by simp
      t_le := fun n _ => by push_cast; linarith
      short := fun n _ => by push_cast; linarith
      starts := by simp [rising]
      steps := fun n _ _ => by
        simp only [rising, smul_eq_mul, mul_one, sub_self, norm_zero]
        push_cast
        linarith }
  goes n n_lt := by interval_cases n <;> norm_num
  stops := by norm_num

/-- A pole that a force detaches: letting go at `e` outruns binding at most at `2`. -/
def pole : Adhesion where
  bindingRate := 1
  unbindingRate := 1
  forceScale := 1
  sites := 2
  bindingRate_nonneg := zero_le_one
  unbindingRate_nonneg := zero_le_one
  forceScale_pos := one_pos

/-- Its mean number of links falls at every count. -/
example (x : ℝ) (x_pos : 0 < x) : pole.meanRate 1 x < 0 := by
  apply pole.meanRate_neg x_pos
  have e_gt := Real.add_one_lt_exp one_ne_zero
  norm_num [pole]
  linarith

/-! ## Devices with corners -/

/-- A channel four long and one wide, with one room at its side, between one and two, that reaches
one further. It is a box without the solids on both sides of the room, with a port at each end. -/
def trap : Document.Shape ⟨0, 0, 0, 1, 0⟩ :=
  .chamber
    [.box ![0, 3 / 2, 0] ![⟨1, one_pos⟩, ⟨1 / 2, by norm_num⟩, ⟨1, one_pos⟩] false,
      .box ![3, 3 / 2, 0] ![⟨1, one_pos⟩, ⟨1 / 2, by norm_num⟩, ⟨1, one_pos⟩] false]
    (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true
    [{ side := ⟨0, false⟩ }, { side := ⟨0, true⟩ }]

/-- A document of it. -/
def trapped : Model where
  names := ⟨0, 0, 0, 1, 0⟩
  strain _ := {}
  environment := { device := trap, media := nofun }

/-- It is snug, though walls meet at edges that point into the fluid. -/
example : trapped.device.IsSnug trap.portAxes :=
  (Model.isFit_device (by decide +kernel) (by decide +kernel)).isSnug

/-- The document states a shallow flow, which slips along the walls. -/
example : ∃ gap, trapped.grip = .slips gap :=
  ⟨_, ite_eq_right fun clings => Bool.false_ne_true clings.1⟩

/-- The device suits this flow, so the runs of such a document can approach it. -/
example : trapped.grip.Suits trapped.device trap.portAxes :=
  Model.suits_device (by decide +kernel) (by decide +kernel)

/-- And it is tight, so a signal in it is found by its balance. -/
example : trapped.device.IsTight :=
  (Model.isFit_device (by decide +kernel) (by decide +kernel)).isTight

/-- A channel with a round pillar in its middle, from the floor to the ceiling. -/
def pillared : Document.Shape ⟨0, 0, 0, 1, 0⟩ :=
  .chamber [.cylinder ![2, 1, 0] ⟨1 / 2, by norm_num⟩ ⟨2, by norm_num⟩ false]
    (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true
    [{ side := ⟨0, false⟩ }, { side := ⟨0, true⟩ }]

/-- It is snug, since the pillar stands apart from the sides. -/
example : ({ trapped with environment := { device := pillared, media := nofun } } :
    Model).device.IsSnug pillared.portAxes :=
  (Model.isFit_device (by decide +kernel) (by decide +kernel)).isSnug

/-- A chamber with two ports that are narrower than the sides they stand in. One is in the middle
of its side, and the other ends in a corner. -/
def narrowed : Document.Shape ⟨0, 0, 0, 1, 0⟩ :=
  .chamber [] (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true
    [{ side := ⟨0, false⟩, span := some (1 / 2, 3 / 2) },
      { side := ⟨0, true⟩, span := some (0, 1) }]

/-- The fluid does not go straight through them, but they have frames. So the device is snug. -/
example : ({ trapped with environment := { device := narrowed, media := nofun } } :
    Model).device.IsSnug narrowed.portAxes :=
  (Model.isFit_device (by decide +kernel) (by decide +kernel)).isSnug

/-- And it is tight. -/
example : ({ trapped with environment := { device := narrowed, media := nofun } } :
    Model).device.IsTight :=
  (Model.isFit_device (by decide +kernel) (by decide +kernel)).isTight

/-- A narrow port that a round pillar reaches does not pass. -/
example : ¬(Document.Shape.chamber (names := ⟨0, 0, 0, 1, 0⟩)
    [.cylinder ![0, 1, 0] ⟨1 / 4, by norm_num⟩ ⟨2, by norm_num⟩ false]
      (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true
        [{ side := ⟨0, false⟩, span := some (1 / 2, 3 / 2) }]).facesOneWay := by
  decide +kernel

/-- A pillar that touches a side leaves a gap that ends in a cusp, and does not pass. -/
example : ¬(Document.Shape.chamber (names := ⟨0, 0, 0, 1, 0⟩)
    [.cylinder ![2, 1, 0] ⟨1, one_pos⟩ ⟨2, by norm_num⟩ false]
      (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true []).facesOneWay := by
  decide +kernel

/-- One that is sunk into the side, and into another that stands off it, passes. -/
def crossed : Document.Shape ⟨0, 0, 0, 1, 0⟩ :=
  .chamber
    [.cylinder ![2, 1 / 4, 0] ⟨1 / 2, by norm_num⟩ ⟨2, by norm_num⟩ false,
      .cylinder ![9 / 4, 3 / 4, 0] ⟨1 / 2, by norm_num⟩ ⟨2, by norm_num⟩ false]
    (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true
    [{ side := ⟨0, false⟩ }, { side := ⟨0, true⟩ }]

/-- So its device is snug. -/
example : ({ trapped with environment := { device := crossed, media := nofun } } :
    Model).device.IsSnug crossed.portAxes :=
  (Model.isFit_device (by decide +kernel) (by decide +kernel)).isSnug

/-- Two pillars that touch leave cusps between them, and do not pass. -/
example : ¬(Document.Shape.chamber (names := ⟨0, 0, 0, 1, 0⟩)
    [.cylinder ![3 / 2, 1, 0] ⟨1 / 2, by norm_num⟩ ⟨2, by norm_num⟩ false,
      .cylinder ![5 / 2, 1, 0] ⟨1 / 2, by norm_num⟩ ⟨2, by norm_num⟩ false]
      (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true []).facesOneWay := by
  decide +kernel

/-- Neither do two blocks that meet in an edge. -/
example : ¬(Document.Shape.chamber (names := ⟨0, 0, 0, 1, 0⟩)
    [.box ![1, 1 / 2, 0] ![⟨1, one_pos⟩, ⟨1 / 2, by norm_num⟩, ⟨1, one_pos⟩] false,
      .box ![3, 3 / 2, 0] ![⟨1, one_pos⟩, ⟨1 / 2, by norm_num⟩, ⟨1, one_pos⟩] false]
      (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true []).facesOneWay := by
  decide +kernel

/-- Cells in open space without signals are alone, so nothing is asked of their walls. -/
example : ({ trapped with environment := { media := nofun } } : Model).isSound := by
  decide +kernel

/-- The trap with a reservoir behind its first port, which is fed. -/
def refilled : Model :=
  { trapped with environment := {
      device := .chamber
        [.box ![0, 3 / 2, 0] ![⟨1, one_pos⟩, ⟨1 / 2, by norm_num⟩, ⟨1, one_pos⟩] false,
          .box ![3, 3 / 2, 0] ![⟨1, one_pos⟩, ⟨1 / 2, by norm_num⟩, ⟨1, one_pos⟩] false]
        (some { origin := ![1 / 2, 1 / 2, 0], shape := ![4, 2, 1] }) true
        [{ side := ⟨0, false⟩, reservoir := some 0 }, { side := ⟨0, true⟩ }]
      reservoirs := [{ volume := ⟨10, by norm_num⟩, feedFlow := 1 }]
      media := nofun } }

/-- The runs of this document converge as well, corners, flow, and reservoir included. -/
example : refilled.isSound ∧ refilled.isCovered := by
  decide +kernel

/-- A closed box, two long along each axis. -/
noncomputable def sealed : Device Empty := .box 0 (fun _ => 2) nofun nofun

/-- A place with one coordinate at an end lies on its wall. -/
theorem mem_wall {x : ℝ³} (inside : ∀ i, 0 ≤ x i ∧ x i ≤ 2) (i : Fin 3) (on : x i = 0 ∨ x i = 2) :
    x ∈ closure sealed.wall := by
  refine subset_closure ⟨?_, by simp⟩
  change x ∈ frontier (boxRegion _ _)
  have ordered (i : Fin 3) : (0 : Fin 3 → ℝ) i < 2 := two_pos
  rw [isOpen_boxRegion.frontier_eq, closure_boxRegion ordered]
  refine ⟨⟨fun i => (inside i).1, fun i => (inside i).2⟩, fun within => ?_⟩
  have := within i
  rcases on with on | on <;> simp [on] at this

/-- The places of the faces of its grid lie in it. -/
theorem closedBox_onFace (x : closedBox.shape.Face) (θ : Fin 3 → unitInterval) (i : Fin 3) :
    0 ≤ closedBox.onFace 0 x θ i ∧ closedBox.onFace 0 x θ i ≤ 2 := by
  have value : closedBox.onFace 0 x θ i =
      Lattice.coordinate x.2 i + (Function.update θ x.1 0 i : ℝ) := by
    simp [FluidGrid.onFace, placeIn, closedBox, FluidGrid.around]
  have most : ∀ (x : closedBox.shape.Face) (i : Fin 3),
      Lattice.coordinate x.2 i + (if i = x.1 then 0 else 1) ≤ 2 := by decide
  have most := most x i
  rw [value]
  refine ⟨add_nonneg (Nat.cast_nonneg _) (Function.update θ x.1 0 i).2.1, ?_⟩
  by_cases same : i = x.1
  · rw [ite_eq_left same] at most
    rw [same, Function.update_self]
    rw [same] at most
    simpa using most
  · rw [ite_eq_right same] at most
    have := (Function.update θ x.1 0 i).2.2
    have : (Lattice.coordinate x.2 i : ℝ) + 1 ≤ 2 := by exact_mod_cast most
    linarith

/-- Every one of them is near a wall, on a grid as coarse as this. -/
theorem closedBox_isNearWall (x : closedBox.shape.Face) (θ : Fin 3 → unitInterval) :
    closedBox.IsNearWall sealed (closedBox.onFace 0 x θ) := by
  have inside := closedBox_onFace x θ
  set p := closedBox.onFace 0 x θ
  refine ⟨p - p 0 • EuclideanSpace.single 0 1, mem_wall (fun i => ?_) 0 (.inl (by simp)), ?_⟩
  · by_cases first : i = 0
    · subst first
      simp
    · simpa [first] using inside i
  · rw [dist_eq_norm, sub_sub_cancel, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (inside 0).1]
    refine (inside 0).2.trans ?_
    norm_num [closedBox, FluidGrid.around]

/-- The grid of two sites along each axis is laid over it. -/
theorem closedBox_isLaidOver : closedBox.IsLaidOver 0 sealed nofun nofun 0 where
  deep axis := by fin_cases axis <;> decide
  clear := by decide
  inside t _ := by
    have most : ∀ (t : closedBox.shape.Sites) (i : Fin 3), Lattice.coordinate t i + 1 ≤ 2 := by
      decide
    intro x x_mem i
    obtain ⟨low, high⟩ := x_mem i
    have most : (Lattice.coordinate t i : ℝ) + 1 ≤ 2 := by exact_mod_cast most t i
    have least : (0 : ℝ) ≤ Lattice.coordinate t i := Nat.cast_nonneg _
    simp only [closedBox, FluidGrid.around, PiLp.zero_apply, zero_add, mul_one] at low high
    exact ⟨least.trans_lt low, high.trans_le most⟩
  covers x x_mem := by
    let b (i : Fin 3) : Fin 2 := if x i < 1 then 0 else 1
    have near (i : Fin 3) : ((b i : ℕ) : ℝ) ≤ x i ∧ x i ≤ (b i : ℕ) + 1 := by
      obtain ⟨low, high⟩ := x_mem i
      replace low : 0 < x i := low
      by_cases first : x i < 1
      · simp [b, first, low.le, first.le]
      · simp only [b, first, ite_false, Fin.val_one, Nat.cast_one]
        exact ⟨not_lt.mp first, high.le.trans (by norm_num)⟩
    refine ⟨(b 0, b 1, b 2), rfl, ?_⟩
    have same (i : Fin 3) : Lattice.coordinate (nx := 2) (ny := 2) (nz := 2) (b 0, b 1, b 2) i =
        b i := by fin_cases i <;> rfl
    let θ (i : Fin 3) : unitInterval := ⟨x i - (b i : ℕ), by linarith [(near i).1],
      by linarith [(near i).2]⟩
    convert FluidGrid.placeIn_mem_closure_tile (g := closedBox) (o := 0) (fun _ => one_pos)
      (b 0, b 1, b 2) θ using 1
    ext i
    have own := same i
    simp only [closedBox, FluidGrid.around] at own ⊢
    simp [placeIn, own, θ]
  closed t d _ idle θ := by
    have ends : ∀ t d, closedBox.carries (closedBox.sideOf t d) = false →
        Lattice.coordinate (closedBox.sideOf t d).2 d.1 = 0 ∨
          Lattice.coordinate (closedBox.sideOf t d).2 d.1 = 2 := by decide
    have value : closedBox.onFace 0 (closedBox.sideOf t d) θ d.1 =
        Lattice.coordinate (closedBox.sideOf t d).2 d.1 := by
      have own : Function.update θ (closedBox.sideOf t d).1 0 d.1 = 0 := Function.update_self ..
      change (0 : ℝ) + (Lattice.coordinate (closedBox.sideOf t d).2 d.1 +
        (Function.update θ (closedBox.sideOf t d).1 0 d.1 : ℝ)) * 1 = _
      rw [own]
      simp
    refine mem_wall (closedBox_onFace _ θ) d.1 ?_
    rw [value]
    exact (ends t d idle).imp (fun zero => by simp [zero]) fun two => by simp [two]
  beside x _ _ _ _ _ θ := closedBox_isNearWall x θ
  rim x _ _ _ _ := .inl (closedBox_isNearWall x)
  port x up carries edge := by
    have none : ∀ (x : closedBox.shape.Face) (up : Bool), closedBox.carries x →
        (if up then closedBox.shape.upperSite x.1 x.2 else closedBox.shape.lowerSite x.1 x.2) ≠
          none := by decide
    exact absurd edge (none x up carries)
  along _ := nofun

/-- A solve over it that finds no flow. -/
example : closedBox.IsSolveOver 0 sealed nofun nofun 0 0 0 0 0 0 3 3 0 0 0 where
  h_pos _ := one_pos
  h_le := by simp [closedBox, FluidGrid.around]
  laid := closedBox_isLaidOver
  sheltered := ⟨0, closedBox_isSheltered 0, by
    norm_num [closedBox, FluidGrid.around, Shape.dim]⟩
  drag_nonneg _ := le_rfl
  dragged _ _ := by simp
  pushed _ _ := by simp [unpushed]
  idle _ _ := rfl
  balance x _ := by
    have none (side : Option closedBox.shape.Sites) :
        side.elim (0 : ℝ) (0 : closedBox.shape.Sites → ℝ) = 0 := by cases side <;> rfl
    simp [FluidGrid.force, unpushed, none]
  leaks := by simp [FluidGrid.leak]

/-- Still fluid solves the shallow flow in it. -/
example : closedBox.IsShallowSolve 0 sealed nofun (fun _ => 1) (fun _ => 0) (fun _ => 1) 0 0 0
    (∑ a, closedBox.h a) 0 0 0 where
  h_pos _ := one_pos
  h_le := le_rfl
  fills := closedBox_isLaidOver.toFills
  wide a := one_pos.trans (closedBox_isLaidOver.deep a)
  resists _ _ _ _ := by simp
  pushed _ _ _ _ _ := by simp
  idle _ _ := rfl
  balance x _ := by
    have none (side : Option closedBox.shape.Sites) :
        side.elim (0 : ℝ) (0 : closedBox.shape.Sites → ℝ) = 0 := by cases side <;> rfl
    have unpushed : closedBox.meanBeside 0 x = 0 := by
      unfold FluidGrid.meanBeside
      split <;> simp
    simp [FluidGrid.force, FluidGrid.halvesBeside, none, unpushed]
  leaks := by
    have : 0 ≤ ∑ a, closedBox.h a := Finset.sum_nonneg fun _ _ => zero_le_one
    simpa [FluidGrid.leak] using this

/-- A cell that reads the whole of the box evenly. -/
noncomputable def evenly : Kernel sealed where
  w _ := sealed.Ω.indicator fun _ => 1 / 8
  nonneg _ _ := Set.indicator_nonneg (fun _ _ => by norm_num) _
  supported _ _ outside := Set.indicator_of_notMem outside _
  integrable _ := (MeasureTheory.integrable_indicator_iff sealed.open_Ω.measurableSet).mpr
    (MeasureTheory.integrableOn_const (isBounded_boxRegion _ _).measure_lt_top.ne)
  integral_eq_one _ _ := by
    have size : MeasureTheory.volume.real sealed.Ω = 8 := by
      change (MeasureTheory.volume (boxRegion 0 fun _ => 2)).toReal = 8
      rw [volume_boxRegion]
      norm_num
    rw [MeasureTheory.integral_indicator sealed.open_Ω.measurableSet,
      MeasureTheory.setIntegral_const, size]
    norm_num

/-- Still water has no velocity and no gradient. -/
theorem still_water : ∀ᵐ x ∂sealed.volume, (0 : sealed.VelocityField).fst x = 0 ∧
    (0 : sealed.VelocityField).snd x = 0 := by
  have velocity := MeasureTheory.Lp.coeFn_zero ℝ³ 2 sealed.volume
  have gradient := MeasureTheory.Lp.coeFn_zero VelocityGradient 2 sealed.volume
  exact velocity.and gradient

/-- One cell in still water, which gives the fluid what it reads, is carried by it, and climbs a
signal of which there is none. -/
noncomputable def stillCell : Stirring Unit ℝ (Unit → Unit → ℝ) sealed (fun _ => evenly) 1 where
  z _ := 0
  u _ := 0
  grip := .clings
  stating := ∅
  P _ := nofun
  seen _ _ := 0
  heard _ := 0
  rod _ _ := rod
  weight _ _ _ := 1 / 8
  ζ _ _ := 1
  give c _ φ _ := φ c
  f _ _ φ h := φ () 0 + h () ()
  μ := 1
  r := 1
  L := 1
  W := 1
  least := 1
  μ_pos := one_pos
  r_pos := one_pos
  L_nonneg := zero_le_one
  W_nonneg := zero_le_one
  least_pos := one_pos
  seen_eq _ _ _ := by
    rw [Kernel.read_eq, MeasureTheory.integral_congr_ae (g := 0)
      (still_water.mono fun x same => by rw [same.1, smul_zero, Pi.zero_apply])]
    simp
  law := ⟨by simp, fun t _ => by simp⟩
  continuous_rate := continuousOn_const
  continuous_heard := continuousOn_const
  continuous_u := continuousOn_const
  continuous_P := nofun
  flow _ _ := show sealed.IsWeakFlow _ _ _ _ _ from {
    clings := Submodule.zero_mem _
    balance := ⟨0, ⟨contDiff_const, .zero, 0, nofun⟩, fun W _ _ => by
      have there := sealed.restrict_volume ▸ MeasureTheory.ae_restrict_of_ae (s := sealed.Ω)
        still_water
      rw [MeasureTheory.integral_congr_ae (g := 0) (there.mono fun x same => by
        rw [same.1, same.2]
        simp [gradient])]
      simp⟩ }
  weight_eq _ _ _ _ _ _ inside := Set.indicator_of_mem inside fun _ => (1 / 8 : ℝ)
  weight_le _ _ _ _ _ _ _ := by norm_num
  weight_steady _ _ _ _ _ _ _ _ _ := by simp
  weight_follows _ _ _ _ _ _ _ := by simp
  ζ_ge _ := .inr fun _ _ _ _ => le_rfl
  ζ_follows _ _ _ _ _ := by simp
  give_follows _ _ y _ φ h _ c := by
    rw [one_mul]
    exact (norm_le_pi_norm (φ - fun _ => (0 : ℝ³)) c).trans
      (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (norm_nonneg (y - 0))) (norm_nonneg (h - 0)))
  give_contracts _ _ _ _ _ _ _ := le_rfl
  f_follows _ _ y _ φ h _ := by
    have read : ‖φ () 0‖ ≤ ‖φ‖ := (PiLp.norm_apply_le (φ ()) 0).trans (norm_le_pi_norm φ ())
    have all : φ - (fun _ => 0) = φ := sub_zero φ
    rw [one_mul, all]
    simp only [PiLp.zero_apply, Pi.zero_apply, add_zero, sub_zero]
    linarith [norm_add_le (φ () 0) (h () ()), norm_nonneg y, norm_le_pi_norm (h ()) (),
      norm_le_pi_norm h ()]

/-- What is not there does not change. -/
theorem absent_isWeakLaw : IsWeakLaw sealed.value 1 (fun _ => (0 : sealed.SoluteField).fst)
    fun _ => sealed.push 0 where
  continuousOn := continuousOn_const
  rate_square := by
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp⟩
    exact MeasureTheory.memLp_const (sealed.push 0)
  weak φ := by
    simp only [map_zero, _root_.zero_apply]
    exact ⟨by simp, fun t _ => by simp⟩

/-- A signal that is not there is driven by nothing. -/
theorem absent_isDrivenSignal : sealed.IsDrivenSignal 1 0 (fun _ => nofun) (fun _ => 0)
    (fun _ _ => 1) (fun _ => 0) fun _ => 0 where
  lipschitz := ⟨0, nofun⟩
  unused := ⟨∅, nofun⟩
  square := .zero
  drive_square := .zero
  mem := .of_forall fun _ _ => by
    rw [show (nofun : Empty → ℝ) = 0 from funext nofun]
    exact sealed.differences.zero_mem
  le _ _ := by
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 sealed.volume] with x none
    exact (abs_eq_zero.mpr none).le
  law := absent_isWeakLaw
  carries := .of_forall fun _ _ => by
    filter_upwards [MeasureTheory.ae_mono sealed.restrict_le_volume
      (MeasureTheory.Lp.coeFn_zero ℝ 2 sealed.volume), MeasureTheory.ae_mono
        sealed.restrict_le_volume (MeasureTheory.Lp.coeFn_zero ℝ³ 2 sealed.volume)]
          with x value slope
    have none : ((0 : sealed.SoluteField).snd : ℝ³ → ℝ³) x = 0 := slope
    have none' : ((0 : sealed.SoluteField).fst : ℝ³ → ℝ) x = 0 := value
    simp only [none, none', zero_smul, smul_zero, sub_zero]
  levels := .of_forall fun _ _ => sealed.levelFields.zero_mem
  continuous_u := continuousOn_const
  continuous_𝒟 := continuousOn_const

/-- The cell takes up and breaks down a signal, in proportion to what is there. -/
noncomputable example : Hearing stillCell where
  p _ _ := 0
  drive _ _ := 0
  level _ _ := nofun
  spreads _ _ _ := 1
  near _ _ _ := 1 / 8
  releases _ _ _ _ := 0
  takes _ _ h c := h c ()
  feed _ _ := 0
  loses _ _ _ _ := 1
  rate := 1
  most := 0
  rate_nonneg := zero_le_one
  most_nonneg := le_rfl
  driven _ := absent_isDrivenSignal
  p_nonneg _ _ _ := by
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 sealed.volume] with x none using none.ge
  heard_eq _ _ _ _ := by
    have there := sealed.restrict_volume ▸ MeasureTheory.ae_restrict_of_ae (s := sealed.Ω)
      (MeasureTheory.Lp.coeFn_zero ℝ 2 sealed.volume)
    rw [MeasureTheory.integral_congr_ae (g := 0) (there.mono fun x (none : _ = (0 : ℝ)) => by
      change 1 / 8 * ((0 : sealed.SoluteField).fst : ℝ³ → ℝ) x = 0
      rw [show ((0 : sealed.SoluteField).fst : ℝ³ → ℝ) x = 0 from none, mul_zero])]
    simp [stillCell]
  fed _ _ _ j j_mem := absurd j_mem (Finset.notMem_empty j)
  overflow_nonneg _ _ j j_mem := absurd j_mem (Finset.notMem_empty j)
  made _ _ _ := by
    filter_upwards [MeasureTheory.ae_mono sealed.restrict_le_volume
      (MeasureTheory.Lp.coeFn_zero ℝ 2 sealed.volume)] with x value
    have none : ((0 : sealed.SoluteField).fst : ℝ³ → ℝ) x = 0 := value
    simp only [madeBy, none, mul_zero, sub_zero]
  near_measurable _ _ _ := MeasureTheory.aestronglyMeasurable_const
  near_mem _ _ _ _ _ _ _ := by norm_num
  near_follows _ _ _ _ _ _ _ := by simp
  releases_follow _ _ _ _ _ _ _ _ _ _ := by
    simp only [sub_self, abs_zero]
    positivity
  takes_mem _ _ _ _ _ _ h_nonneg _ c := ⟨h_nonneg c (), (one_mul _).ge⟩
  takes_follow _ _ _ y _ h _ _ c := by
    rw [one_mul]
    exact ((norm_le_pi_norm ((h - stillCell.heard _) c) ()).trans
      (norm_le_pi_norm (h - stillCell.heard _) c)).trans (le_add_of_nonneg_left (norm_nonneg _))
  loses_mem _ _ _ _ _ _ _ _ _ _ := ⟨zero_le_one, le_rfl⟩
  loses_follow _ _ _ _ _ _ _ _ _ _ := by
    simp only [sub_self, abs_zero]
    positivity
  spreads_follow _ _ _ _ _ _ _ := by
    simp only [sub_self, abs_zero]
    positivity

/-! ## Cells under flow -/

/-- One cell that reads one unknown of the flow, held by friction and pushed by a contact. -/
def oneCell : MomentumExchange Unit Unit where
  w _ _ := 1
  V := 1
  μ := 1
  ζ _ := 1
  s _ := 1
  contact _ := 1
  V_pos := one_pos
  μ_pos := one_pos
  ζ_pos _ := one_pos
  s_nonneg _ := zero_le_one
  w_nonneg _ _ := zero_le_one
  sum_w_le_one _ := by simp

/-- Every velocity it reads leads to a next one. -/
example {ι : Type*} [Fintype ι] (grid : StaggeredGrid Unit ι) (f uOld : Unit → ℝ) :
    ∃ uNew p, oneCell.IsStep grid f uOld uNew p := by
  obtain ⟨u, ⟨p, flow⟩, -⟩ := StaggeredGrid.existsUnique_velocity
    (grid := grid.withDrag oneCell.d oneCell.d_nonneg) (f + oneCell.source uOld)
  exact ⟨u, p, flow⟩

/-! ## A method -/

/-- One cell that grows by its own size in a unit of time and never divides. Its mechanics are on,
so each step solves a contact problem, in which nothing touches the cell. -/
def growing : Model where
  names := ⟨0, 0, 0, 1, 0⟩
  strain _ := { growth := some (.constant 1), founders := [{}] }
  environment := { media := nofun }

/-- It starts with one cell. -/
theorem growing_alive : (growing.founding 0).alive.card = 1 := by
  decide +kernel

/-- No event ever comes to the cell, for almost all draws, so its history is clean. -/
theorem growing_path (T : ℝ) (T_nonneg : 0 ≤ T) : ∀ᵐ draws ∂Draws.law,
    Model.Path draws T True (growing.founding 0) 0 (Model.advance (growing.founding 0) T) := by
  have sound : growing.isSound := by decide +kernel
  have covered : growing.isCovered := by decide +kernel
  obtain ⟨limits, reach, inRange⟩ :=
    Model.IsStart.exists_inRange sound (Model.isStart_founding sound 0)
  filter_upwards [Draws.ae_wait_pos] with draws wait_pos
  have path := Model.Path.rest (draws := draws) (clean := True) (T := T)
    (state := growing.founding 0) T_nonneg ?_
  · rwa [show T - (growing.founding 0).t = T from sub_zero T] at path
  rintro t ⟨t_nonneg, -⟩ name ⟨cause, past⟩
  refine absurd past (not_le.mpr ?_)
  have solves := Model.isSolution_solutionOf sound covered inRange t_nonneg
  by_cases alive : name ∈ (growing.founding 0).alive
  swap
  · cases cause with
    | inl kind => exact (dite_eq_right alive).trans_lt (by norm_num)
    | inr sort => exact (dite_eq_right alive).trans_lt (by norm_num)
  let i : (growing.founding 0).alive := ⟨name, alive⟩
  have marks (j : (growing.founding 0).alive) :
      ((Model.advance (growing.founding 0) t).cell j).mark = ((growing.founding 0).cell j).mark :=
    solves.mark t ⟨t_nonneg, le_rfl⟩ j
  cases cause with
  | inl kind =>
    refine (Model.marginOf_eq (state := Model.advance (growing.founding 0) t) i kind).trans_lt ?_
    cases kind with
    | divisionLength => exact neg_one_lt_zero
    | divisionCondition => exact (min_le_left _ _).trans_lt neg_one_lt_zero
    | death => exact neg_one_lt_zero
    | change k => exact k.elim0
    | joint =>
      unfold Model.margin Contacts.past
      refine (Finset.sup'_lt_iff _).mpr fun (j : (growing.founding 0).alive) _ => ?_
      have apart : ¬ ((Model.advance (growing.founding 0) t).cell i).mark.who.2.Joins
          ((Model.advance (growing.founding 0) t).cell j).mark.who.2 := by
        rw [marks i, marks j]
        exact fun joins => Bool.false_ne_true joins.1
      exact (ite_eq_right apart).trans_lt neg_one_lt_zero
    | detach up =>
      have none : ((Model.advance (growing.founding 0) t).cell i).mark.links up = 0 := by
        rw [marks i]
        rfl
      exact (ite_eq_left none).trans_lt neg_one_lt_zero
  | inr sort =>
    refine (dite_eq_left alive).trans_lt ?_
    have none (s : ℝ) (s_mem : s ∈ Set.Icc 0 t) :
        growing.events.hazard ((Model.solutionOf (growing.founding 0) t).posture
          (growing.founding 0).t s) i sort = 0 := by
      have mark := solves.mark s s_mem i
      cases sort with
      | tumble =>
        unfold Model.events Model.hazard Model.tumbling
        simp [Model.strainOf, growing, Document.Strain.valueOf]
      | react strain j => exact j.elim0
      | meet target =>
        unfold Model.events Model.hazard Model.meeting Document.Strain.meeting
        simp [Model.strainOf, growing]
      | shed m => exact (congrArg (· * _) (max_self _)).trans (zero_mul _)
      | bind up => exact ite_eq_left (show growing.linkLaw.strength = 0 from by
          simp [Model.linkLaw, growing])
      | unbind up =>
        refine (congrArg (fun links : ℕ => (links : ℝ) * _) (congrArg (·.links up) mark)).trans ?_
        exact (congrArg (· * _) Nat.cast_zero).trans (zero_mul _)
    have waited : ((Model.advance (growing.founding 0) t).cell i).waited sort = 0 := by
      have still := (intervalIntegral.integral_congr (μ := MeasureTheory.volume)
        (g := fun _ => (0 : ℝ))
        fun s s_mem => none s (by rwa [Set.uIcc_of_le t_nonneg] at s_mem)).trans
          intervalIntegral.integral_zero
      have start : ((Model.solutionOf (growing.founding 0) t).cell 0 i).waited sort = 0 := by
        rw [solves.cell_start]
        exact congrFun ((Model.isStart_founding sound 0).waited_eq i) sort
      exact ((solves.waits i sort).eq t ⟨t_nonneg, le_rfl⟩).trans
        ((congrArg₂ (· + ·) start still).trans (add_zero 0))
    change ((Model.advance (growing.founding 0) t).cell i).waited sort - _ < 0
    rw [waited, zero_sub]
    exact neg_neg_of_pos (wait_pos _)

/-- So the method computes this document, and nothing is left to assume. -/
example (T : ℝ) (T_nonneg : 0 ≤ T) : growing.StepsApproach (growing.founding 0) T
    fun _ => Model.advance (growing.founding 0) T := by
  have sound : growing.isSound := by decide +kernel
  obtain ⟨_, inRange⟩ := Model.IsStart.exists_inRange sound (Model.isStart_founding sound 0)
  exact Model.stepsApproach sound (by decide +kernel) (by decide +kernel) inRange
    ((growing_path T T_nonneg).mono fun _ path => ⟨0, path⟩)
