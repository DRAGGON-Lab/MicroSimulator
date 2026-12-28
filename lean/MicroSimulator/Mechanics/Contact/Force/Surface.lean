module

public import MicroSimulator.Mechanics.Contact.Law /- ContactForce -/
public import MicroSimulator.Mechanics.Contact.Force.Touch /- Touch, endsLoad, Obstacle.load -/

/-!
# Surfaces that push on a cell

To the rest of a model, a flat wall, a round one, and an obstacle are all a *surface*: something
that does to a cell, by its place alone, the four things that `ContactForce` lists. It pushes,
turns, loads, and presses. How hard it presses is the sum of the sizes of its pushes, with which the
friction on the cell grows. A surface also lies at some gap from each pole of a cell, which decides
how readily links bind there.

`Surface.IsRegular` is what a model needs of a surface among cells with radii from `thin` to
`thick`. What it does has no jump. A load and a pressing are not negative. And the force grows at
most in proportion to how far out the cell is, so that no wall throws a cell to infinity in finite
time. Walls that push at the ends of a cell are regular where their push on a point is
(`isRegular_ofEnds`), which covers a flat wall and a round one that is wider than the cell, and so
is every obstacle (`isRegular_ofObstacle`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **A lever never lifts a load.** -/
theorem contactLoad_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {short : ℝ}
    (short_pos : 0 < short) (p F : E) (s l : ℝ) : 0 ≤ contactLoad short p F s l := by
  unfold contactLoad contactLever
  have half : 0 ≤ max (-⟪p, F⟫ / 2) (-(-⟪p, F⟫ / 2)) := by
    rcases le_total 0 (-⟪p, F⟫ / 2) with nonneg | nonpos
    · exact nonneg.trans (le_max_left _ _)
    · exact (neg_nonneg.mpr nonpos).trans (le_max_right _ _)
  have wide : 0 < max l short := lt_max_of_lt_right short_pos
  have share : 0 ≤ 1 - min 1 (l / short) := sub_nonneg.mpr (min_le_left _ _)
  have := le_max_left 0 (s * -⟪p, F⟫)
  positivity

/-- **Surfaces**: what each does to a cell at a place. -/
structure Surface where
  /-- the force -/
  F : RodPlace ℝ³ → ℝ³
  /-- the moment of the force along the axis -/
  Q : RodPlace ℝ³ → ℝ³
  /-- the axial load -/
  load : RodPlace ℝ³ → ℝ
  /-- how hard the surface presses -/
  pressing : RodPlace ℝ³ → ℝ
  /-- how far from the surface the cell is at a pole, less than nothing where it overlaps -/
  gap : RodPlace ℝ³ → Bool → ℝ
  /-- its contacts with the cell, each with its place along the axis -/
  touches : List (RodPlace ℝ³ → ℝ × Touch ℝ³)

namespace Surface

variable {thin thick : ℝ}

/-- **A regular surface** has no jump, presses, and pushes no harder than in proportion to how far
out a cell is, among cells with radii from `thin` to `thick`. -/
structure IsRegular (surface : Surface) (thin thick : ℝ) : Prop where
  /-- the force has no jump -/
  isSteady_F : ∀ R, IsSteady (rodsWithin ℝ³ thin thick R) surface.F
  /-- the moment has no jump -/
  isSteady_Q : ∀ R, IsSteady (rodsWithin ℝ³ thin thick R) surface.Q
  /-- the load has no jump -/
  isSteady_load : ∀ R, IsSteady (rodsWithin ℝ³ thin thick R) surface.load
  /-- the pressing has no jump -/
  isSteady_pressing : ∀ R, IsSteady (rodsWithin ℝ³ thin thick R) surface.pressing
  /-- the gap at a pole has no jump -/
  isSteady_gap : ∀ R up, IsSteady (rodsWithin ℝ³ thin thick R) fun x => surface.gap x up
  /-- the force grows at most in proportion to how far out the cell is -/
  exists_norm_F_le : ∃ A, 0 ≤ A ∧ ∀ R, ∀ x ∈ rodsWithin ℝ³ thin thick R, ‖surface.F x‖ ≤ A * (1 + R)

/-- **A surface presses** where its load and its pressing on a cell with a radius are not
negative. -/
structure Presses (surface : Surface) : Prop where
  /-- a load presses and never pulls -/
  load_nonneg : ∀ x : RodPlace ℝ³, 0 < x.2.2.2 → 0 ≤ surface.load x
  /-- a pressing is a size -/
  pressing_nonneg : ∀ x, 0 ≤ surface.pressing x

/-! ### Walls that push at the ends -/

/-- **A wall that pushes at both ends** of a cell, by its contact with each point. -/
noncomputable def ofEnds (push : ℝ → ℝ³ → ℝ³) (touch : ℝ → ℝ³ → Touch ℝ³) : Surface where
  F := endsForce push
  Q := endsMoment push
  load := endsLoad push
  pressing x := ‖push x.2.2.2 (rodPoint x (-(x.2.2.1 / 2)))‖ +
    ‖push x.2.2.2 (rodPoint x (x.2.2.1 / 2))‖
  gap x up := (touch x.2.2.2 (poleAt x up)).φ
  touches := [fun x => (-(x.2.2.1 / 2), touch x.2.2.2 (rodPoint x (-(x.2.2.1 / 2)))),
    fun x => (x.2.2.1 / 2, touch x.2.2.2 (rodPoint x (x.2.2.1 / 2)))]

/-- Such a wall presses. -/
theorem presses_ofEnds (push : ℝ → ℝ³ → ℝ³) (touch : ℝ → ℝ³ → Touch ℝ³) :
    (ofEnds push touch).Presses where
  load_nonneg x r_pos :=
    have short_pos : 0 < shortLength x.2.2.2 := by unfold shortLength; positivity
    add_nonneg (contactLoad_nonneg short_pos _ _ _ _) (contactLoad_nonneg short_pos _ _ _ _)
  pressing_nonneg _ := add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **A push on a point grows at most in proportion** to how far out the point is, for cells no
thicker than `thick`. -/
def IsLinearPush (thick : ℝ) (push : ℝ → ℝ³ → ℝ³) : Prop :=
  ∃ A, 0 ≤ A ∧ ∀ r ∈ Set.Ioc 0 thick, ∀ p, ‖push r p‖ ≤ A * (1 + ‖p‖)

/-- A point of the centerline is no farther out than twice the size of the region. -/
theorem norm_rodPoint_le {R s : ℝ} {x : RodPlace ℝ³} (within : x ∈ rodsWithin ℝ³ thin thick R)
    (s_le : |s| ≤ x.2.2.1 / 2) : ‖rodPoint x s‖ ≤ 2 * R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := mul_le_of_le_one_right (abs_nonneg s) within.2.1
  linarith [within.1, within.2.2.1.1, within.2.2.1.2]

/-- The gap at a pole is steady where the gap from a point is. -/
theorem _root_.MicroSimulator.IsSteadyGap.atPole {gap : ℝ → ℝ³ → ℝ}
    (steady : IsSteadyGap thin thick gap) (R : ℝ) (up : Bool) :
    IsSteady (rodsWithin ℝ³ thin thick R) fun x => gap x.2.2.2 (poleAt x up) :=
  steady R _ ((IsSteady.const _).mul isSteady_half)

/-- **A wall that pushes at the ends is regular** where its push on a point is steady and grows at
most in proportion, and the gap from a point is steady. -/
theorem isRegular_ofEnds (thin_pos : 0 < thin) {push : ℝ → ℝ³ → ℝ³}
    {touch : ℝ → ℝ³ → Touch ℝ³}
    (steady : IsSteadyPush thin thick push) (linear : IsLinearPush thick push)
    (steady_gap : IsSteadyGap thin thick fun r p => (touch r p).φ) :
    (ofEnds push touch).IsRegular thin thick where
  isSteady_F R := (isSteady_endsForce steady R).1
  isSteady_Q R := (isSteady_endsForce steady R).2
  isSteady_load R := isSteady_endsLoad thin_pos steady R
  isSteady_pressing R := by
    have half : IsSteady (rodsWithin ℝ³ thin thick R) fun x => x.2.2.1 / 2 := isSteady_half
    exact (steady R _ half.neg).norm.add (steady R _ half).norm
  isSteady_gap := steady_gap.atPole
  exists_norm_F_le := by
    obtain ⟨A, A_nonneg, A_le⟩ := linear
    refine ⟨4 * A, by positivity, fun R x within => ?_⟩
    have radius : x.2.2.2 ∈ Set.Ioc 0 thick :=
      ⟨thin_pos.trans_le within.2.2.2.1, within.2.2.2.2⟩
    have half_nonneg : 0 ≤ x.2.2.1 / 2 := by linarith [within.2.2.1.1]
    have each (s : ℝ) (s_le : |s| ≤ x.2.2.1 / 2) :
        ‖push x.2.2.2 (rodPoint x s)‖ ≤ A * (1 + 2 * R) :=
      (A_le _ radius _).trans (by gcongr; exact norm_rodPoint_le within s_le)
    have first := each (-(x.2.2.1 / 2)) (by rw [abs_neg, abs_of_nonneg half_nonneg])
    have last := each (x.2.2.1 / 2) (abs_of_nonneg half_nonneg).le
    refine (norm_add_le _ _).trans ((add_le_add first last).trans ?_)
    linarith

/-- The push of a flat wall grows at most in proportion. -/
theorem isLinearPush_plane {k : ℝ} (k_nonneg : 0 ≤ k) (o n : ℝ³) :
    IsLinearPush thick (planePush k o n) := by
  refine ⟨k * (|thick| + ‖n‖ * (1 + ‖o‖)) * ‖n‖, by positivity, fun r r_mem p => ?_⟩
  unfold planePush
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have along : |⟪n, p - o⟫| ≤ ‖n‖ * (‖p‖ + ‖o‖) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_sub_le _ _)
  have overlap : max 0 (r - ⟪n, p - o⟫) ≤ (|thick| + ‖n‖ * (1 + ‖o‖)) * (1 + ‖p‖) := by
    refine max_le (by positivity) ?_
    have := neg_abs_le ⟪n, p - o⟫
    have := r_mem.2.trans (le_abs_self thick)
    nlinarith [mul_nonneg (abs_nonneg thick) (norm_nonneg p),
      mul_nonneg (norm_nonneg n) (mul_nonneg (norm_nonneg o) (norm_nonneg p)), norm_nonneg n]
  calc k * max 0 (r - ⟪n, p - o⟫) * ‖n‖ ≤
        k * ((|thick| + ‖n‖ * (1 + ‖o‖)) * (1 + ‖p‖)) * ‖n‖ := by gcongr
    _ = _ := by ring

/-- The push of a round wall grows at most in proportion, for a wall wider than every cell. -/
theorem isLinearPush_round {k W : ℝ} (k_nonneg : 0 ≤ k) (o : ℝ³) (across : ℝ³ →L[ℝ] ℝ³)
    (fits : thick < W) : IsLinearPush thick (roundPush k W o across) := by
  refine ⟨k * ‖across‖ * (1 + ‖o‖), by positivity, fun r r_mem p => ?_⟩
  set v := across (p - o) with v_eq
  have clear : 0 < W - r := by linarith [r_mem.2]
  have wide : 0 < max ‖v‖ (W - r) := lt_max_of_lt_right clear
  have overlap : max 0 (‖v‖ + r - W) ≤ ‖v‖ := max_le (norm_nonneg _) (by linarith)
  have share : (max ‖v‖ (W - r))⁻¹ * ‖v‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ wide, mul_one]
    exact le_max_left _ _
  have size : ‖v‖ ≤ ‖across‖ * (‖p‖ + ‖o‖) :=
    (across.le_opNorm _).trans (by gcongr; exact norm_sub_le _ _)
  unfold roundPush
  rw [← v_eq, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_assoc]
  calc k * max 0 (‖v‖ + r - W) * ((max ‖v‖ (W - r))⁻¹ * ‖v‖) ≤ k * ‖v‖ * 1 := by gcongr
    _ ≤ k * (‖across‖ * ((1 + ‖o‖) * (1 + ‖p‖))) := by
        rw [mul_one]
        refine mul_le_mul_of_nonneg_left (size.trans ?_) k_nonneg
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        nlinarith [mul_nonneg (norm_nonneg o) (norm_nonneg p)]
    _ = _ := by ring

/-! ### The contacts of a surface -/

/-- **A surface is made of its contacts** where what it does to a cell is what they do as springs,
among cells with radii from `thin` to `thick`. -/
structure IsMadeOfTouches (surface : Surface) (thin thick : ℝ) : Prop where
  /-- the force is that of the contacts -/
  F_eq : ∀ x : RodPlace ℝ³, 0 < x.2.2.2 →
    surface.F x = (surface.touches.map fun touch => (touch x).2.force).sum
  /-- so is the moment -/
  Q_eq : ∀ x : RodPlace ℝ³, 0 < x.2.2.2 →
    surface.Q x = (surface.touches.map fun touch => (touch x).1 • (touch x).2.force).sum
  /-- and the load, by the lever of each -/
  load_eq : ∀ x : RodPlace ℝ³, 0 < x.2.2.2 → surface.load x =
    (surface.touches.map fun touch => (touch x).2.strength * contactLever (-⟪x.2.1, (touch x).2.n⟫)
      (touch x).1 x.2.2.1 (shortLength x.2.2.2)).sum
  /-- the contacts are in order -/
  isSound : ∀ touch ∈ surface.touches, ∀ x : RodPlace ℝ³, 0 < x.2.2.2 → (touch x).2.IsSound
  /-- their places, their gaps, and their stiffness have bounds -/
  exists_le : ∀ R, ∃ B, ∀ touch ∈ surface.touches, ∀ x ∈ rodsWithin ℝ³ thin thick R,
    |(touch x).1| ≤ B ∧ |(touch x).2.φ| ≤ B ∧ (touch x).2.k ≤ B

/-- **A wall that pushes at the ends is made of two contacts**, where its push on a point is that
of its contact there. -/
theorem isMadeOfTouches_ofEnds {push : ℝ → ℝ³ → ℝ³} {touch : ℝ → ℝ³ → Touch ℝ³} {k : ℝ}
    (stiff : ∀ r p, (touch r p).k = k)
    (force_eq : ∀ r p, 0 < r → (touch r p).force = push r p)
    (none : ∀ r p, (touch r p).hold = 0) (sound : ∀ r p, 0 < r → (touch r p).IsSound)
    (steady_gap : IsSteadyGap thin thick fun r p => (touch r p).φ) :
    (ofEnds push touch).IsMadeOfTouches thin thick where
  F_eq x r_pos := by
    simp only [ofEnds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      force_eq _ _ r_pos, endsForce]
  Q_eq x r_pos := by
    simp only [ofEnds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      force_eq _ _ r_pos, endsMoment]
  load_eq x r_pos := by
    simp only [ofEnds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, endsLoad,
      ← force_eq _ _ r_pos, Touch.load_eq _ (none _ _) (sound _ _ r_pos).share_nonneg]
  isSound held mem x r_pos := by
    simp only [ofEnds, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact sound _ _ r_pos
  exists_le R := by
    have half : IsSteady (rodsWithin ℝ³ thin thick R) fun x => x.2.2.1 / 2 := isSteady_half
    obtain ⟨A, A_le⟩ := half.bounded
    obtain ⟨B, B_le⟩ := (steady_gap R _ half.neg).bounded
    obtain ⟨C, C_le⟩ := (steady_gap R _ half).bounded
    refine ⟨max (max A k) (max B C), fun held mem x within => ?_⟩
    simp only [ofEnds, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(abs_neg _).trans_le ((A_le x within).trans
          ((le_max_left _ _).trans (le_max_left _ _))),
        (B_le x within).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (stiff _ _).trans_le ((le_max_right _ _).trans (le_max_left _ _))⟩
    · exact ⟨(A_le x within).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (C_le x within).trans ((le_max_right _ _).trans (le_max_right _ _)),
        (stiff _ _).trans_le ((le_max_right _ _).trans (le_max_left _ _))⟩

/-! ### Obstacles -/

/-- **An obstacle** as a surface. -/
noncomputable def ofObstacle (wall : Obstacle ℝ³) : Surface where
  F := wall.force
  Q := wall.moment
  load := wall.load
  pressing x := (ofEnds wall.push wall.touch).pressing x + ‖wall.betweenPush x‖
  gap := (ofEnds wall.push wall.touch).gap
  touches := (ofEnds wall.push wall.touch).touches ++
    [fun x => (wall.between x, wall.betweenTouch x)]

/-- An obstacle presses. -/
theorem presses_ofObstacle (wall : Obstacle ℝ³) : (ofObstacle wall).Presses where
  load_nonneg x r_pos :=
    have short_pos : 0 < shortLength x.2.2.2 := by unfold shortLength; positivity
    add_nonneg ((presses_ofEnds _ wall.touch).load_nonneg x r_pos)
      (contactLoad_nonneg short_pos _ _ _ _)
  pressing_nonneg x := add_nonneg ((presses_ofEnds _ wall.touch).pressing_nonneg x) (norm_nonneg _)

/-- **An obstacle is regular.** -/
theorem isRegular_ofObstacle (thin_pos : 0 < thin) (wall : Obstacle ℝ³) :
    (ofObstacle wall).IsRegular thin thick := by
  have push_le {r : ℝ} (r_mem : r ∈ Set.Ioc 0 thick) :
      wall.k * (r + wall.skin r) ≤ wall.k * (2 * |thick|) := by
    refine mul_le_mul_of_nonneg_left ?_ wall.k_nonneg
    have : wall.skin r ≤ r / 20 := min_le_left _ _
    linarith [r_mem.1, r_mem.2.trans (le_abs_self thick)]
  have k_nonneg := wall.k_nonneg
  have linear : IsLinearPush thick wall.push :=
    ⟨wall.k * (2 * |thick|), by positivity, fun r r_mem p =>
      ((wall.norm_push_le r_mem.1 p).trans (push_le r_mem)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg p]))⟩
  have ends := isRegular_ofEnds (touch := wall.touch) thin_pos
    (wall.isSteady_push (thick := thick) thin_pos) linear (wall.isSteady_gap thin_pos)
  refine
    { isSteady_F := fun R => (wall.isSteady_force thin_pos).1
      isSteady_Q := fun R => (wall.isSteady_force thin_pos).2
      isSteady_load := fun R => wall.isSteady_load thin_pos thick R
      isSteady_pressing := fun R =>
        (ends.isSteady_pressing R).add (wall.isSteady_betweenPush thin_pos).norm
      isSteady_gap := ends.isSteady_gap
      exists_norm_F_le := ?_ }
  obtain ⟨A, A_nonneg, A_le⟩ := ends.exists_norm_F_le
  refine ⟨A + wall.k * (2 * |thick|), by positivity, fun R x within => ?_⟩
  have radius : x.2.2.2 ∈ Set.Ioc 0 thick :=
    ⟨thin_pos.trans_le within.2.2.2.1, within.2.2.2.2⟩
  have R_nonneg := (norm_nonneg _).trans within.1
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (A_le R x within) (((wall.norm_betweenPush_le radius.1).trans
    (push_le radius)).trans (le_mul_of_one_le_right (by positivity) (by linarith)))

/-- **An obstacle is made of three contacts**, one at each end of the cell and one between them. -/
theorem isMadeOfTouches_ofObstacle (thin_pos : 0 < thin) {wall : Obstacle ℝ³} (k_pos : 0 < wall.k) :
    (ofObstacle wall).IsMadeOfTouches thin thick := by
  have ends := isMadeOfTouches_ofEnds (thin := thin) (thick := thick)
    (touch := wall.touch) (fun _ _ => rfl)
    (fun _ p r_pos => wall.force_touch r_pos p) (fun _ _ => rfl)
      (fun _ p r_pos => wall.isSound_touch k_pos r_pos p) (wall.isSteady_gap thin_pos)
  refine
    { F_eq := fun x r_pos => ?_
      Q_eq := fun x r_pos => ?_
      load_eq := fun x r_pos => ?_
      isSound := fun touch mem x r_pos => ?_
      exists_le := fun R => ?_ }
  · simp only [ofObstacle, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Obstacle.force_betweenTouch r_pos]
    exact congrArg (· + _) (ends.F_eq x r_pos)
  · simp only [ofObstacle, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Obstacle.force_betweenTouch r_pos]
    exact congrArg (· + _) (ends.Q_eq x r_pos)
  · simp only [ofObstacle, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [← Touch.load_eq _ rfl (Obstacle.isSound_betweenTouch k_pos r_pos).share_nonneg,
      Obstacle.force_betweenTouch r_pos]
    exact congrArg (· + _) (ends.load_eq x r_pos)
  · rcases List.mem_append.mp mem with mem | mem
    · exact ends.isSound touch mem x r_pos
    · rw [List.mem_singleton.mp mem]
      exact Obstacle.isSound_betweenTouch k_pos r_pos
  · obtain ⟨A, A_le⟩ := ends.exists_le R
    have between := wall.isSteady_between (thick := thick) (R := R) thin_pos
    obtain ⟨B, B_le⟩ := between.bounded
    obtain ⟨C, C_le⟩ := (wall.isSteady_gap thin_pos R _ between).bounded
    refine ⟨max (max A wall.k) (max B C), fun touch mem x within => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · have le : A ≤ max (max A wall.k) (max B C) := (le_max_left _ _).trans (le_max_left _ _)
      obtain ⟨place, gap, stiff⟩ := A_le touch mem x within
      exact ⟨place.trans le, gap.trans le, stiff.trans le⟩
    · rw [List.mem_singleton.mp mem]
      exact ⟨(B_le x within).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (C_le x within).trans ((le_max_right _ _).trans (le_max_right _ _)),
        (le_max_right _ _).trans (le_max_left _ _)⟩

end Surface

end MicroSimulator
