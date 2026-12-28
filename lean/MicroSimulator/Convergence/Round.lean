module

public import MicroSimulator.Document.Check.Facing /- Round, Round.Stands, Round.Crosses -/
public import MicroSimulator.Document.Meaning.Region /- planar, atHeight -/
public import MicroSimulator.Flow.Stokes.Plates /- LeadsOut.add_keeps -/

/-!
# Round walls among blocks

A cylinder that blocks signals takes a round body from the fluid of a chamber, `Round.body`: a
pillar takes what is within its side and its ends, and a cylinder that holds the fluid takes all
that is beyond its side. This module finds the directions that lead out of the fluid at such bodies,
`Round.exists_leadsOut`, from what `Document.Check.Facing` decides.

A direction that leads out of the blocks leads out of what the cylinders leave of them too, if it
leads into each body that the place is on, `leadsOut_of_takes`. It leads into the body through its
side if it has a part toward the axis of a pillar, or away from that of a cylinder that holds the
fluid, `Round.lean`. At a place on the side the walls among the blocks usually leave one of the two
axes across the cylinder free, and the direction may have as large a part along it as one likes. If
they leave neither, the place is a corner of the blocks. If they leave the one along which the place
is level with the middle, the side touches a wall there. In both cases the coordinates are rational,
and `Round.Grips` has compared them. Where the sides of two cylinders cross, no block is near, and
the sum of the two directions toward their axes has a part toward each.
-/

@[expose] public section

open Set Filter Topology

namespace MicroSimulator

open Document

/-! ### Blocks away from their sides -/

/-- **Along an axis nothing changes** near a place whose coordinate is no bound of a block. -/
theorem Blocks.keeps_of_notMem_cuts {blocks : Blocks} {x : ℝ³} {i : Fin 3}
    (free : ∀ c ∈ blocks.cuts i, (c : ℝ) ≠ x i) (up : Bool) : Keeps blocks.region i up x := by
  have line : ContinuousAt (fun y : ℝ³ => y i) x := (PiLp.continuous_apply 2 _ i).continuousAt
  have each : ∀ᶠ y : ℝ³ in 𝓝 x, ∀ c ∈ blocks.cuts i,
      ((c : ℝ) < y i ↔ (c : ℝ) < x i) ∧ (y i < c ↔ x i < c) ∧ (c : ℝ) ≠ y i := by
    refine (List.finite_toSet (blocks.cuts i)).eventually_all.mpr fun c mem => ?_
    rcases (free c mem).lt_or_gt with lt | gt
    · filter_upwards [line.eventually (lt_mem_nhds lt)] with y y_lt
      exact ⟨iff_of_true y_lt lt, iff_of_false y_lt.not_gt lt.not_gt, y_lt.ne⟩
    · filter_upwards [line.eventually (gt_mem_nhds gt)] with y y_lt
      exact ⟨iff_of_false y_lt.not_gt gt.not_gt, iff_of_true y_lt gt, y_lt.ne'⟩
  rw [Keeps, nhds_prod_eq]
  filter_upwards [each.prod_mk each] with ⟨a, b⟩ ⟨a_near, b_near⟩ same _ b_mem
  have low {block : Block} (mem : block ∈ blocks.rooms ∨ block ∈ blocks.solids) {c : ℚ}
      (c_mem : c ∈ block.low i ∨ c ∈ block.high i) :
      ((c : ℝ) < a i ↔ (c : ℝ) < b i) ∧ (a i < c ↔ b i < c) ∧ ((c : ℝ) ≤ a i ↔ (c : ℝ) ≤ b i) ∧
        (a i ≤ c ↔ b i ≤ c) := by
    have cut := Blocks.mem_cuts mem c_mem
    obtain ⟨one, two, ne⟩ := a_near c cut
    obtain ⟨one', two', ne'⟩ := b_near c cut
    refine ⟨one.trans one'.symm, two.trans two'.symm, ?_, ?_⟩
    · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left ne, or_iff_left ne']
      exact one.trans one'.symm
    · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left ne.symm, or_iff_left ne'.symm]
      exact two.trans two'.symm
  obtain ⟨⟨room, room_mem, inside⟩, off⟩ := b_mem
  refine ⟨⟨room, room_mem, fun j => ?_⟩, fun solid mem full => off solid mem fun j => ?_⟩
  · by_cases at_axis : j = i
    · subst at_axis
      exact ⟨fun c c_mem => (low (.inl room_mem) (.inl c_mem)).1.mpr ((inside j).1 c c_mem),
        fun c c_mem => (low (.inl room_mem) (.inr c_mem)).2.1.mpr ((inside j).2 c c_mem)⟩
    · have := inside j
      rwa [← same j at_axis] at this
  · by_cases at_axis : j = i
    · subst at_axis
      exact ⟨fun c c_mem => (low (.inr mem) (.inl c_mem)).2.2.1.mp ((full j).1 c c_mem),
        fun c c_mem => (low (.inr mem) (.inr c_mem)).2.2.2.mp ((full j).2 c c_mem)⟩
    · have := full j
      rwa [same j at_axis] at this

namespace Round

variable (round : Round)

/-- How far a place is from the axis. -/
noncomputable def away (x : ℝ³) : ℝ :=
  ‖planar (x - WithLp.toLp 2 fun i => (round.center i : ℝ))‖

/-- **What the cylinder takes** from the fluid. The ends of one that holds the fluid are blocks, and
are not counted here. -/
def body : Set ℝ³ :=
  if round.holds then {x | ((round.radius : ℚ) : ℝ) ≤ round.away x}
  else {x | round.away x ≤ (round.radius : ℚ) ∧ |x 2 - round.center 2| ≤ (round.half : ℚ)}

/-- The square of the distance from the axis. -/
noncomputable def square (x : ℝ³) : ℝ :=
  (x 0 - round.center 0) ^ 2 + (x 1 - round.center 1) ^ 2

/-- **How far a step leads into the body** through its side: toward the axis of a pillar, and away
from that of a cylinder that holds the fluid. -/
noncomputable def lean (x v : ℝ³) : ℝ :=
  (if round.holds then -1 else 1) *
    ((round.center 0 - x 0) * v 0 + (round.center 1 - x 1) * v 1)

variable {round two : Round} {blocks : Blocks} {x y v : ℝ³}

/-- A place is within the bounds of the side along each axis. -/
private theorem abs_sub_center_le (x : ℝ³) {i : Fin 3} (ne : i ≠ 2) :
    |x i - round.center i| ≤ round.away x := by
  have part (j : Fin 2) := PiLp.norm_apply_le
    (planar (x - WithLp.toLp 2 fun i => (round.center i : ℝ))) j
  fin_cases i
  · simpa [planar, away] using part 0
  · simpa [planar, away] using part 1
  · exact absurd rfl ne

/-- The distance from the axis changes continuously. -/
theorem continuous_away : Continuous round.away :=
  (continuous_planar.comp (continuous_id.sub continuous_const)).norm

/-- The body is closed. -/
theorem isClosed_body : IsClosed round.body := by
  unfold body
  split_ifs
  · exact isClosed_le continuous_const continuous_away
  · exact (isClosed_le continuous_away continuous_const).inter
      (isClosed_le (((PiLp.continuous_apply 2 _ 2).sub continuous_const).abs) continuous_const)

/-- What the square is. -/
theorem away_sq (x : ℝ³) : round.away x ^ 2 = round.square x := by
  rw [away, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [planar, square]

/-- The radius is positive. -/
private theorem radius_pos (round : Round) : (0 : ℝ) < (round.radius : ℚ) :=
  Rat.cast_pos.mpr round.radius.2

/-- The body by the square. -/
theorem mem_body : x ∈ round.body ↔ if round.holds then
    ((round.radius : ℚ) : ℝ) ^ 2 ≤ round.square x
      else round.square x ≤ ((round.radius : ℚ) : ℝ) ^ 2 ∧
        |x 2 - round.center 2| ≤ (round.half : ℚ) := by
  have away_nonneg : 0 ≤ round.away x := norm_nonneg _
  unfold body
  split_ifs <;> simp only [mem_ofPred_eq, ← away_sq]
  · exact (pow_le_pow_iff_left₀ (radius_pos round).le away_nonneg two_ne_zero).symm
  · rw [pow_le_pow_iff_left₀ away_nonneg (radius_pos round).le two_ne_zero]

/-! ### Directions into the bodies -/

/-- **A direction takes a place into the body** of a cylinder: a short step from a place of the
body, in any direction near `v`, ends in the body or outside of `A`. -/
def Takes (round : Round) (A : Set ℝ³) (x v : ℝ³) : Prop :=
  ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, v, 0), 0 < p.2.2 → p.1 ∈ round.body →
    p.1 + p.2.2 • p.2.1 ∈ round.body ∨ p.1 + p.2.2 • p.2.1 ∉ A

/-- **What leads out of a set and into the bodies** leads out of what they leave of it. -/
theorem leadsOut_of_takes {A : Set ℝ³} {rounds : List Round} (out : LeadsOut A x v)
    (takes : ∀ round ∈ rounds, round.Takes A x v) :
    LeadsOut (A \ ⋃ round ∈ rounds, round.body) x v := by
  have all := (List.finite_toSet rounds).eventually_all.mpr takes
  filter_upwards [out, all] with p leads takes t_pos off inside
  by_cases in_A : p.1 ∈ A
  · have : p.1 ∈ ⋃ round ∈ rounds, round.body := by
      by_contra outside
      exact off ⟨in_A, outside⟩
    obtain ⟨round, mem, in_body⟩ := mem_iUnion₂.mp this
    rcases takes round mem t_pos in_body with goes | goes
    · exact inside.2 (mem_biUnion mem goes)
    · exact goes inside.1
  · exact leads t_pos in_A inside.1

/-- Every direction takes a place into a body that it is not in. -/
theorem takes_of_notMem {A : Set ℝ³} (off : x ∉ round.body) : round.Takes A x v := by
  have start : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1) (𝓝 (x, v, 0)) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [start.eventually (isClosed_body.isOpen_compl.mem_nhds off)] with p p_off _ mem
  exact absurd mem p_off

/-- **A direction takes a place into the body** if it leads in through the side, where the place is
on it, and through an end of a pillar, unless `A` has nothing past the end. -/
theorem takes_of_lean {A : Set ℝ³} (inside : x ∈ round.body)
    (side : round.square x = ((round.radius : ℚ) : ℝ) ^ 2 → 0 < round.lean x v)
    (ends : ¬round.holds → ∀ up, x 2 = round.tip up →
      (if up then v 2 < 0 else 0 < v 2) ∨
        ∀ y ∈ A, if up then y 2 < round.tip up else (round.tip up : ℝ) < y 2) :
    round.Takes A x v := by
  have stop : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1 + p.2.2 • p.2.1) (𝓝 (x, v, 0)) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have square_cont : Continuous round.square := by
    unfold square
    fun_prop
  -- how the square changes in a step
  have step (p : ℝ³ × ℝ³ × ℝ) : round.square (p.1 + p.2.2 • p.2.1) = round.square p.1 - p.2.2 *
      (2 * ((round.center 0 - p.1 0) * p.2.1 0 + (round.center 1 - p.1 1) * p.2.1 1) -
        p.2.2 * (p.2.1 0 ^ 2 + p.2.1 1 ^ 2)) := by
    simp only [square, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have gain : Tendsto (fun p : ℝ³ × ℝ³ × ℝ =>
      2 * ((round.center 0 - p.1 0) * p.2.1 0 + (round.center 1 - p.1 1) * p.2.1 1) -
        p.2.2 * (p.2.1 0 ^ 2 + p.2.1 1 ^ 2)) (𝓝 (x, v, 0))
          (𝓝 (2 * ((round.center 0 - x 0) * v 0 + (round.center 1 - x 1) * v 1))) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have bodies := mem_body.mp inside
  by_cases holds : round.holds
  · simp only [holds, ite_true] at bodies
    rcases bodies.eq_or_lt with on | beyond
    · have := side on.symm
      simp only [lean, holds, ite_true] at this
      filter_upwards [gain.eventually (gt_mem_nhds (by linarith :
        2 * ((round.center 0 - x 0) * v 0 + (round.center 1 - x 1) * v 1) < 0))]
          with p falls t_pos p_mem
      left
      rw [mem_body, ite_eq_left holds] at p_mem ⊢
      rw [step]
      nlinarith
    · filter_upwards [stop.eventually (square_cont.continuousAt.eventually
        (lt_mem_nhds beyond))] with p far _ _
      left
      rw [mem_body, ite_eq_left holds]
      exact far.le
  · simp only [holds] at bodies
    have through : ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, v, 0), 0 < p.2.2 → p.1 ∈ round.body →
        round.square (p.1 + p.2.2 • p.2.1) ≤ ((round.radius : ℚ) : ℝ) ^ 2 := by
      rcases bodies.1.eq_or_lt with on | within
      · have := side on
        simp only [lean, holds, Bool.false_eq_true, ite_false, one_mul] at this
        filter_upwards [gain.eventually (lt_mem_nhds (by linarith : 0 <
          2 * ((round.center 0 - x 0) * v 0 + (round.center 1 - x 1) * v 1)))]
            with p rises t_pos p_mem
        rw [mem_body, ite_eq_right holds] at p_mem
        rw [step]
        nlinarith [p_mem.1]
      · filter_upwards [stop.eventually (square_cont.continuousAt.eventually
          (gt_mem_nhds within))] with p near _ _
        exact near.le
    have height : Continuous fun y : ℝ³ => y 2 := PiLp.continuous_apply 2 _ 2
    have ways : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.2.1 2) (𝓝 (x, v, 0)) (𝓝 (v 2)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have moved (p : ℝ³ × ℝ³ × ℝ) : (p.1 + p.2.2 • p.2.1) 2 = p.1 2 + p.2.2 * p.2.1 2 := by simp
    obtain ⟨low, high⟩ := abs_le.mp bodies.2
    have top : ((round.tip true : ℚ) : ℝ) = round.center 2 + (round.half : ℚ) := by simp [tip]
    have bottom : ((round.tip false : ℚ) : ℝ) = round.center 2 - (round.half : ℚ) := by simp [tip]
    have above : ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, v, 0), 0 < p.2.2 → p.1 ∈ round.body →
        (p.1 + p.2.2 • p.2.1) 2 ≤ round.tip true ∨ p.1 + p.2.2 • p.2.1 ∉ A := by
      rcases (show x 2 ≤ round.tip true by linarith).eq_or_lt with on | less
      · rcases ends holds true on with falls | past
        · filter_upwards [ways.eventually (gt_mem_nhds (by simpa using falls))]
            with p falls t_pos mem
          rw [mem_body, ite_eq_right holds] at mem
          left
          rw [moved]
          nlinarith [(abs_le.mp mem.2).2]
        · refine .of_forall fun p _ _ => ?_
          by_cases in_A : p.1 + p.2.2 • p.2.1 ∈ A
          · exact .inl (by simpa using (past _ in_A).le)
          · exact .inr in_A
      · filter_upwards [stop.eventually (height.continuousAt.eventually (gt_mem_nhds less))]
          with p near _ _
        exact .inl near.le
    have below : ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, v, 0), 0 < p.2.2 → p.1 ∈ round.body →
        round.tip false ≤ (p.1 + p.2.2 • p.2.1) 2 ∨ p.1 + p.2.2 • p.2.1 ∉ A := by
      rcases (show round.tip false ≤ x 2 by linarith).eq_or_lt with on | less
      · rcases ends holds false on.symm with rises | past
        · filter_upwards [ways.eventually (lt_mem_nhds (by simpa using rises))]
            with p rises t_pos mem
          rw [mem_body, ite_eq_right holds] at mem
          left
          rw [moved]
          nlinarith [(abs_le.mp mem.2).1]
        · refine .of_forall fun p _ _ => ?_
          by_cases in_A : p.1 + p.2.2 • p.2.1 ∈ A
          · exact .inl (by simpa using (past _ in_A).le)
          · exact .inr in_A
      · filter_upwards [stop.eventually (height.continuousAt.eventually (lt_mem_nhds less))]
          with p near _ _
        exact .inl near.le
    filter_upwards [through, above, below] with p through above below t_pos mem
    rcases above t_pos mem with above | out
    · rcases below t_pos mem with below | out
      · left
        rw [mem_body, ite_eq_right holds]
        exact ⟨through t_pos mem, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact .inr out
    · exact .inr out

/-! ### One cylinder among blocks -/

/-- The middle adds no fluid. -/
theorem region_among : (round.among blocks).region = blocks.region := by
  ext x
  have none : ¬∀ i, (round.center i : ℝ) < x i ∧ x i < round.center i := fun inside =>
    absurd ((inside 0).1.trans (inside 0).2) (lt_irrefl _)
  simp [Blocks.region, among, Block.inside, none]

/-- The middle is among the corners. -/
private theorem center_mem (i : Fin 3) : round.center i ∈ (round.among blocks).cuts i :=
  Blocks.mem_cuts (.inl List.mem_cons_self) (.inl rfl)

/-- **What is checked at a corner holds at a place** with the coordinates of the corner along two of
the axes, or all. -/
private theorem exists_corner_at (blocks : Blocks) (x : ℝ³) : ∃ q : Fin 3 → ℚ,
    (∀ i, q i ∈ (round.among blocks).cuts i) ∧
      (∀ i, ∀ c ∈ (round.among blocks).cuts i, x i = c → q i = c) ∧
        ∀ i up, (round.among blocks).KeepsAt ![q 0, q 1, q 2] i up →
          Keeps blocks.region i up x := by
  obtain ⟨q, q_mem, order, keeps⟩ := Blocks.exists_corner (blocks := round.among blocks)
    (fun i => List.ne_nil_of_mem (round.center_mem i)) x
  have q_eq : ![q 0, q 1, q 2] = q := by
    funext i
    fin_cases i <;> rfl
  refine ⟨q, q_mem, fun i c c_mem eq => le_antisymm ((order i c c_mem).2 eq.le)
    ((order i c c_mem).1 eq.ge), fun i up at_q => ?_⟩
  rw [q_eq] at at_q
  exact region_among (round := round) (blocks := blocks) ▸ keeps i up at_q

/-- **At a place of the side some axis across the cylinder leads into the body** and into no
fluid. -/
theorem Grips.exists_axis (grips : round.Grips blocks)
    (on : round.square x = ((round.radius : ℚ) : ℝ) ^ 2) :
    ∃ i ≠ 2, ∃ up : Bool, Keeps blocks.region i up x ∧
      0 < (if round.holds then -1 else 1) * (round.center i - x i) * (if up then 1 else -1) := by
  have sign (i : Fin 3) (ne : x i ≠ round.center i) : ∃ up : Bool,
      0 < (if round.holds then (-1 : ℝ) else 1) * (round.center i - x i) *
        (if up then 1 else -1) := by
    rcases ne.lt_or_gt with lt | gt <;> cases round.holds
    exacts [⟨true, by simpa using lt⟩, ⟨false, by simpa using lt⟩, ⟨false, by simpa using gt⟩,
      ⟨true, by simpa using gt⟩]
  -- an axis along which no block ends serves, unless the place is level with the middle
  have free (i : Fin 3) (i_ne : i ≠ 2) (off : ∀ c ∈ (round.among blocks).cuts i, (c : ℝ) ≠ x i) :
      ∃ i ≠ 2, ∃ up : Bool, Keeps blocks.region i up x ∧
        0 < (if round.holds then -1 else 1) * (round.center i - x i) * (if up then 1 else -1) := by
    obtain ⟨up, sign⟩ := sign i (off _ (round.center_mem i)).symm
    exact ⟨i, i_ne, up, region_among (round := round) (blocks := blocks) ▸
      Blocks.keeps_of_notMem_cuts off up, sign⟩
  by_cases off : ∀ c ∈ (round.among blocks).cuts 0, (c : ℝ) ≠ x 0
  · exact free 0 (by decide) off
  by_cases off' : ∀ c ∈ (round.among blocks).cuts 1, (c : ℝ) ≠ x 1
  · exact free 1 (by decide) off'
  push Not at off off'
  obtain ⟨a, a_mem, a_eq⟩ := off
  obtain ⟨b, b_mem, b_eq⟩ := off'
  obtain ⟨q, q_mem, at_q, keeps⟩ := round.exists_corner_at blocks x
  have q_0 := at_q 0 a a_mem a_eq.symm
  have q_1 := at_q 1 b b_mem b_eq.symm
  obtain ⟨i, i_ne, ne, keep⟩ := grips a a_mem b b_mem (by
    rw [square, ← a_eq, ← b_eq] at on
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact on)) (q 2) (q_mem 2)
  have value : ((![a, b, q 2] i : ℚ) : ℝ) = x i := by
    fin_cases i
    exacts [a_eq, b_eq, absurd rfl i_ne]
  refine ⟨i, i_ne, _, keeps i _ (by rwa [q_0, q_1]), ?_⟩
  have ne : x i ≠ round.center i := by
    rw [← value]
    exact fun eq => ne (Rat.cast_injective eq)
  have less : ![a, b, q 2] i < round.center i ↔ x i < round.center i := by
    rw [← value]
    exact Rat.cast_lt.symm
  unfold inward
  rcases ne.lt_or_gt with lt | gt
  · have := less.mpr lt
    cases round.holds <;> simp [this, lt]
  · have := mt less.mp gt.not_gt
    cases round.holds <;> simp [this, gt]

/-- **At an end of a pillar the way into it leads into no fluid**, or there is none past the end. -/
theorem Ends.keeps {up : Bool} (ends : round.Ends blocks up) (on : x 2 = round.tip up) :
    Keeps blocks.region 2 (!up) x ∨
      ∀ y ∈ blocks.region, if up then y 2 < round.tip up else (round.tip up : ℝ) < y 2 := by
  rcases ends with past | keeps
  · right
    rintro y ⟨⟨room, mem, inside⟩, -⟩
    have := past room mem
    cases up
    · obtain ⟨c, c_mem, le⟩ := this
      exact (Rat.cast_le.mpr le).trans_lt ((inside 2).1 c c_mem)
    · obtain ⟨c, c_mem, le⟩ := this
      exact ((inside 2).2 c c_mem).trans_le (Rat.cast_le.mpr le)
  · left
    by_cases cut : round.tip up ∈ (round.among blocks).cuts 2
    · obtain ⟨q, q_mem, at_q, found⟩ := round.exists_corner_at blocks x
      refine found 2 _ ?_
      rw [at_q 2 _ cut on]
      exact keeps _ (q_mem 0) _ (q_mem 1)
    · refine region_among (round := round) (blocks := blocks) ▸
        Blocks.keeps_of_notMem_cuts (fun c c_mem eq => cut ?_) _
      rw [on, Rat.cast_inj] at eq
      exact eq ▸ c_mem

/-! ### Two cylinders -/

/-- How far a place is from one axis and from another. -/
private theorem abs_away_sub_le (one two : Round) (x : ℝ³) :
    ∃ d : ℝ, 0 ≤ d ∧ d ^ 2 = ((one.center 0 - two.center 0) ^ 2 +
      (one.center 1 - two.center 1) ^ 2 : ℚ) ∧ |one.away x - two.away x| ≤ d ∧
        d ≤ one.away x + two.away x := by
  let o (round : Round) : ℝ³ := WithLp.toLp 2 fun i => (round.center i : ℝ)
  refine ⟨‖planar (o one - o two)‖, norm_nonneg _, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq]
    simp [planar, o, Fin.sum_univ_two]
  · refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [← planar_sub, sub_sub_sub_cancel_left, ← norm_neg, planar_sub, planar_sub, neg_sub]
  · have : planar (o one - o two) = planar (x - o two) - planar (x - o one) := by
      rw [← planar_sub, sub_sub_sub_cancel_left]
    rw [this]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)

/-- Their bodies do not meet. -/
theorem Apart.disjoint {one two : Round} (apart : one.Apart two) :
    Disjoint one.body two.body := by
  refine disjoint_left.mpr fun x x_mem x_mem' => ?_
  obtain ⟨d, d_nonneg, d_eq, sub_le, le_add⟩ := abs_away_sub_le one two x
  have positive (round : Round) : (0 : ℝ) < (round.radius : ℚ) := Rat.cast_pos.mpr round.radius.2
  have r₁ := positive one
  have r₂ := positive two
  obtain ⟨below, above⟩ := abs_le.mp sub_le
  unfold Apart at apart
  unfold body at x_mem x_mem'
  dsimp only at apart
  cases h₁ : one.holds <;> cases h₂ : two.holds <;>
    simp only [h₁, h₂, ite_true, ite_false, Bool.false_eq_true, mem_ofPred_eq] at apart x_mem x_mem'
  · rcases apart with far | far
    · have far : ((one.radius : ℚ) + (two.radius : ℚ) : ℝ) ^ 2 < d ^ 2 := by
        rw [d_eq]
        exact_mod_cast far
      have := lt_of_pow_lt_pow_left₀ 2 d_nonneg far
      linarith [x_mem.1, x_mem'.1]
    · have far : ((one.half : ℚ) + (two.half : ℚ) : ℝ) < |(one.center 2 : ℝ) - two.center 2| := by
        exact_mod_cast far
      have := abs_sub_le (one.center 2 : ℝ) (x 2) (two.center 2)
      rw [abs_sub_comm (one.center 2 : ℝ) (x 2)] at this
      linarith [x_mem.2, x_mem'.2]
  · obtain ⟨less, near⟩ := apart
    have less : ((one.radius : ℚ) : ℝ) < (two.radius : ℚ) := by exact_mod_cast less
    have near : d ^ 2 < ((two.radius : ℚ) - (one.radius : ℚ) : ℝ) ^ 2 := by
      rw [d_eq]
      exact_mod_cast near
    have := lt_of_pow_lt_pow_left₀ 2 (by linarith) near
    linarith [x_mem.1]
  · obtain ⟨less, near⟩ := apart
    have less : ((two.radius : ℚ) : ℝ) < (one.radius : ℚ) := by exact_mod_cast less
    have near : d ^ 2 < ((one.radius : ℚ) - (two.radius : ℚ) : ℝ) ^ 2 := by
      rw [d_eq]
      exact_mod_cast near
    have := lt_of_pow_lt_pow_left₀ 2 (by linarith) near
    linarith [x_mem'.1]

/-- No place on the sides of both has such a coordinate. -/
private theorem Skips.elim {i : Fin 3} (i_ne : i ≠ 2) {c : ℚ} (skips : round.Skips two i c)
    (on : round.square x = ((round.radius : ℚ) : ℝ) ^ 2)
    (on' : two.square x = ((two.radius : ℚ) : ℝ) ^ 2) (eq : (c : ℝ) = x i) : False := by
  have both (j : Fin 3) (one : (x j - round.center j) ^ 2 =
        ((round.radius.1 ^ 2 - (c - round.center i) ^ 2 : ℚ) : ℝ))
      (other : (x j - two.center j) ^ 2 =
        ((two.radius.1 ^ 2 - (c - two.center i) ^ 2 : ℚ) : ℝ))
      (skips : round.radius.1 ^ 2 - (c - round.center i) ^ 2 < 0 ∨
        if round.center j = two.center j then
          round.radius.1 ^ 2 - (c - round.center i) ^ 2 ≠ two.radius.1 ^ 2 - (c - two.center i) ^ 2
        else ((round.radius.1 ^ 2 - (c - round.center i) ^ 2 -
          (two.radius.1 ^ 2 - (c - two.center i) ^ 2) - round.center j ^ 2 + two.center j ^ 2) /
            (2 * (two.center j - round.center j)) - round.center j) ^ 2 ≠
              round.radius.1 ^ 2 - (c - round.center i) ^ 2) : False := by
    replace skips := skips.resolve_left fun less => by
      have : ((round.radius.1 ^ 2 - (c - round.center i) ^ 2 : ℚ) : ℝ) < 0 :=
        Rat.cast_lt_zero.mpr less
      linarith [sq_nonneg (x j - round.center j)]
    split_ifs at skips with same
    · rw [same, other] at one
      exact skips (Rat.cast_injective one).symm
    · refine skips (Rat.cast_injective (α := ℝ) ?_)
      rw [← one]
      have ne : (two.center j : ℝ) - round.center j ≠ 0 :=
        sub_ne_zero.mpr fun eq => same (Rat.cast_injective eq).symm
      have : (x j : ℝ) = ((round.radius.1 ^ 2 - (c - round.center i) ^ 2 -
          (two.radius.1 ^ 2 - (c - two.center i) ^ 2) - round.center j ^ 2 + two.center j ^ 2) /
            (2 * (two.center j - round.center j)) : ℚ) := by
        rw [Rat.cast_div, eq_div_iff (by push_cast; exact mul_ne_zero two_ne_zero ne)]
        push_cast at one other ⊢
        linarith
      rw [this]
      push_cast
      ring
  unfold square at on on'
  fin_cases i
  · refine both 1 ?_ ?_ (by simpa [Skips] using skips)
    · push_cast
      simp only [Fin.zero_eta] at eq ⊢
      rw [eq]
      linarith
    · push_cast
      simp only [Fin.zero_eta] at eq ⊢
      rw [eq]
      linarith
  · refine both 0 ?_ ?_ (by simpa [Skips] using skips)
    · push_cast
      simp only [Fin.mk_one] at eq ⊢
      rw [eq]
      linarith
    · push_cast
      simp only [Fin.mk_one] at eq ⊢
      rw [eq]
      linarith
  · exact absurd rfl i_ne

/-- **Where two sides cross, one direction leads into both bodies.** -/
private theorem Crosses.exists_lean (crosses : round.Crosses two blocks)
    (on : round.square x = ((round.radius : ℚ) : ℝ) ^ 2)
    (on' : two.square x = ((two.radius : ℚ) : ℝ) ^ 2) :
    ∃ v : ℝ³, 0 < round.lean x v ∧ 0 < two.lean x v := by
  obtain ⟨-, apart, -⟩ := crosses
  have r := radius_pos round
  have r' := radius_pos two
  have apart : ((round.center 0 : ℝ) - two.center 0) ^ 2 + (round.center 1 - two.center 1) ^ 2 ≠
      (if round.holds = two.holds then ((round.radius : ℚ) : ℝ) + (two.radius : ℚ)
        else ((round.radius : ℚ) : ℝ) - (two.radius : ℚ)) ^ 2 := by
    split_ifs at apart ⊢ <;> exact_mod_cast apart
  set R : ℝ := ((round.radius : ℚ) : ℝ)
  set R' : ℝ := ((two.radius : ℚ) : ℝ)
  set s : ℝ := if round.holds then -1 else 1 with s_eq
  set s' : ℝ := if two.holds then -1 else 1 with s'_eq
  have s_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have s'_sq : s' ^ 2 = 1 := by simp only [s']; split_ifs <;> norm_num
  let a : ℝ := round.center 0 - x 0
  let b : ℝ := round.center 1 - x 1
  let a' : ℝ := two.center 0 - x 0
  let b' : ℝ := two.center 1 - x 1
  have size : a ^ 2 + b ^ 2 = R ^ 2 := by rw [← on, square]; ring
  have size' : a' ^ 2 + b' ^ 2 = R' ^ 2 := by rw [← on', square]; ring
  -- the two directions are not opposite
  have dot : 0 < R * R' + s * s' * (a * a' + b * b') := by
    have schwarz : (a * a' + b * b') ^ 2 ≤ (R * R') ^ 2 := by
      nlinarith [sq_nonneg (a * b' - b * a')]
    have bound := abs_le_of_sq_le_sq' schwarz (by positivity)
    have ne : R * R' + s * s' * (a * a' + b * b') ≠ 0 := fun zero => apart (by
      have gap : ((round.center 0 : ℝ) - two.center 0) ^ 2 +
          (round.center 1 - two.center 1) ^ 2 = R ^ 2 + R' ^ 2 - 2 * (a * a' + b * b') := by
        rw [← size, ← size']
        simp only [a, b, a', b']
        ring
      rw [gap]
      simp only [s, s'] at zero
      cases h : round.holds <;> cases h' : two.holds <;> simp [h, h'] at zero ⊢ <;> linarith)
    refine lt_of_le_of_ne ?_ ne.symm
    have : s * s' = 1 ∨ s * s' = -1 := by
      simp only [s, s']
      split_ifs <;> norm_num
    rcases this with one | one <;> rw [one] <;> linarith [bound.1, bound.2]
  refine ⟨WithLp.toLp 2 ![R' * s * a + R * s' * a', R' * s * b + R * s' * b', 0], ?_, ?_⟩
  · have : round.lean x (WithLp.toLp 2 ![R' * s * a + R * s' * a', R' * s * b + R * s' * b', 0]) =
        R * (R * R' + s * s' * (a * a' + b * b')) := by
      change s * (a * (R' * s * a + R * s' * a') + b * (R' * s * b + R * s' * b')) = _
      linear_combination R' * s ^ 2 * size + R' * R ^ 2 * s_sq
    rw [this]
    positivity
  · have : two.lean x (WithLp.toLp 2 ![R' * s * a + R * s' * a', R' * s * b + R * s' * b', 0]) =
        R' * (R * R' + s * s' * (a * a' + b * b')) := by
      change s' * (a' * (R' * s * a + R * s' * a') + b' * (R' * s * b + R * s' * b')) = _
      linear_combination R * s' ^ 2 * size' + R * R' ^ 2 * s'_sq
    rw [this]
    positivity

/-! ### All cylinders -/

/-- A step along one axis adds its part. -/
private theorem lean_shift (x v : ℝ³) {i : Fin 3} (i_ne : i ≠ 2) (a : ℝ) :
    round.lean x (shift i a v) = round.lean x v +
      (if round.holds then -1 else 1) * (round.center i - x i) * a := by
  unfold lean
  generalize (if round.holds then (-1 : ℝ) else 1) = s
  fin_cases i
  · simp only [shift_apply]
    simp
    ring
  · simp only [shift_apply]
    simp
    ring
  · exact absurd rfl i_ne

/-- One along the axis of the cylinder adds nothing. -/
private theorem lean_shift_two (x v : ℝ³) (a : ℝ) :
    round.lean x (shift 2 a v) = round.lean x v := by
  simp [lean, shift_apply]

/-- **At a place of a cylinder some direction leads out of the fluid**, where the walls among the
blocks face one way and the cylinders stand well. -/
theorem exists_leadsOut {rounds : List Round}
    (one_way : ∀ i, Keeps blocks.region i true x ∨ Keeps blocks.region i false x)
    (well : ∀ one ∈ rounds, one.Stands blocks ∧ ∀ two ∈ rounds, one ≠ two →
      one.Apart two ∨ one.Crosses two blocks ∧
        ∀ three ∈ rounds, three ≠ one → three ≠ two → one.Apart three ∨ two.Apart three) :
    ∃ v, LeadsOut (blocks.region \ ⋃ round ∈ rounds, round.body) x v := by
  let On (round : Round) : Prop := round ∈ rounds ∧ x ∈ round.body ∧
    round.square x = ((round.radius : ℚ) : ℝ) ^ 2
  have meet {one two : Round} (mem : x ∈ one.body) (mem' : x ∈ two.body) : ¬one.Apart two :=
    fun apart => disjoint_left.mp apart.disjoint mem mem'
  have crossing {one two : Round} (mem : one ∈ rounds) (mem' : two ∈ rounds) (ne : one ≠ two)
      (inside : x ∈ one.body) (inside' : x ∈ two.body) : one.Crosses two blocks ∧
        ∀ three ∈ rounds, three ≠ one → three ≠ two → one.Apart three ∨ two.Apart three :=
    ((well one mem).2 two mem' ne).resolve_left (meet inside inside')
  -- first through the sides
  obtain ⟨v, out, leans⟩ : ∃ v, LeadsOut blocks.region x v ∧ ∀ round, On round →
      0 < round.lean x v := by
    obtain ⟨v, out, -⟩ := exists_leadsOut_of_keeps one_way
    by_cases some : ∃ one, On one
    swap
    · exact ⟨v, out, fun round on => absurd ⟨round, on⟩ some⟩
    obtain ⟨one, one_mem, one_in, one_on⟩ := some
    by_cases other : ∃ two, On two ∧ one ≠ two
    · obtain ⟨two, ⟨two_mem, two_in, two_on⟩, ne⟩ := other
      obtain ⟨crosses, alone⟩ := crossing one_mem two_mem ne one_in two_in
      obtain ⟨w, lean_one, lean_two⟩ := crosses.exists_lean one_on two_on
      have free (i : Fin 3) (i_ne : i ≠ 2) (up : Bool) : Keeps blocks.region i up x :=
        Blocks.keeps_of_notMem_cuts (fun c c_mem eq =>
          (crosses.1 i i_ne c c_mem).elim i_ne one_on two_on eq) up
      have along (i : Fin 3) (i_ne : i ≠ 2) (a : ℝ) : Keeps blocks.region i true x ∧ 0 ≤ a ∨
          Keeps blocks.region i false x ∧ a ≤ 0 := by
        rcases le_total 0 a with le | le
        exacts [.inl ⟨free i i_ne true, le⟩, .inr ⟨free i i_ne false, le⟩]
      let u := shift 1 (w 1 - v 1) (shift 0 (w 0 - v 0) v)
      have same (round : Round) : round.lean x u = round.lean x w := by
        simp [lean, u, shift_apply]
      refine ⟨u, (out.add_keeps (along 0 (by decide) _)).add_keeps (along 1 (by decide) _),
        fun round ⟨mem, inside, on⟩ => ?_⟩
      rw [same]
      by_cases is_one : round = one
      · exact is_one ▸ lean_one
      by_cases is_two : round = two
      · exact is_two ▸ lean_two
      rcases alone round mem is_one is_two with apart | apart
      exacts [absurd apart (meet one_in inside), absurd apart (meet two_in inside)]
    · push Not at other
      obtain ⟨i, i_ne, up, keeps, sign⟩ := (well one one_mem).1.1.exists_axis one_on
      set k : ℝ := (if one.holds then -1 else 1) * (one.center i - x i) *
        (if up then 1 else -1)
      let a : ℝ := (|one.lean x v| + 1) / k
      have a_pos : 0 < a := by positivity
      refine ⟨shift i (a * if up then 1 else -1) v, out.add_keeps ?_, fun round on => ?_⟩
      · cases up
        · exact .inr ⟨keeps, by simpa using a_pos.le⟩
        · exact .inl ⟨keeps, by simpa using a_pos.le⟩
      · rw [← other round on, lean_shift x v i_ne]
        have : (if one.holds then (-1 : ℝ) else 1) * (one.center i - x i) *
            (a * if up then 1 else -1) = |one.lean x v| + 1 := by
          rw [show (if one.holds then (-1 : ℝ) else 1) * (one.center i - x i) *
            (a * if up then 1 else -1) = a * k by simp only [k]; ring]
          exact div_mul_cancel₀ _ sign.ne'
        rw [this]
        linarith [neg_abs_le (one.lean x v)]
  -- then through the ends
  let Ending (up : Bool) : Prop := ∃ round ∈ rounds, x ∈ round.body ∧ ¬round.holds ∧
    x 2 = round.tip up ∧ Keeps blocks.region 2 (!up) x
  have one_end : ¬(Ending true ∧ Ending false) := by
    rintro ⟨⟨one, mem, inside, -, eq, -⟩, two, mem', inside', -, eq', -⟩
    have tips : one.tip true = two.tip false := Rat.cast_injective (α := ℝ) (eq.symm.trans eq')
    by_cases same : one = two
    · subst same
      have : (0 : ℚ) < one.half := one.half.2
      simp only [tip, ite_true, Bool.false_eq_true, ite_false] at tips
      linarith
    · exact (crossing mem mem' same inside inside').1.2.2 true tips
  obtain ⟨w, out, leans, rises⟩ : ∃ w, LeadsOut blocks.region x w ∧
      (∀ round, On round → 0 < round.lean x w) ∧
        ∀ up, Ending up → if up then w 2 < 0 else 0 < w 2 := by
    by_cases top : Ending true
    · obtain ⟨-, -, -, -, -, keeps⟩ := id top
      refine ⟨shift 2 (-(|v 2| + 1)) v, out.add_keeps (.inr ⟨keeps, by
        linarith [abs_nonneg (v 2)]⟩), fun round on => (lean_shift_two x v _).symm ▸ leans round on,
          fun up ending => ?_⟩
      cases up
      · exact absurd ⟨top, ending⟩ one_end
      · simp only [shift_apply, ite_true]
        linarith [le_abs_self (v 2)]
    · by_cases bottom : Ending false
      · obtain ⟨-, -, -, -, -, keeps⟩ := id bottom
        refine ⟨shift 2 (|v 2| + 1) v, out.add_keeps (.inl ⟨keeps, by positivity⟩),
          fun round on => (lean_shift_two x v _).symm ▸ leans round on, fun up ending => ?_⟩
        cases up
        · simp only [shift_apply, Bool.false_eq_true, ite_false, ite_true]
          linarith [neg_abs_le (v 2)]
        · exact absurd ending top
      · refine ⟨v, out, leans, fun up ending => ?_⟩
        cases up
        exacts [absurd ending bottom, absurd ending top]
  refine ⟨w, leadsOut_of_takes out fun round mem => ?_⟩
  by_cases inside : x ∈ round.body
  · refine takes_of_lean inside (fun on => leans round ⟨mem, inside, on⟩) fun pillar up on => ?_
    have ends := ((well round mem).1.2.resolve_left pillar) up
    exact (ends.keeps on).imp_left fun keeps =>
      rises up ⟨round, mem, inside, pillar, on, keeps⟩
  · exact takes_of_notMem inside

/-! ### A cylinder and a port -/

/-- No place of the box is in the body. -/
theorem Misses.elim {low high : Fin 3 → ℚ} (misses : round.Misses low high)
    (within : ∀ i, (low i : ℝ) ≤ x i ∧ x i ≤ high i) (x_mem : x ∈ round.body) : False := by
  unfold Misses at misses
  split_ifs at misses with holds
  · -- along each axis an end of the box is as far from the middle
    have far (i : Fin 3) : ∃ a ∈ [low i, high i],
        (x i - round.center i) ^ 2 ≤ ((a : ℝ) - round.center i) ^ 2 := by
      rcases le_total (x i) (round.center i) with le | le
      · exact ⟨_, List.mem_cons_self, by nlinarith [(within i).1]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by nlinarith [(within i).2]⟩
    obtain ⟨a, a_mem, a_le⟩ := far 0
    obtain ⟨b, b_mem, b_le⟩ := far 1
    have less : ((a : ℝ) - round.center 0) ^ 2 + ((b : ℝ) - round.center 1) ^ 2 <
        ((round.radius : ℚ) : ℝ) ^ 2 := by exact_mod_cast misses a a_mem b b_mem
    rw [mem_body, ite_eq_left holds, square] at x_mem
    linarith
  · obtain ⟨i, apart⟩ := misses
    have in_box := within i
    rw [body, ite_eq_right holds] at x_mem
    by_cases at_height : i = 2
    · subst at_height
      simp only [ite_true] at apart
      have near := abs_le.mp x_mem.2
      rcases apart with lt | lt
      · have lt : (high 2 : ℝ) < round.center 2 - (round.half : ℚ) := by exact_mod_cast lt
        linarith
      · have lt : (round.center 2 : ℝ) + (round.half : ℚ) < low 2 := by exact_mod_cast lt
        linarith
    · simp only [at_height, ite_false] at apart
      have near := abs_le.mp (round.abs_sub_center_le x at_height)
      have side := x_mem.1
      rcases apart with lt | lt
      · have lt : (high i : ℝ) < round.center i - (round.radius : ℚ) := by exact_mod_cast lt
        linarith
      · have lt : (round.center i : ℝ) + (round.radius : ℚ) < low i := by exact_mod_cast lt
        linarith

end Round

end MicroSimulator
