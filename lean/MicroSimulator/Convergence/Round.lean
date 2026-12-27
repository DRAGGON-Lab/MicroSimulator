module

public import MicroSimulator.Document.Meaning.Region /- dishRegion, closure_dishRegion -/
public import MicroSimulator.Flow.Stokes.Blocks /- Blocks, exists_corner -/

/-!
# Round walls among blocks

A cylinder that blocks signals takes a round body from the fluid of a chamber, `Round.body`: a
pillar takes what is within its side and its ends, and a cylinder that holds the fluid takes all
that is beyond its side. This module finds the directions that lead out of the fluid at such a body
by comparing rational numbers, `Round.exists_leadsOut`.

The other walls may be blocks. Each has to look the same across the whole width of the cylinder, as
a floor and a ceiling do, or be apart from it, `Round.Clears`. Then near the cylinder a place
matters by two numbers only, its distance from the axis and its height. The map `Round.unroll` puts
the place at that distance along the first axis. There the cylinder is a block, `Round.flat`, and a
direction that leads out is found at the corners, as for blocks. Within the side, at an end of a
pillar, the height alone matters, `Round.core`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace MicroSimulator

open Document

/-- **A cylinder** about the third axis. -/
structure Round where
  /-- its middle -/
  center : Fin 3 → ℚ
  /-- how far its side is from the axis -/
  radius : Positive
  /-- how far its ends are from the middle -/
  half : Positive
  /-- whether the fluid is within its side, or around it -/
  holds : Bool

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

/-- The body as a block, where the first coordinate is the distance from the axis. -/
def flat : Block :=
  if round.holds then ⟨![some (round.center 0 + round.radius), none, none], fun _ => none⟩
  else ⟨![none, none, some (round.center 2 - round.half)],
    ![some (round.center 0 + round.radius), none, some (round.center 2 + round.half)]⟩

/-- An empty block with the middle as a corner. -/
def pin : Block := ⟨fun i => some (round.center i), fun i => some (round.center i)⟩

/-- **A block that looks the same across the cylinder**, or is apart from it. -/
def Clears (block : Block) : Prop :=
  if round.holds then
    (∃ i ≠ 2, (∃ c ∈ block.high i, c ≤ round.center i - round.radius) ∨
      ∃ c ∈ block.low i, round.center i + round.radius ≤ c) ∨
    ∀ i ≠ 2, (∀ c ∈ block.low i, c ≤ round.center i - round.radius) ∧
      ∀ c ∈ block.high i, round.center i + round.radius ≤ c
  else
    (∃ i, (∃ c ∈ block.high i, c < round.center i - if i = 2 then round.half else round.radius) ∨
      ∃ c ∈ block.low i, (round.center i + if i = 2 then round.half else round.radius) < c) ∨
    ∀ i ≠ 2, (∀ c ∈ block.low i, c < round.center i - round.radius) ∧
      ∀ c ∈ block.high i, round.center i + round.radius < c

instance (block : Block) : Decidable (round.Clears block) := by
  unfold Clears
  infer_instance

/-- **The blocks as the cylinder sees them**, with itself. -/
def seen (blocks : Blocks) : Blocks := ⟨round.pin :: blocks.rooms, round.flat :: blocks.solids⟩

/-- **The cylinder stands among blocks** such that some direction leads out of the fluid at each of
its places: at a corner between it and an end, moving along no axis may lead in both ways. -/
def Stands (blocks : Blocks) : Prop :=
  (∀ block ∈ blocks.rooms ++ blocks.solids, round.Clears block) ∧
    ∀ z ∈ (round.seen blocks).cuts 2,
      (∀ up, (round.seen blocks).KeepsAt ![round.center 0, round.center 1, z] 0 up) ∧
      ∀ first ∈ [round.center 0, round.center 0 + round.radius],
        (∀ up, (round.seen blocks).KeepsAt ![first, round.center 1, z] 1 up) ∧
        ∀ i, (round.seen blocks).KeepsAt ![first, round.center 1, z] i true ∨
          (round.seen blocks).KeepsAt ![first, round.center 1, z] i false

instance (blocks : Blocks) : Decidable (round.Stands blocks) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Moving across an end leads into the fluid neither way** at a height `z`, as at a port. -/
def Passes (blocks : Blocks) (z : ℚ) : Prop :=
  z ∈ (round.seen blocks).cuts 2 ∧ ∀ first ∈ [round.center 0, round.center 0 + round.radius],
    ∀ up, (round.seen blocks).KeepsAt ![first, round.center 1, z] 2 up

instance (blocks : Blocks) (z : ℚ) : Decidable (round.Passes blocks z) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {round} {blocks : Blocks} {x y : ℝ³}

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

/-- **A place by its distance from the axis and its height.** -/
noncomputable def unroll (round : Round) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![round.center 0 + round.away x, round.center 1, x 2]

/-- **A place by its height alone**, on the axis. -/
noncomputable def core (round : Round) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![(round.center 0 : ℝ), round.center 1, x 2]

/-- On the first axis the body is a block. -/
private theorem mem_flat_iff {r z : ℝ} :
    (WithLp.toLp 2 ![round.center 0 + r, (round.center 1 : ℝ), z] : ℝ³) ∈ round.flat.full ↔
      if round.holds then ((round.radius : ℚ) : ℝ) ≤ r
      else r ≤ (round.radius : ℚ) ∧ |z - round.center 2| ≤ (round.half : ℚ) := by
  unfold flat
  split_ifs
  · simp [Block.full, Fin.forall_fin_succ]
  · simp only [Block.full, mem_ofPred_eq, Fin.forall_fin_succ]
    simp only [Fin.isValue, abs_le]
    constructor
    · intro inside
      have side := (inside.1).2 _ rfl
      have height := inside.2.2.1
      have low := height.1 _ rfl
      have high := height.2 _ rfl
      push_cast at side low high
      simp at side low high
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨side, low, high⟩
      simp only [Fin.isValue, Matrix.cons_val_zero, Option.mem_def, reduceCtorEq,
        IsEmpty.forall_iff, implies_true, Option.some.injEq, forall_eq', Rat.cast_add,
        add_le_add_iff_left, true_and, Fin.succ_zero_eq_one, Matrix.cons_val_one, and_self,
        Fin.succ_one_eq_two, Matrix.cons_val, Rat.cast_sub, tsub_le_iff_right]
      exact ⟨by linarith, ⟨by linarith, by linarith⟩, trivial⟩

/-- What holds near a place for each bound that a block has holds for all. -/
private theorem eventually_option {o : Option ℚ} {l : Filter ℝ³} {P : ℚ → ℝ³ → Prop}
    (each : ∀ c ∈ o, ∀ᶠ y in l, P c y) : ∀ᶠ y in l, ∀ c ∈ o, P c y := by
  cases o with
  | none => simp
  | some c => simpa using each c rfl

/-- **At one height a block is the same** at all places that are no farther from the axis than `y`.
It is so near a place `x` of the body that is not within it. -/
private theorem alike {block : Block} (clears : round.Clears block) (side : round.away x ≤
    (round.radius : ℚ)) (height : round.holds ∨ |x 2 - round.center 2| ≤ (round.half : ℚ)) :
    ∀ᶠ y in 𝓝 x, y ∉ round.body → ∀ u : ℝ³, u 2 = y 2 →
      (∀ i ≠ 2, |u i - round.center i| ≤ round.away y) →
        (u ∈ block.full ↔ y ∈ block.full) ∧ (u ∈ block.inside ↔ y ∈ block.inside) := by
  suffices ∀ᶠ y in 𝓝 x, y ∉ round.body →
      (∃ i ≠ 2, (∃ c ∈ block.high i, (c : ℝ) < round.center i - round.away y) ∨
        ∃ c ∈ block.low i, round.center i + round.away y < c) ∨
      ((∃ c ∈ block.high 2, (c : ℝ) < y 2) ∨ ∃ c ∈ block.low 2, y 2 < c) ∨
      ∀ i ≠ 2, (∀ c ∈ block.low i, (c : ℝ) < round.center i - round.away y) ∧
        ∀ c ∈ block.high i, round.center i + round.away y < c by
    filter_upwards [this] with y cases y_off u u_height u_near
    have own (i : Fin 3) (ne : i ≠ 2) := abs_le.mp (round.abs_sub_center_le y ne)
    rcases cases y_off with ⟨i, ne, ⟨c, c_mem, lt⟩ | ⟨c, c_mem, lt⟩⟩ |
      (⟨c, c_mem, lt⟩ | ⟨c, c_mem, lt⟩) | spans
    · have out (v : ℝ³) (near : |v i - round.center i| ≤ round.away y) :
          v ∉ block.full ∧ v ∉ block.inside := by
        have := (abs_le.mp near).1
        exact ⟨fun h => by linarith [(h i).2 c c_mem], fun h => by linarith [(h i).2 c c_mem]⟩
      have one := out u (u_near i ne)
      have two := out y (round.abs_sub_center_le y ne)
      simp [one, two]
    · have out (v : ℝ³) (near : |v i - round.center i| ≤ round.away y) :
          v ∉ block.full ∧ v ∉ block.inside := by
        have := (abs_le.mp near).2
        exact ⟨fun h => by linarith [(h i).1 c c_mem], fun h => by linarith [(h i).1 c c_mem]⟩
      have one := out u (u_near i ne)
      have two := out y (round.abs_sub_center_le y ne)
      simp [one, two]
    · have out (v : ℝ³) (same : v 2 = y 2) : v ∉ block.full ∧ v ∉ block.inside :=
        ⟨fun h => by linarith [(h 2).2 c c_mem], fun h => by linarith [(h 2).2 c c_mem]⟩
      have one := out u u_height
      have two := out y rfl
      simp [one, two]
    · have out (v : ℝ³) (same : v 2 = y 2) : v ∉ block.full ∧ v ∉ block.inside :=
        ⟨fun h => by linarith [(h 2).1 c c_mem], fun h => by linarith [(h 2).1 c c_mem]⟩
      have one := out u u_height
      have two := out y rfl
      simp [one, two]
    · have within (v : ℝ³) (near : ∀ i ≠ 2, |v i - round.center i| ≤ round.away y) (i : Fin 3)
          (ne : i ≠ 2) : (∀ c ∈ block.low i, (c : ℝ) < v i) ∧ ∀ c ∈ block.high i, v i < c := by
        have := abs_le.mp (near i ne)
        exact ⟨fun c c_mem => by linarith [(spans i ne).1 c c_mem],
          fun c c_mem => by linarith [(spans i ne).2 c c_mem]⟩
      have one := within u u_near
      have two := within y fun i ne => round.abs_sub_center_le y ne
      constructor
      all_goals
        refine forall_congr' fun i => ?_
        by_cases at_height : i = 2
        · subst at_height
          rw [u_height]
        · refine iff_of_true ?_ ?_
          · exact ⟨fun c c_mem => by linarith [(one i at_height).1 c c_mem],
              fun c c_mem => by linarith [(one i at_height).2 c c_mem]⟩
          · exact ⟨fun c c_mem => by linarith [(two i at_height).1 c c_mem],
              fun c c_mem => by linarith [(two i at_height).2 c c_mem]⟩
  unfold Clears at clears
  by_cases holds : round.holds
  · simp only [holds, ite_true] at clears
    refine .of_forall fun y y_off => ?_
    have y_side : round.away y < (round.radius : ℚ) := by simpa [body, holds] using y_off
    rcases clears with ⟨i, ne, ⟨c, c_mem, le⟩ | ⟨c, c_mem, le⟩⟩ | spans
    · have le : (c : ℝ) ≤ round.center i - (round.radius : ℚ) := by exact_mod_cast le
      exact .inl ⟨i, ne, .inl ⟨c, c_mem, by linarith⟩⟩
    · have le : (round.center i : ℝ) + (round.radius : ℚ) ≤ c := by exact_mod_cast le
      exact .inl ⟨i, ne, .inr ⟨c, c_mem, by linarith⟩⟩
    · refine .inr (.inr fun i ne => ⟨fun c c_mem => ?_, fun c c_mem => ?_⟩)
      · have le : (c : ℝ) ≤ round.center i - (round.radius : ℚ) := by
          exact_mod_cast (spans i ne).1 c c_mem
        linarith
      · have le : (round.center i : ℝ) + (round.radius : ℚ) ≤ c := by
          exact_mod_cast (spans i ne).2 c c_mem
        linarith
  · rw [ite_eq_right holds] at clears
    have height := abs_le.mp (height.resolve_left (by simpa using holds))
    have lower {i : Fin 3} {c : ℚ} (lt : c < round.center i - round.radius) :
        ∀ᶠ y in 𝓝 x, (c : ℝ) < round.center i - round.away y := by
      have lt : (c : ℝ) < round.center i - (round.radius : ℚ) := by exact_mod_cast lt
      have here : (c : ℝ) < round.center i - round.away x := by linarith
      exact (continuous_const.sub continuous_away).continuousAt.eventually (lt_mem_nhds here)
    have upper {i : Fin 3} {c : ℚ} (lt : round.center i + round.radius < c) :
        ∀ᶠ y in 𝓝 x, round.center i + round.away y < c := by
      have lt : (round.center i : ℝ) + (round.radius : ℚ) < c := by exact_mod_cast lt
      have here : round.center i + round.away x < c := by linarith
      exact (continuous_const.add continuous_away).continuousAt.eventually (gt_mem_nhds here)
    have level : Continuous fun y : ℝ³ => y 2 := PiLp.continuous_apply 2 _ 2
    rcases clears with ⟨i, apart⟩ | spans
    · by_cases at_height : i = 2
      · subst at_height
        simp only [ite_true] at apart
        rcases apart with ⟨c, c_mem, lt⟩ | ⟨c, c_mem, lt⟩
        · have lt : (c : ℝ) < round.center 2 - (round.half : ℚ) := by exact_mod_cast lt
          have here : (c : ℝ) < x 2 := by linarith
          filter_upwards [level.continuousAt.eventually (lt_mem_nhds here)] with y lt _
          exact .inr (.inl (.inl ⟨c, c_mem, lt⟩))
        · have lt : (round.center 2 : ℝ) + (round.half : ℚ) < c := by exact_mod_cast lt
          have here : x 2 < c := by linarith
          filter_upwards [level.continuousAt.eventually (gt_mem_nhds here)] with y lt _
          exact .inr (.inl (.inr ⟨c, c_mem, lt⟩))
      · simp only [at_height, ite_false] at apart
        rcases apart with ⟨c, c_mem, lt⟩ | ⟨c, c_mem, lt⟩
        · exact (lower lt).mono fun y lt _ => .inl ⟨i, at_height, .inl ⟨c, c_mem, lt⟩⟩
        · exact (upper lt).mono fun y lt _ => .inl ⟨i, at_height, .inr ⟨c, c_mem, lt⟩⟩
    · have all : ∀ᶠ y in 𝓝 x, ∀ i ≠ 2,
          (∀ c ∈ block.low i, (c : ℝ) < round.center i - round.away y) ∧
            ∀ c ∈ block.high i, round.center i + round.away y < c := by
        refine eventually_all.mpr fun i => ?_
        by_cases at_height : i = 2
        · exact .of_forall fun _ ne => absurd at_height ne
        · filter_upwards [eventually_option fun c c_mem => lower ((spans i at_height).1 c c_mem),
            eventually_option fun c c_mem => upper ((spans i at_height).2 c c_mem)] with y a b _
          exact ⟨a, b⟩
      exact all.mono fun y spans _ => .inr (.inr spans)

/-- The empty block is empty. -/
private theorem notMem_pin (x : ℝ³) : x ∉ round.pin.inside := fun inside => by
  have := inside 0
  simp only [pin, Option.mem_some_iff, forall_eq'] at this
  linarith [this.1, this.2]

/-- **Near the body the fluid is what it is behind such a map**, with the body as a block. -/
private theorem mem_iff_seen (clears : ∀ block ∈ blocks.rooms ++ blocks.solids,
    round.Clears block) (side : round.away x ≤ (round.radius : ℚ))
    (height : round.holds ∨ |x 2 - round.center 2| ≤ (round.half : ℚ)) {φ : ℝ³ → ℝ³}
    (level : ∀ y, φ y 2 = y 2) (near : ∀ y, ∀ i ≠ 2, |φ y i - round.center i| ≤ round.away y)
    (same : ∀ᶠ y in 𝓝 x, φ y ∈ round.flat.full ↔ y ∈ round.body) :
    ∀ᶠ y in 𝓝 x, y ∈ blocks.region \ round.body ↔ φ y ∈ (round.seen blocks).region := by
  have all := (List.finite_toSet (blocks.rooms ++ blocks.solids)).eventually_all (l := 𝓝 x)
    (p := fun block y => y ∉ round.body → (φ y ∈ block.full ↔ y ∈ block.full) ∧
      (φ y ∈ block.inside ↔ y ∈ block.inside))
  filter_upwards [same, all.mpr fun block mem => (alike (clears block mem) side height).mono
    fun y like y_off => like y_off (φ y) (level y) (near y)] with y same like
  simp only [Blocks.region, seen, Set.mem_sdiff, mem_ofPred_eq, List.mem_cons, exists_eq_or_imp,
    forall_eq_or_imp, notMem_pin, false_or, same]
  by_cases y_mem : y ∈ round.body
  · simp [y_mem]
  · have like := fun block mem => like block mem y_mem
    simp only [y_mem, not_false_eq_true, and_true, true_and]
    change (∃ room ∈ blocks.rooms, y ∈ room.inside) ∧ (∀ solid ∈ blocks.solids, y ∉ solid.full) ↔ _
    refine and_congr (exists_congr fun room => and_congr_right fun mem => ?_)
      (forall_congr' fun solid => forall_congr' fun mem => not_congr ?_)
    · exact (like room (List.mem_append_left _ mem)).2.symm
    · exact (like solid (List.mem_append_right _ mem)).1.symm

/-- **A direction leads out of the fluid at each place of the body** of a cylinder that stands
among blocks, unless the place is within the body. At a height that ends no fluid it has no part
along the axis. -/
theorem exists_leadsOut (stands : round.Stands blocks) (x_mem : x ∈ round.body)
    (side : round.away x ≤ (round.radius : ℚ)) :
    ∃ v, LeadsOut (blocks.region \ round.body) x v ∧
      ∀ z : ℚ, x 2 = z → round.Passes blocks z → v 2 = 0 := by
  have radius_pos : (0 : ℝ) < (round.radius : ℚ) := Rat.cast_pos.mpr round.radius.2
  have height : round.holds ∨ |x 2 - round.center 2| ≤ (round.half : ℚ) := by
    unfold body at x_mem
    split_ifs at x_mem with holds
    exacts [.inl holds, .inr x_mem.2]
  have away_nonneg (y) : 0 ≤ round.away y := norm_nonneg _
  let whole := round.seen blocks
  have pinned (i : Fin 3) : round.center i ∈ whole.cuts i :=
    Blocks.mem_cuts (.inl List.mem_cons_self) (.inl rfl)
  have rim : round.center 0 + round.radius ∈ whole.cuts 0 := by
    refine Blocks.mem_cuts (block := round.flat) (.inr List.mem_cons_self) ?_
    unfold flat
    split_ifs <;> simp
  -- what the check says of a place on the first axis
  have found (first : ℚ) (first_mem : first ∈ [round.center 0, round.center 0 + round.radius])
      (listed : first ∈ whole.cuts 0) (p : ℝ³) (p_0 : p 0 = first) (p_1 : p 1 = round.center 1) :
      ∃ v, LeadsOut whole.region p v ∧ v 1 = 0 ∧ (first = round.center 0 → v 0 = 0) ∧
        ∀ z : ℚ, p 2 = z → round.Passes blocks z → v 2 = 0 := by
    obtain ⟨q, q_mem, order, keeps⟩ :=
      Blocks.exists_corner (fun i => List.ne_nil_of_mem (pinned i)) p
    have on {i : Fin 3} {c : ℚ} (c_mem : c ∈ whole.cuts i) (eq : p i = c) : q i = c :=
      le_antisymm ((order i c c_mem).2 eq.le) ((order i c c_mem).1 eq.ge)
    have q_eq : q = ![first, round.center 1, q 2] := by
      funext i
      fin_cases i
      exacts [on listed p_0, on (pinned 1) p_1, rfl]
    obtain ⟨across, checked⟩ := stands.2 (q 2) (q_mem 2)
    obtain ⟨along, one_way⟩ := checked first first_mem
    rw [← q_eq] at along one_way
    obtain ⟨v, out, rests⟩ := exists_leadsOut_of_keeps fun i =>
      (one_way i).imp (keeps i true) (keeps i false)
    refine ⟨v, out, rests 1 fun up => keeps 1 up (along up), fun same => ?_,
      fun z at_z passes => ?_⟩
    · rw [← same, ← q_eq] at across
      exact rests 0 fun up => keeps 0 up (across up)
    · have := passes.2 first first_mem
      rw [← on passes.1 at_z, ← q_eq] at this
      exact rests 2 fun up => keeps 2 up (this up)
  rcases side.eq_or_lt with on | within
  · -- on the side
    obtain ⟨v', out, v'_1, -, rests⟩ := found _ (by simp) rim (round.unroll x)
      (by simp [unroll, on]) (by simp [unroll])
    let o : ℝ³ := WithLp.toLp 2 fun i => (round.center i : ℝ)
    have on : ‖planar (x - o)‖ = (round.radius : ℚ) := on
    have planar_smooth : ContDiff ℝ ∞ fun y : ℝ³ => planar (y - o) :=
      contDiff_piLp' 2 fun j => by
        fin_cases j
        exacts [(contDiff_coordinate 0).sub contDiff_const,
          (contDiff_coordinate 1).sub contDiff_const]
    have ne : planar (x - o) ≠ 0 := by
      rw [← norm_ne_zero_iff, on]
      exact radius_pos.ne'
    have smooth : ContDiffAt ℝ ∞ round.unroll x := by
      refine contDiffAt_piLp' 2 fun j => ?_
      fin_cases j
      · exact contDiffAt_const.add (planar_smooth.contDiffAt.norm ℝ ne)
      · exact contDiffAt_const
      · exact (contDiff_coordinate 2).contDiffAt
    have slope := smooth.hasStrictFDerivAt (by simp)
    let v : ℝ³ := atHeight ((v' 0 / (round.radius : ℚ)) • planar (x - o)) (v' 2)
    refine ⟨v, LeadsOut.comap slope ?_ (mem_iff_seen stands.1 side height (fun y => rfl)
      (fun y i i_ne => ?_) (.of_forall fun y => ?_)), rests⟩
    · -- a step along the radius changes the distance from the axis alone
      have line : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have one : HasDerivAt (fun s : ℝ => round.unroll (x + s • v))
          (fderiv ℝ round.unroll x v) 0 := by
        have slope' : HasFDerivAt round.unroll (fderiv ℝ round.unroll x) (x + (0 : ℝ) • v) := by
          simpa using slope.hasFDerivAt
        exact slope'.comp_hasDerivAt 0 line
      have two : HasDerivAt (fun s : ℝ => round.unroll x + s • v') v' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add (round.unroll x)
      have same : (fun s : ℝ => round.unroll (x + s • v)) =ᶠ[𝓝 0]
          fun s => round.unroll x + s • v' := by
        have room : ∀ᶠ s : ℝ in 𝓝 0, 0 < 1 + s * (v' 0 / (round.radius : ℚ)) := by
          have : ContinuousAt (fun s : ℝ => 1 + s * (v' 0 / (round.radius : ℚ))) 0 := by fun_prop
          exact this.eventually (lt_mem_nhds (by simp))
        filter_upwards [room] with s s_room
        have moved : planar (x + s • v - o) =
            (1 + s * (v' 0 / (round.radius : ℚ))) • planar (x - o) := by
          ext j
          fin_cases j <;> simp [planar, v, atHeight] <;> ring
        have far : round.away (x + s • v) = round.away x + s * v' 0 := by
          change ‖planar (x + s • v - o)‖ = ‖planar (x - o)‖ + _
          rw [moved, norm_smul, Real.norm_of_nonneg s_room.le, on]
          field_simp
        ext j
        fin_cases j
        · simp [unroll, far, add_assoc]
        · simp [unroll, v'_1]
        · simp [unroll, v, atHeight]
      rw [one.unique (two.congr_of_eventuallyEq same)]
      exact out
    · fin_cases i
      · simp [unroll, abs_of_nonneg (away_nonneg y)]
      · simpa [unroll] using away_nonneg y
      · exact absurd rfl i_ne
    · rw [unroll, mem_flat_iff, body]
      split_ifs <;> rfl
  · -- at an end
    have pillar : ¬round.holds := fun holds => by
      simp only [body, holds, ite_true, mem_ofPred_eq] at x_mem
      linarith
    obtain ⟨v, out, v_1, v_0, rests⟩ := found _ (by simp) (pinned 0) (round.core x)
      (by simp [core]) (by simp [core])
    let lift : ℝ³ →L[ℝ] ℝ³ :=
      (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
    have slope : HasStrictFDerivAt round.core lift x := by
      have : round.core = fun y => WithLp.toLp 2 ![(round.center 0 : ℝ), round.center 1, 0] +
          lift y := by
        funext y
        ext j
        fin_cases j <;> simp [core, lift]
      rw [this]
      exact lift.hasStrictFDerivAt.const_add _
    refine ⟨v, LeadsOut.comap slope ?_ (mem_iff_seen stands.1 side height (fun y => rfl)
      (fun y i i_ne => ?_) ?_), rests⟩
    · convert out using 1
      ext j
      fin_cases j <;> simp [lift, v_1, v_0 rfl]
    · fin_cases i
      · simpa [core] using away_nonneg y
      · simpa [core] using away_nonneg y
      · exact absurd rfl i_ne
    · filter_upwards [continuous_away.continuousAt.eventually (gt_mem_nhds within)] with y y_within
      have := mem_flat_iff (round := round) (r := 0) (z := y 2)
      rw [add_zero] at this
      rw [core, this, body, ite_eq_right pillar, ite_eq_right pillar]
      simp [radius_pos.le, y_within.le]

/-! ### Two cylinders -/

/-- **Two cylinders whose bodies do not touch**, at most one of which holds the fluid. -/
def Apart (one two : Round) : Prop :=
  let gap := (one.center 0 - two.center 0) ^ 2 + (one.center 1 - two.center 1) ^ 2
  match one.holds, two.holds with
  | false, false => (one.radius + two.radius : ℚ) ^ 2 < gap ∨
      (one.half + two.half : ℚ) < |one.center 2 - two.center 2|
  | true, false => two.radius.1 < one.radius.1 ∧ gap < (one.radius - two.radius : ℚ) ^ 2
  | false, true => one.radius.1 < two.radius.1 ∧ gap < (two.radius - one.radius : ℚ) ^ 2
  | true, true => False

instance (one two : Round) : Decidable (one.Apart two) := by
  unfold Apart
  dsimp only
  split <;> infer_instance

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

/-! ### A cylinder and a port -/

/-- **A cylinder that a box does not reach.** -/
def Misses (low high : Fin 3 → ℚ) : Prop :=
  ∃ i, (i = 2 → !round.holds) ∧
    (high i < round.center i - (if i = 2 then round.half else round.radius) ∨
      (round.center i + if i = 2 then round.half else round.radius) < low i)

instance (low high : Fin 3 → ℚ) : Decidable (round.Misses low high) := by
  unfold Misses
  infer_instance

/-- No place of the box is on the body, but within it. -/
theorem Misses.elim {low high : Fin 3 → ℚ} (misses : round.Misses low high)
    (within : ∀ i, (low i : ℝ) ≤ x i ∧ x i ≤ high i) (x_mem : x ∈ round.body)
    (side : round.away x ≤ (round.radius : ℚ)) : False := by
  obtain ⟨i, pillar, apart⟩ := misses
  have in_box := within i
  by_cases at_height : i = 2
  · subst at_height
    have pillar : round.holds = false := by simpa using pillar rfl
    rw [body, ite_eq_right (by simp [pillar])] at x_mem
    simp only [ite_true] at apart
    have near := abs_le.mp x_mem.2
    rcases apart with lt | lt
    · have lt : (high 2 : ℝ) < round.center 2 - (round.half : ℚ) := by exact_mod_cast lt
      linarith
    · have lt : (round.center 2 : ℝ) + (round.half : ℚ) < low 2 := by exact_mod_cast lt
      linarith
  · simp only [at_height, ite_false] at apart
    have near := abs_le.mp (round.abs_sub_center_le x at_height)
    rcases apart with lt | lt
    · have lt : (high i : ℝ) < round.center i - (round.radius : ℚ) := by exact_mod_cast lt
      linarith
    · have lt : (round.center i : ℝ) + (round.radius : ℚ) < low i := by exact_mod_cast lt
      linarith

end Round

end MicroSimulator
