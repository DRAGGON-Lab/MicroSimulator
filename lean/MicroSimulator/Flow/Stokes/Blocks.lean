module

public import Mathlib.Basic.Sign.Basic /- SignType -/
public import MicroSimulator.Flow.Stokes.Sides /- Keeps -/

/-!
# Regions made of blocks

A region that open boxes make and closed boxes are taken from, `Blocks`, looks near each place like
one of finitely many arrangements. A box is told by comparisons of coordinates with its bounds. Near
a place only those bounds matter that the place has as coordinates, and for these it matters on
which side of the bound one stands. So a place is as good as a *corner*, a choice of one bound for
each axis, with a side for each axis (`exists_side`). Whether moving along an axis leads into the
region, `Keeps`, is thus decided at the corners, by comparing rational numbers, `Blocks.KeepsAt`.
-/

@[expose] public section

open Set Filter Topology

namespace MicroSimulator

/-- **A box** with sides along the axes, which may have no end on some of them. -/
structure Block where
  /-- where it begins along each axis -/
  low : Fin 3 → Option ℚ
  /-- where it ends -/
  high : Fin 3 → Option ℚ

namespace Block

variable (block : Block)

/-- The places of the box, with its sides. -/
def full : Set ℝ³ :=
  {x | ∀ i, (∀ c ∈ block.low i, (c : ℝ) ≤ x i) ∧ ∀ c ∈ block.high i, x i ≤ c}

/-- The places of the box, without its sides. -/
def inside : Set ℝ³ :=
  {x | ∀ i, (∀ c ∈ block.low i, (c : ℝ) < x i) ∧ ∀ c ∈ block.high i, x i < c}

/-- **Places beside a corner** `q`, on the sides `s`, that are in the box with its sides. -/
def FullAt (q : Fin 3 → ℚ) (s : Fin 3 → SignType) : Prop :=
  ∀ i, (∀ c ∈ block.low i, c < q i ∨ c = q i ∧ 0 ≤ s i) ∧
    ∀ c ∈ block.high i, q i < c ∨ c = q i ∧ s i ≤ 0

/-- Places beside a corner that are in the box without its sides. -/
def InsideAt (q : Fin 3 → ℚ) (s : Fin 3 → SignType) : Prop :=
  ∀ i, (∀ c ∈ block.low i, ¬(q i < c ∨ c = q i ∧ s i ≤ 0)) ∧
    ∀ c ∈ block.high i, ¬(c < q i ∨ c = q i ∧ 0 ≤ s i)

instance (q : Fin 3 → ℚ) (s : Fin 3 → SignType) : Decidable (block.FullAt q s) :=
  inferInstanceAs (Decidable (∀ _, _))

instance (q : Fin 3 → ℚ) (s : Fin 3 → SignType) : Decidable (block.InsideAt q s) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The box with its sides is closed. -/
theorem isClosed_full : IsClosed block.full := by
  have coordinate (i : Fin 3) : Continuous fun x : ℝ³ => x i := PiLp.continuous_apply 2 _ i
  have same : block.full = ⋂ i, (⋂ c ∈ block.low i, {x : ℝ³ | (c : ℝ) ≤ x i}) ∩
      ⋂ c ∈ block.high i, {x : ℝ³ | x i ≤ c} := by
    ext x
    simp [full]
  rw [same]
  exact isClosed_iInter fun i => (isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_le continuous_const (coordinate i)).inter (isClosed_iInter fun c =>
      isClosed_iInter fun _ => isClosed_le (coordinate i) continuous_const)

/-- Without them it is open. -/
theorem isOpen_inside : IsOpen block.inside := by
  have coordinate (i : Fin 3) : Continuous fun x : ℝ³ => x i := PiLp.continuous_apply 2 _ i
  have low (i : Fin 3) : IsOpen {x : ℝ³ | ∀ c ∈ block.low i, (c : ℝ) < x i} := by
    cases block.low i with
    | none => simp
    | some c => simpa using isOpen_lt continuous_const (coordinate i)
  have high (i : Fin 3) : IsOpen {x : ℝ³ | ∀ c ∈ block.high i, x i < c} := by
    cases block.high i with
    | none => simp
    | some c => simpa using isOpen_lt (coordinate i) continuous_const
  have same : block.inside = ⋂ i, {x : ℝ³ | ∀ c ∈ block.low i, (c : ℝ) < x i} ∩
      {x : ℝ³ | ∀ c ∈ block.high i, x i < c} := by
    ext x
    simp [inside]
  rw [same]
  exact isOpen_iInter_of_finite fun i => (low i).inter (high i)

end Block

/-- **A region made of blocks**: open boxes, from which closed ones are taken. -/
structure Blocks where
  /-- the open boxes -/
  rooms : List Block
  /-- the closed ones -/
  solids : List Block

namespace Blocks

variable (blocks : Blocks)

/-- The places of the region. -/
def region : Set ℝ³ :=
  {x | (∃ room ∈ blocks.rooms, x ∈ room.inside) ∧ ∀ solid ∈ blocks.solids, x ∉ solid.full}

/-- Places beside a corner that are in the region. -/
def RegionAt (q : Fin 3 → ℚ) (s : Fin 3 → SignType) : Prop :=
  (∃ room ∈ blocks.rooms, room.InsideAt q s) ∧ ∀ solid ∈ blocks.solids, ¬solid.FullAt q s

instance (q : Fin 3 → ℚ) (s : Fin 3 → SignType) : Decidable (blocks.RegionAt q s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Moving along an axis beside a corner does not lead into the region.** -/
def KeepsAt (q : Fin 3 → ℚ) (i : Fin 3) (up : Bool) : Prop :=
  ∀ s : Fin 3 → SignType, blocks.RegionAt q s → ∀ side : SignType,
    (if up then side ≤ s i else s i ≤ side) → blocks.RegionAt q (Function.update s i side)

instance (q : Fin 3 → ℚ) (i : Fin 3) (up : Bool) : Decidable (blocks.KeepsAt q i up) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- **The bounds of the boxes** along an axis. -/
def cuts (i : Fin 3) : List ℚ :=
  ((blocks.rooms ++ blocks.solids).flatMap fun block =>
    (block.low i).toList ++ (block.high i).toList).dedup

variable {blocks}

/-- The bounds of a box are among them. -/
theorem mem_cuts {block : Block} (mem : block ∈ blocks.rooms ∨ block ∈ blocks.solids) {i : Fin 3}
    {c : ℚ} (c_mem : c ∈ block.low i ∨ c ∈ block.high i) : c ∈ blocks.cuts i :=
  List.mem_dedup.mpr <| List.mem_flatMap.mpr ⟨block, List.mem_append.mpr mem, by simpa using c_mem⟩

variable (blocks) in
/-- The region is open. -/
theorem isOpen_region : IsOpen blocks.region := by
  have solids : IsClosed (⋃ solid ∈ {solid | solid ∈ blocks.solids}, Block.full solid) :=
    (List.finite_toSet blocks.solids).isClosed_biUnion fun solid _ => solid.isClosed_full
  have rooms : IsOpen (⋃ room ∈ {room | room ∈ blocks.rooms}, Block.inside room) :=
    isOpen_biUnion fun room _ => room.isOpen_inside
  convert rooms.sdiff solids using 1
  ext x
  simp [region]

/-- **Near a number it matters for finitely many bounds** only on which side of one of them one
stands. -/
theorem exists_side {C : List ℚ} (some : C ≠ []) (x : ℝ) :
    ∃ q ∈ C, ∃ f : ℝ → SignType, Monotone f ∧ ∀ᶠ y in 𝓝 x, ∀ c ∈ C,
      ((c : ℝ) ≤ y ↔ c < q ∨ c = q ∧ 0 ≤ f y) ∧ (y ≤ c ↔ q < c ∨ c = q ∧ f y ≤ 0) := by
  -- bounds other than `x` stay on their side
  have rest : ∀ᶠ y in 𝓝 x, ∀ c ∈ C, ((c : ℝ) < x → (c : ℝ) < y) ∧ (x < c → y < c) := by
    have each (c : ℚ) : ∀ᶠ y in 𝓝 x, ((c : ℝ) < x → (c : ℝ) < y) ∧ (x < c → y < c) := by
      refine Filter.Eventually.and ?_ ?_
      · by_cases less : (c : ℝ) < x
        · exact (lt_mem_nhds less).mono fun _ lt _ => lt
        · exact .of_forall fun _ lt => absurd lt less
      · by_cases less : x < c
        · exact (gt_mem_nhds less).mono fun _ lt _ => lt
        · exact .of_forall fun _ lt => absurd lt less
    have all := (List.finite_toSet C).eventually_all (l := 𝓝 x)
      (p := fun c y => ((c : ℝ) < x → (c : ℝ) < y) ∧ (x < c → y < c))
    exact all.mpr fun c _ => each c
  by_cases on : ∃ q ∈ C, (q : ℝ) = x
  · obtain ⟨q, q_mem, rfl⟩ := on
    refine ⟨q, q_mem, fun y => SignType.sign (y - q), fun a b le =>
      SignType.sign.monotone (by linarith), ?_⟩
    filter_upwards [rest] with y sides c c_mem
    have sides := sides c c_mem
    simp only [Rat.cast_lt] at sides
    rw [sign_nonneg_iff, sign_nonpos_iff, sub_nonneg, sub_nonpos]
    rcases lt_trichotomy c q with lt | rfl | gt
    · have := sides.1 lt
      simp [lt, lt.ne, lt.le.not_gt, this.le, this.not_ge]
    · simp
    · have := sides.2 gt
      simp [gt, gt.ne', gt.le.not_gt, this.le, this.not_ge]
  push Not at on
  by_cases below : ∃ c ∈ C, (c : ℝ) < x
  · -- the greatest bound below
    obtain ⟨q, q_mem, most⟩ := (C.toFinset.filter fun c : ℚ => (c : ℝ) < x).exists_max_image id
      (by obtain ⟨c, c_mem, lt⟩ := below; exact ⟨c, by simp [c_mem, lt]⟩)
    simp only [Finset.mem_filter, List.mem_toFinset, id, and_imp] at q_mem most
    refine ⟨q, q_mem.1, fun _ => 1, monotone_const, ?_⟩
    filter_upwards [rest] with y sides c c_mem
    have sides := sides c c_mem
    rcases lt_or_gt_of_ne (on c c_mem) with lt | gt
    · have le := most c c_mem lt
      have := sides.1 lt
      simp [this.le, this.not_ge, le_iff_lt_or_eq.mp le, le.not_gt]
    · have q_lt : q < c := Rat.cast_lt.mp (q_mem.2.trans gt)
      have := sides.2 gt
      simp [this.le, this.not_ge, q_lt, q_lt.le.not_gt, q_lt.ne']
  · push Not at below
    obtain ⟨q, q_mem, least⟩ := C.toFinset.exists_min_image id (by simpa using some)
    simp only [List.mem_toFinset, id] at q_mem least
    refine ⟨q, q_mem, fun _ => -1, monotone_const, ?_⟩
    filter_upwards [rest] with y sides c c_mem
    have := (sides c c_mem).2 (lt_of_le_of_ne (below c c_mem) (on c c_mem).symm)
    have le := least c c_mem
    have nonneg : ¬(0 : SignType) ≤ -1 := by decide
    have nonpos : (-1 : SignType) ≤ 0 := by decide
    simp [this.le, this.not_ge, le.not_gt, nonneg, nonpos, le_iff_lt_or_eq.mp le, eq_comm (a := c)]

/-- **A place is as good as a corner.** The corner is within all bounds that the place is within,
and what moving along an axis does beside the corner it does near the place. -/
theorem exists_corner (cut : ∀ i, blocks.cuts i ≠ []) (x : ℝ³) :
    ∃ q : Fin 3 → ℚ, (∀ i, q i ∈ blocks.cuts i) ∧
      (∀ i, ∀ c ∈ blocks.cuts i, ((c : ℝ) ≤ x i → c ≤ q i) ∧ (x i ≤ c → q i ≤ c)) ∧
        ∀ i up, blocks.KeepsAt q i up → Keeps blocks.region i up x := by
  choose q q_mem f f_mono near using fun i => exists_side (cut i) (x i)
  refine ⟨q, q_mem, fun i c c_mem => ?_, fun i up keeps => ?_⟩
  · have here := (near i).self_of_nhds c c_mem
    exact ⟨fun le => (here.1.mp le).elim le_of_lt fun both => both.1.le,
      fun le => (here.2.mp le).elim le_of_lt fun both => both.1.ge⟩
  -- which places near `x` are in the region
  have same : ∀ᶠ y : ℝ³ in 𝓝 x,
      y ∈ blocks.region ↔ blocks.RegionAt q fun i => f i (y i) := by
    have all : ∀ᶠ y : ℝ³ in 𝓝 x, ∀ i, ∀ c ∈ blocks.cuts i,
        ((c : ℝ) ≤ y i ↔ c < q i ∨ c = q i ∧ 0 ≤ f i (y i)) ∧
          (y i ≤ c ↔ q i < c ∨ c = q i ∧ f i (y i) ≤ 0) :=
      eventually_all.mpr fun i => (PiLp.continuous_apply 2 _ i).continuousAt.eventually (near i)
    filter_upwards [all] with y sides
    refine and_congr (exists_congr fun room => and_congr_right fun mem => ?_)
      (forall_congr' fun solid => forall_congr' fun mem => not_congr ?_)
    · refine forall_congr' fun i => and_congr (forall_congr' fun c => forall_congr' fun c_mem => ?_)
        (forall_congr' fun c => forall_congr' fun c_mem => ?_)
      · exact not_le.symm.trans (not_congr (sides i c (mem_cuts (.inl mem) (.inl c_mem))).2)
      · exact not_le.symm.trans (not_congr (sides i c (mem_cuts (.inl mem) (.inr c_mem))).1)
    · refine forall_congr' fun i => and_congr (forall_congr' fun c => forall_congr' fun c_mem => ?_)
        (forall_congr' fun c => forall_congr' fun c_mem => ?_)
      · exact (sides i c (mem_cuts (.inr mem) (.inl c_mem))).1
      · exact (sides i c (mem_cuts (.inr mem) (.inr c_mem))).2
  filter_upwards [continuous_fst.continuousAt.eventually same,
    continuous_snd.continuousAt.eventually same] with ⟨a, b⟩ at_a at_b agree order b_mem
  refine at_a.mpr ?_
  have moved := keeps _ (at_b.mp b_mem) (f i (a i)) (by
    cases up
    · exact f_mono i (by simpa using order)
    · exact f_mono i (by simpa using order))
  convert moved using 1
  funext j
  by_cases here : j = i
  · subst here
    simp
  · have agree : a j = b j := agree j here
    simp [here, agree]

end Blocks

end MicroSimulator
