module

public import MicroSimulator.Mechanics.Contact.Force.PairForce /- PairLaw -/
public import MicroSimulator.Mechanics.Contact.Force.Surface /- Surface -/

/-!
# The forces in a colony

Every two cells of a colony push on each other, and pull where their kinds hold on to each other.
Every surface pushes on every cell. `Contacts.on` adds up what that does to one cell, as a function
of the kinds and the places of all.

The force between two rods starts from the ends of the stretch that they share, taken along the
first of them. So the law needs to know which of two cells is the first, and takes the one whose
name comes first. The force on it is the opposite of that on the other, so the pushes between cells
add to zero whichever is first (`sum_pairSum_force`).

What a cell feels has no jump as the colony moves (`Contacts.isSteady_on`), and the force on it is
bounded by how far out it lies and how many cells there are (`Contacts.exists_norm_F_le`), which is
what keeps the colony from reaching infinity in finite time.
-/

@[expose] public section

namespace MicroSimulator

/-- **What pushes on the cells of a colony** whose cells are of the kinds `S`: the surfaces, and the
law between two cells, by the kind of the first and that of the second. -/
structure Contacts (S : Type) where
  /-- the surfaces that push -/
  surfaces : List Surface
  /-- the law between two cells -/
  pair : S → S → PairLaw

section PairSum

variable {ι : Type} [Fintype ι] [LinearOrder ι] {F : Type*}

/-- **What the other cells do to cell `i`**, for what each pair does to its first cell and to its
second. -/
noncomputable def pairSum [AddCommMonoid F] (first second : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F)
    (x : ι → RodPlace ℝ³) (i : ι) : F :=
  ∑ j, if i < j then first i j (x i, x j) else if j < i then second j i (x j, x i) else 0

/-- **The pushes between the cells add to zero.** -/
theorem sum_pairSum_force [AddCommGroup F]
    (force : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F) (x : ι → RodPlace ℝ³) :
    ∑ i, pairSum (fun a b q => -force a b q) force x i = 0 := by
  have halves : ∀ i, pairSum (fun a b q => -force a b q) force x i =
      (∑ j, if j < i then force j i (x j, x i) else 0) -
        ∑ j, if i < j then force i j (x i, x j) else 0 := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with before | rfl | after
    · simp [before, before.not_gt]
    · simp
    · simp [after, after.not_gt]
  simp only [halves, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

/-- **Colonies within a region.** -/
def coloniesWithin (ι : Type) (thin thick R : ℝ) : Set (ι → RodPlace ℝ³) :=
  {x | ∀ i, x i ∈ rodsWithin ℝ³ thin thick R}

variable {thin thick R : ℝ}

omit [LinearOrder ι] in
/-- What is steady for rods is steady for one cell of a colony. -/
theorem IsSteady.ofCell [NormedAddCommGroup F] {f : RodPlace ℝ³ → F}
    (steady : IsSteady (rodsWithin ℝ³ thin thick R) f) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R) fun x => f (x i) :=
  steady.along (fun _ within => within i) fun x y => dist_le_pi_dist x y i

/-- **What the other cells do has no jump** where what a pair does has none. -/
theorem isSteady_pairSum [NormedAddCommGroup F]
    {first second : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F}
    (steady_first : ∀ a b, IsSteady (pairsWithin ℝ³ thin thick R) (first a b))
    (steady_second : ∀ a b, IsSteady (pairsWithin ℝ³ thin thick R) (second a b)) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R) fun x => pairSum first second x i := by
  refine IsSteady.sum _ fun j _ => ?_
  split_ifs
  · exact (steady_first i j).along (g := fun x : ι → RodPlace ℝ³ => (x i, x j))
      (fun _ within => ⟨within i, within j⟩)
      fun x y => max_le (dist_le_pi_dist x y i) (dist_le_pi_dist x y j)
  · exact (steady_second j i).along (g := fun x : ι → RodPlace ℝ³ => (x j, x i))
      (fun _ within => ⟨within j, within i⟩)
      fun x y => max_le (dist_le_pi_dist x y j) (dist_le_pi_dist x y i)
  · exact .const 0

/-- **What the other cells do is bounded** by how many there are, where what a pair does is. -/
theorem norm_pairSum_le [NormedAddCommGroup F]
    {first second : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F}
    {P : ℝ} (P_nonneg : 0 ≤ P)
    (first_le : ∀ a b, ∀ q ∈ pairsWithin ℝ³ thin thick R, ‖first a b q‖ ≤ P)
    (second_le : ∀ a b, ∀ q ∈ pairsWithin ℝ³ thin thick R, ‖second a b q‖ ≤ P)
    {x : ι → RodPlace ℝ³} (within : x ∈ coloniesWithin ι thin thick R) (i : ι) :
    ‖pairSum first second x i‖ ≤ Fintype.card ι * P := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ P fun j _ => ?_).trans_eq ?_)
  · split_ifs
    · exact first_le i j _ ⟨within i, within j⟩
    · exact second_le j i _ ⟨within j, within i⟩
    · rwa [norm_zero]
  · rw [nsmul_eq_mul, Finset.card_univ]

end PairSum

namespace Contacts

variable {S : Type} (contacts : Contacts S) {ι : Type} [Fintype ι] [LinearOrder ι] {thin thick : ℝ}

/-- **What is done to cell `i`** of a colony whose cells are of the kinds `kind` and lie at the
places `x`. The pulls on a cell take load off it, down to nothing. -/
noncomputable def on (kind : ι → S) (x : ι → RodPlace ℝ³) (i : ι) : ContactForce where
  F := (contacts.surfaces.map fun surface => surface.F (x i)).sum +
    pairSum (fun a b q => -(contacts.pair (kind a) (kind b)).force q)
      (fun a b q => (contacts.pair (kind a) (kind b)).force q) x i
  Q := (contacts.surfaces.map fun surface => surface.Q (x i)).sum +
    pairSum (fun a b q => (contacts.pair (kind a) (kind b)).firstMoment q)
      (fun a b q => (contacts.pair (kind a) (kind b)).secondMoment q) x i
  load := max 0 ((contacts.surfaces.map fun surface => surface.load (x i)).sum +
    pairSum (fun a b q => (contacts.pair (kind a) (kind b)).firstLoad q)
      (fun a b q => (contacts.pair (kind a) (kind b)).secondLoad q) x i)
  pressing := (contacts.surfaces.map fun surface => surface.pressing (x i)).sum

/-- **Contacts that press**: no surface pulls. -/
def Presses : Prop :=
  ∀ surface ∈ contacts.surfaces, surface.Presses

/-- **Regular contacts**: every surface is regular among cells with radii from `thin` to
`thick`. -/
def IsRegular (thin thick : ℝ) : Prop :=
  ∀ surface ∈ contacts.surfaces, surface.IsRegular thin thick

variable {contacts}

omit [LinearOrder ι] in
/-- A sum over surfaces has no jump where each part has none. -/
private theorem isSteady_surfaces {F : Type*} [NormedAddCommGroup F] {R : ℝ}
    (part : Surface → RodPlace ℝ³ → F) (surfaces : List Surface)
    (steady : ∀ surface ∈ surfaces, IsSteady (rodsWithin ℝ³ thin thick R) (part surface)) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R) fun x =>
      (surfaces.map fun surface => part surface (x i)).sum := by
  induction surfaces with
  | nil => simpa using IsSteady.const (0 : F)
  | cons surface surfaces step =>
    simp only [List.map_cons, List.sum_cons]
    exact ((steady surface List.mem_cons_self).ofCell i).add
      (step fun other mem => steady other (List.mem_cons_of_mem _ mem))

/-- **What contacts do to a cell has no jump** as the colony moves. -/
theorem isSteady_on (thin_pos : 0 < thin) (regular : contacts.IsRegular thin thick) (R : ℝ)
    (kind : ι → S) (i : ι) : IsSteady (coloniesWithin ι thin thick R)
        (fun x => (contacts.on kind x i).F) ∧
      IsSteady (coloniesWithin ι thin thick R) (fun x => (contacts.on kind x i).Q) ∧
      IsSteady (coloniesWithin ι thin thick R) (fun x => (contacts.on kind x i).load) ∧
      IsSteady (coloniesWithin ι thin thick R) fun x => (contacts.on kind x i).pressing := by
  have force (a b : ι) :=
    (contacts.pair (kind a) (kind b)).isSteady_force (E := ℝ³) (thick := thick) (R := R) thin_pos
  have moments (a b : ι) :=
    (contacts.pair (kind a) (kind b)).isSteady_moment (E := ℝ³) (thick := thick) (R := R) thin_pos
  have loads (a b : ι) :=
    (contacts.pair (kind a) (kind b)).isSteady_load (E := ℝ³) (thick := thick) (R := R) thin_pos
  exact ⟨(isSteady_surfaces Surface.F _ (fun _ mem => (regular _ mem).isSteady_F R) i).add
      (isSteady_pairSum (fun a b => (force a b).neg) force i),
    (isSteady_surfaces Surface.Q _ (fun _ mem => (regular _ mem).isSteady_Q R) i).add
      (isSteady_pairSum (fun a b => (moments a b).1) (fun a b => (moments a b).2) i),
    (IsSteady.const 0).max
      ((isSteady_surfaces Surface.load _ (fun _ mem => (regular _ mem).isSteady_load R) i).add
        (isSteady_pairSum (fun a b => (loads a b).1) (fun a b => (loads a b).2) i)),
    isSteady_surfaces Surface.pressing _ (fun _ mem => (regular _ mem).isSteady_pressing R) i⟩

/-- **A load presses and never pulls.** -/
theorem load_on_nonneg (kind : ι → S) (x : ι → RodPlace ℝ³) (i : ι) :
    0 ≤ (contacts.on kind x i).load :=
  le_max_left _ _

/-- **Surfaces press and never pull.** -/
theorem pressing_on_nonneg (presses : contacts.Presses) (kind : ι → S)
    (x : ι → RodPlace ℝ³) (i : ι) :
    0 ≤ (contacts.on kind x i).pressing := by
  refine List.sum_nonneg fun a a_mem => ?_
  obtain ⟨surface, mem, rfl⟩ := List.mem_map.mp a_mem
  exact (presses surface mem).pressing_nonneg _

/-- **The force on a cell is bounded** by how far out it lies and by how many cells there are. -/
theorem exists_norm_F_le [Finite S] (thin_pos : 0 < thin)
    (regular : contacts.IsRegular thin thick) :
    ∃ A, 0 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (kind : ι → S) (R : ℝ),
      ∀ x ∈ coloniesWithin ι thin thick R, ∀ i,
        ‖(contacts.on kind x i).F‖ ≤ A * (1 + R + Fintype.card ι) := by
  have walls : ∃ A, 0 ≤ A ∧ ∀ R, ∀ x ∈ rodsWithin ℝ³ thin thick R,
      ‖(contacts.surfaces.map fun surface => surface.F x).sum‖ ≤ A * (1 + R) := by
    unfold IsRegular at regular
    generalize contacts.surfaces = surfaces at regular
    induction surfaces with
    | nil => exact ⟨0, le_rfl, fun R x _ => by simp⟩
    | cons surface surfaces step =>
      obtain ⟨A, A_nonneg, A_le⟩ := (regular surface List.mem_cons_self).exists_norm_F_le
      obtain ⟨B, B_nonneg, B_le⟩ := step fun other mem => regular other (List.mem_cons_of_mem _ mem)
      refine ⟨A + B, add_nonneg A_nonneg B_nonneg, fun R x within => ?_⟩
      rw [List.map_cons, List.sum_cons, add_mul]
      exact norm_add_le_of_le (A_le R x within) (B_le R x within)
  obtain ⟨A, A_nonneg, A_le⟩ := walls
  have := Fintype.ofFinite S
  let most (a b : S) : ℝ :=
    2 * ((contacts.pair a b).k * (2 * |thick|) + (contacts.pair a b).hold)
  have most_nonneg (a b : S) : 0 ≤ most a b := by
    have := (contacts.pair a b).k_nonneg
    have := (contacts.pair a b).hold_nonneg
    positivity
  let P := ∑ a, ∑ b, most a b
  have P_nonneg : 0 ≤ P := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => most_nonneg a b
  have most_le (a b : S) : most a b ≤ P := by
    have row : most a b ≤ ∑ b, most a b :=
      Finset.single_le_sum (fun b _ => most_nonneg a b) (Finset.mem_univ b)
    have rows : ∑ b, most a b ≤ P :=
      Finset.single_le_sum (f := fun a => ∑ b, most a b)
        (fun a _ => Finset.sum_nonneg fun b _ => most_nonneg a b) (Finset.mem_univ a)
    exact row.trans rows
  have force_le (R : ℝ) (a b : S) (q : RodPlace ℝ³ × RodPlace ℝ³)
      (within : q ∈ pairsWithin ℝ³ thin thick R) : ‖(contacts.pair a b).force q‖ ≤ P := by
    have k_nonneg := (contacts.pair a b).k_nonneg
    have wide : PairLaw.width q ≤ 2 * |thick| := by
      have := le_abs_self thick
      unfold PairLaw.width
      linarith [within.1.2.2.2.2, within.2.2.2.2.2]
    have each (side : ℝ) : ‖(contacts.pair a b).contactForce q side‖ ≤
        (contacts.pair a b).k * (2 * |thick|) + (contacts.pair a b).hold :=
      ((contacts.pair a b).norm_contactForce_le thin_pos within side).trans (by gcongr)
    have both : ‖(contacts.pair a b).force q‖ ≤ most a b :=
      (norm_add_le_of_le (each _) (each _)).trans_eq (two_mul _).symm
    exact both.trans (most_le a b)
  refine ⟨A + P, add_nonneg A_nonneg P_nonneg, fun {ι} _ _ kind R x within i => ?_⟩
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within i).1
  have others : ‖pairSum (fun a b q => -(contacts.pair (kind a) (kind b)).force q)
      (fun a b q => (contacts.pair (kind a) (kind b)).force q) x i‖ ≤ Fintype.card ι * P :=
    norm_pairSum_le P_nonneg (fun a b q mem => (norm_neg _).trans_le (force_le R _ _ q mem))
      (fun a b q mem => force_le R _ _ q mem) within i
  refine (norm_add_le_of_le (A_le R _ (within i)) others).trans ?_
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith [mul_nonneg A_nonneg this, mul_nonneg P_nonneg R_nonneg]

/-! ### Nothing that pushes -/

/-- **Nothing pushes**: no surface, and a law between cells with no stiffness. -/
def none : Contacts S where
  surfaces := []
  pair _ _ := ⟨0, 1, 0, 1, le_rfl, le_rfl, by norm_num, one_pos⟩

/-- Then nothing is done to any cell. -/
theorem on_none (kind : ι → S) (x : ι → RodPlace ℝ³) (i : ι) :
    none.on kind x i = ⟨0, 0, 0, 0⟩ := by
  have unmoved (a b : S) (q : RodPlace ℝ³ × RodPlace ℝ³) (side : ℝ) :
      (none.pair a b).pushForce q side = 0 ∧ (none.pair a b).pullForce q side = 0 := by
    constructor
    · simp [none, PairLaw.pushForce, PairLaw.push]
    · rw [PairLaw.pullForce, PairLaw.draw, PairLaw.pull_of_hold _ rfl, zero_mul, zero_smul,
        smul_zero]
  have still (a b : S) (q : RodPlace ℝ³ × RodPlace ℝ³) (side : ℝ) :
      (none.pair a b).contactForce q side = 0 := by
    rw [PairLaw.contactForce, (unmoved a b q side).1, (unmoved a b q side).2, sub_zero]
  ext1 <;> simp [on, pairSum, PairLaw.force, PairLaw.firstMoment, PairLaw.secondMoment,
    PairLaw.firstLoad, PairLaw.secondLoad, PairLaw.firstContactLoad, PairLaw.secondContactLoad,
    still, unmoved] <;> simp [none]

/-! ### The law -/

/-- **The place of a rod**, of its center, its axis, its length, and its radius. -/
def _root_.MicroSimulator.Rod.place (rod : Rod) : RodPlace ℝ³ :=
  (rod.x, rod.p, rod.l, rod.r)

/-- **The law of these contacts**: what is done to each cell is the sum over all that push and pull,
for the kind of a cell that its mark gives. -/
noncomputable def law (contacts : Contacts S) (presses : contacts.Presses) {M : Type*}
    (kind : M → S) : ContactLaw M where
  Exerts rod mark g := ∀ i, g i = contacts.on (fun i => kind (mark i)) (fun i => (rod i).place) i
  load_nonneg exerts i := by
    rw [exerts i]
    exact load_on_nonneg _ _ i
  pressing_nonneg exerts i := by
    rw [exerts i]
    exact pressing_on_nonneg presses _ _ i

end Contacts

end MicroSimulator
