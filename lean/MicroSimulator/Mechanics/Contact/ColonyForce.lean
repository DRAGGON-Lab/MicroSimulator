module

public import MicroSimulator.Mechanics.Contact.PairForce /- PairLaw -/
public import MicroSimulator.Mechanics.Contact.Surface /- Surface -/

/-!
# The forces in a colony

Every two cells of a colony push on each other, and every surface pushes on every cell.
`Contacts.on` adds up what that does to one cell, as a function of the places of all.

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

/-- **What pushes on the cells of a colony**: the surfaces, and the law between cells. -/
structure Contacts where
  /-- the surfaces that push -/
  surfaces : List Surface
  /-- the law between two cells -/
  pair : PairLaw

section PairSum

variable {ι : Type} [Fintype ι] [LinearOrder ι] {F : Type*}

/-- **What the other cells do to cell `i`**, for what a pair does to its first cell and to its
second. -/
noncomputable def pairSum [AddCommMonoid F] (first second : RodPlace ℝ³ × RodPlace ℝ³ → F)
    (x : ι → RodPlace ℝ³) (i : ι) : F :=
  ∑ j, if i < j then first (x i, x j) else if j < i then second (x j, x i) else 0

/-- **The pushes between the cells add to zero.** -/
theorem sum_pairSum_force [AddCommGroup F] (force : RodPlace ℝ³ × RodPlace ℝ³ → F)
    (x : ι → RodPlace ℝ³) : ∑ i, pairSum (fun q => -force q) force x i = 0 := by
  have halves : ∀ i, pairSum (fun q => -force q) force x i =
      (∑ j, if j < i then force (x j, x i) else 0) -
        ∑ j, if i < j then force (x i, x j) else 0 := by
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
theorem isSteady_pairSum [NormedAddCommGroup F] {first second : RodPlace ℝ³ × RodPlace ℝ³ → F}
    (steady_first : IsSteady (pairsWithin ℝ³ thin thick R) first)
    (steady_second : IsSteady (pairsWithin ℝ³ thin thick R) second) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R) fun x => pairSum first second x i := by
  refine IsSteady.sum _ fun j _ => ?_
  split_ifs
  · exact steady_first.along (g := fun x : ι → RodPlace ℝ³ => (x i, x j))
      (fun _ within => ⟨within i, within j⟩)
      fun x y => max_le (dist_le_pi_dist x y i) (dist_le_pi_dist x y j)
  · exact steady_second.along (g := fun x : ι → RodPlace ℝ³ => (x j, x i))
      (fun _ within => ⟨within j, within i⟩)
      fun x y => max_le (dist_le_pi_dist x y j) (dist_le_pi_dist x y i)
  · exact .const 0

end PairSum

namespace Contacts

variable (contacts : Contacts) {ι : Type} [Fintype ι] [LinearOrder ι] {thin thick : ℝ}

/-- **What is done to cell `i`** of a colony whose cells lie at the places `x`. -/
noncomputable def on (x : ι → RodPlace ℝ³) (i : ι) : ContactForce where
  F := (contacts.surfaces.map fun surface => surface.F (x i)).sum +
    pairSum (fun q => -contacts.pair.force q) (fun q => contacts.pair.force q) x i
  Q := (contacts.surfaces.map fun surface => surface.Q (x i)).sum +
    pairSum (fun q => contacts.pair.firstMoment q) (fun q => contacts.pair.secondMoment q) x i
  load := (contacts.surfaces.map fun surface => surface.load (x i)).sum +
    pairSum (fun q => contacts.pair.firstLoad q) (fun q => contacts.pair.secondLoad q) x i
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
    (i : ι) : IsSteady (coloniesWithin ι thin thick R) (fun x => (contacts.on x i).F) ∧
      IsSteady (coloniesWithin ι thin thick R) (fun x => (contacts.on x i).Q) ∧
      IsSteady (coloniesWithin ι thin thick R) (fun x => (contacts.on x i).load) ∧
      IsSteady (coloniesWithin ι thin thick R) fun x => (contacts.on x i).pressing := by
  have force := contacts.pair.isSteady_force (E := ℝ³) (thick := thick) (R := R) thin_pos
  have moments := contacts.pair.isSteady_moment (E := ℝ³) (thick := thick) (R := R) thin_pos
  have loads := contacts.pair.isSteady_load (E := ℝ³) (thick := thick) (R := R) thin_pos
  exact ⟨(isSteady_surfaces Surface.F _ (fun _ mem => (regular _ mem).isSteady_F R) i).add
      (isSteady_pairSum force.neg force i),
    (isSteady_surfaces Surface.Q _ (fun _ mem => (regular _ mem).isSteady_Q R) i).add
      (isSteady_pairSum moments.1 moments.2 i),
    (isSteady_surfaces Surface.load _ (fun _ mem => (regular _ mem).isSteady_load R) i).add
      (isSteady_pairSum loads.1 loads.2 i),
    isSteady_surfaces Surface.pressing _ (fun _ mem => (regular _ mem).isSteady_pressing R) i⟩

/-- **A load presses and never pulls**, on cells that have a radius. -/
theorem load_on_nonneg (presses : contacts.Presses) {x : ι → RodPlace ℝ³}
    (r_pos : ∀ i, 0 < (x i).2.2.2) (i : ι) : 0 ≤ (contacts.on x i).load := by
  have short_pos (j : ι) : 0 < shortLength (x j).2.2.2 := by
    have := r_pos j
    unfold shortLength
    positivity
  refine add_nonneg (List.sum_nonneg fun a a_mem => ?_) (Finset.sum_nonneg fun j _ => ?_)
  · obtain ⟨surface, mem, rfl⟩ := List.mem_map.mp a_mem
    exact (presses surface mem).load_nonneg _ (r_pos i)
  · split_ifs
    · exact add_nonneg (contactLoad_nonneg (short_pos i) _ _ _ _)
        (contactLoad_nonneg (short_pos i) _ _ _ _)
    · exact add_nonneg (contactLoad_nonneg (short_pos i) _ _ _ _)
        (contactLoad_nonneg (short_pos i) _ _ _ _)
    · exact le_rfl

/-- **Surfaces press and never pull.** -/
theorem pressing_on_nonneg (presses : contacts.Presses) (x : ι → RodPlace ℝ³) (i : ι) :
    0 ≤ (contacts.on x i).pressing := by
  refine List.sum_nonneg fun a a_mem => ?_
  obtain ⟨surface, mem, rfl⟩ := List.mem_map.mp a_mem
  exact (presses surface mem).pressing_nonneg _

/-- **The force on a cell is bounded** by how far out it lies and by how many cells there are. -/
theorem exists_norm_F_le (thin_pos : 0 < thin) (regular : contacts.IsRegular thin thick) :
    ∃ A, 0 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (R : ℝ),
      ∀ x ∈ coloniesWithin ι thin thick R, ∀ i,
        ‖(contacts.on x i).F‖ ≤ A * (1 + R + Fintype.card ι) := by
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
  have k_nonneg := contacts.pair.k_nonneg
  let P := 2 * (contacts.pair.k * (2 * |thick|))
  have P_nonneg : 0 ≤ P := by positivity
  have force_le {R : ℝ} {q : RodPlace ℝ³ × RodPlace ℝ³} (within : q ∈ pairsWithin ℝ³ thin thick R) :
      ‖contacts.pair.force q‖ ≤ P := by
    have wide : PairLaw.width q ≤ 2 * |thick| := by
      have := le_abs_self thick
      unfold PairLaw.width
      linarith [within.1.2.2.2.2, within.2.2.2.2.2]
    have each (side : ℝ) : ‖contacts.pair.contactForce q side‖ ≤
        contacts.pair.k * (2 * |thick|) :=
      (contacts.pair.norm_contactForce_le thin_pos within side).trans (by gcongr)
    refine (norm_add_le_of_le (each _) (each _)).trans_eq ?_
    simp only [P]
    ring
  refine ⟨A + P, add_nonneg A_nonneg P_nonneg, fun {ι} _ _ R x within i => ?_⟩
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within i).1
  have others : ‖pairSum (fun q => -contacts.pair.force q) (fun q => contacts.pair.force q) x i‖ ≤
      Fintype.card ι * P := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ P fun j _ => ?_).trans_eq ?_)
    · split_ifs
      · rw [norm_neg]
        exact force_le ⟨within i, within j⟩
      · exact force_le ⟨within j, within i⟩
      · rwa [norm_zero]
    · rw [nsmul_eq_mul, Finset.card_univ]
  refine (norm_add_le_of_le (A_le R _ (within i)) others).trans ?_
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith [mul_nonneg A_nonneg this, mul_nonneg P_nonneg R_nonneg]

/-! ### Nothing that pushes -/

/-- **Nothing pushes**: no surface, and a law between cells with no stiffness. -/
def none : Contacts where
  surfaces := []
  pair := ⟨0, 1, le_rfl, one_pos⟩

/-- Then nothing is done to any cell. -/
theorem on_none (x : ι → RodPlace ℝ³) (i : ι) : none.on x i = ⟨0, 0, 0, 0⟩ := by
  have still (q : RodPlace ℝ³ × RodPlace ℝ³) (side : ℝ) : none.pair.contactForce q side = 0 := by
    simp [none, PairLaw.contactForce, PairLaw.push]
  have unloaded (short : ℝ) (p : ℝ³) (s l : ℝ) : contactLoad short p 0 s l = 0 := by
    simp [contactLoad, contactLever]
  ext1 <;> simp [on, pairSum, PairLaw.force, PairLaw.firstMoment, PairLaw.secondMoment,
    PairLaw.firstLoad, PairLaw.secondLoad, still, unloaded] <;> simp [none]

/-! ### The law -/

/-- **The place of a rod**, of its center, its axis, its length, and its radius. -/
def _root_.MicroSimulator.Rod.place (rod : Rod) : RodPlace ℝ³ :=
  (rod.x, rod.p, rod.l, rod.r)

/-- **The law of these contacts**: what is done to each cell is the sum over all that push. -/
noncomputable def law (contacts : Contacts) (presses : contacts.Presses) {M : Type*} :
    ContactLaw M where
  Exerts rod _ g := ∀ i, g i = contacts.on (fun i => (rod i).place) i
  load_nonneg {_ _ _ rod _ _} exerts i := by
    rw [exerts i]
    exact load_on_nonneg presses (fun i => (rod i).r_pos) i
  pressing_nonneg exerts i := by
    rw [exerts i]
    exact pressing_on_nonneg presses _ i

end Contacts

end MicroSimulator
