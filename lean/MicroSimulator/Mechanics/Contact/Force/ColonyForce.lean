module

public import MicroSimulator.Mechanics.Contact.Force.JointForce /- JointLaw, Tips -/
public import MicroSimulator.Mechanics.Contact.Force.LinkForce /- Pull -/
public import MicroSimulator.Mechanics.Contact.Force.PairForce /- PairLaw -/
public import MicroSimulator.Mechanics.Contact.Force.Surface /- Surface -/
public import MicroSimulator.Mechanics.Contact.Geometry.Nearness /- nearnessAcross -/

/-!
# The forces in a colony

Every two cells of a colony push on each other, and pull where their kinds hold on to each other.
Every surface pushes on every cell, and a joint pulls the two cells that it holds. `Contacts.on`
adds up what that does to one cell, as a function of the kinds, the joints, and the places of all,
and of what the links of the cell to surfaces do to it.
`Contacts.past` says how far the joint at the upper tip of a cell is past its strength, where it
lets go, and `Contacts.touch` how near a pole of a cell is to the nearest surface, where links bind.

The force between two rods starts from the ends of the stretch that they share, taken along the
first of them. So the law needs to know which of two cells is the first, and takes the one whose
name comes first. The force on it is the opposite of that on the other, so the pushes between cells
add to zero whichever is first (`sum_pairSum_force`). A joint tells its two cells apart by itself,
and its pulls add to zero too (`sum_jointSum_force`).

What a cell feels has no jump as the colony moves (`Contacts.isSteady_on`), and the force on it is
bounded by how far out it lies and how many cells there are (`Contacts.exists_norm_F_le`), which is
what keeps the colony from reaching infinity in finite time. So is the load on it
(`Contacts.exists_load_le`), which keeps its length from changing at any speed.
-/

@[expose] public section

namespace MicroSimulator

/-- **What pushes on the cells of a colony** whose cells are of the kinds `S`: the surfaces, and the
laws between two cells and of the joint between two, by the kind of the first and that of the
second. -/
structure Contacts (S : Type) where
  /-- the surfaces that push -/
  surfaces : List Surface
  /-- the law between two cells -/
  pair : S → S → PairLaw
  /-- the law of the joint between two cells -/
  joint : S → S → JointLaw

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

/-- **What the joints do to cell `i`**, for what each does to its first cell and to its second. -/
def jointSum [AddCommMonoid F] (tips : ι → Tips)
    (first second : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F) (x : ι → RodPlace ℝ³) (i : ι) : F :=
  ∑ j, ((if (tips i).Joins (tips j) then first i j (x i, x j) else 0) +
    if (tips j).Joins (tips i) then second j i (x j, x i) else 0)

omit [LinearOrder ι] in
/-- **The pulls of the joints add to zero.** -/
theorem sum_jointSum_force [AddCommGroup F] (tips : ι → Tips)
    (force : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F) (x : ι → RodPlace ℝ³) :
    ∑ i, jointSum tips force (fun a b q => -force a b q) x i = 0 := by
  simp only [jointSum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if (tips j).Joins (tips i) then _ else _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> simp

omit [LinearOrder ι] in
/-- **What the joints do has no jump** where what a joint does has none. -/
theorem isSteady_jointSum [NormedAddCommGroup F] (tips : ι → Tips)
    {first second : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F}
    (steady_first : ∀ a b, IsSteady (pairsWithin ℝ³ thin thick R) (first a b))
    (steady_second : ∀ a b, IsSteady (pairsWithin ℝ³ thin thick R) (second a b)) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R) fun x => jointSum tips first second x i := by
  have pair {f : RodPlace ℝ³ × RodPlace ℝ³ → F} (steady : IsSteady (pairsWithin ℝ³ thin thick R) f)
      (a b : ι) : IsSteady (coloniesWithin ι thin thick R) fun x => f (x a, x b) :=
    steady.along (g := fun x : ι → RodPlace ℝ³ => (x a, x b))
      (fun _ within => ⟨within a, within b⟩)
      fun x y => max_le (dist_le_pi_dist x y a) (dist_le_pi_dist x y b)
  refine IsSteady.sum _ fun j _ => .add ?_ ?_ <;> split_ifs
  exacts [pair (steady_first i j) i j, .const 0, pair (steady_second j i) j i, .const 0]

omit [LinearOrder ι] in
/-- **What the joints do is bounded** by how many cells there are, where what a joint does is. -/
theorem norm_jointSum_le [NormedAddCommGroup F] (tips : ι → Tips)
    {first second : ι → ι → RodPlace ℝ³ × RodPlace ℝ³ → F} {P : ℝ} (P_nonneg : 0 ≤ P)
    (first_le : ∀ a b, ∀ q ∈ pairsWithin ℝ³ thin thick R, ‖first a b q‖ ≤ P)
    (second_le : ∀ a b, ∀ q ∈ pairsWithin ℝ³ thin thick R, ‖second a b q‖ ≤ P)
    {x : ι → RodPlace ℝ³} (within : x ∈ coloniesWithin ι thin thick R) (i : ι) :
    ‖jointSum tips first second x i‖ ≤ Fintype.card ι * (2 * P) := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 * P) fun j _ => ?_).trans_eq ?_)
  · rw [two_mul]
    refine norm_add_le_of_le ?_ ?_ <;> split_ifs
    exacts [first_le _ _ _ ⟨within i, within j⟩, by rwa [norm_zero],
      second_le _ _ _ ⟨within j, within i⟩, by rwa [norm_zero]]
  · rw [nsmul_eq_mul, Finset.card_univ]

end PairSum

namespace Contacts

variable {S : Type} (contacts : Contacts S) {ι : Type} [Fintype ι] [LinearOrder ι] {thin thick : ℝ}

/-- **What is done to cell `i`** of a colony, for the kind and the joints of each cell, `who`, the
places `x`, and what the links of the cell do to it, `pull`. The pulls on a cell take load off it,
down to nothing. -/
noncomputable def on (who : ι → S × Tips) (x : ι → RodPlace ℝ³) (i : ι) (pull : Pull) :
    ContactForce where
  F := (contacts.surfaces.map fun surface => surface.F (x i)).sum +
    pairSum (fun a b q => -(contacts.pair (who a).1 (who b).1).force q)
      (fun a b q => (contacts.pair (who a).1 (who b).1).force q) x i +
    jointSum (fun a => (who a).2) (fun a b q => (contacts.joint (who a).1 (who b).1).force q)
      (fun a b q => -(contacts.joint (who a).1 (who b).1).force q) x i + pull.1
  Q := (contacts.surfaces.map fun surface => surface.Q (x i)).sum +
    pairSum (fun a b q => (contacts.pair (who a).1 (who b).1).firstMoment q)
      (fun a b q => (contacts.pair (who a).1 (who b).1).secondMoment q) x i +
    jointSum (fun a => (who a).2) (fun a b q => (contacts.joint (who a).1 (who b).1).firstMoment q)
      (fun a b q => (contacts.joint (who a).1 (who b).1).secondMoment q) x i + pull.2.1
  load := max 0 ((contacts.surfaces.map fun surface => surface.load (x i)).sum +
    pairSum (fun a b q => (contacts.pair (who a).1 (who b).1).firstLoad q)
      (fun a b q => (contacts.pair (who a).1 (who b).1).secondLoad q) x i +
    jointSum (fun a => (who a).2) (fun a b q => (contacts.joint (who a).1 (who b).1).firstLoad q)
      (fun a b q => (contacts.joint (who a).1 (who b).1).secondLoad q) x i + pull.2.2)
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

/-- **What contacts do to a cell has no jump** as the colony moves and as the pull of its links
varies. -/
theorem isSteady_on (thin_pos : 0 < thin) (regular : contacts.IsRegular thin thick) (R : ℝ)
    (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R})
        (fun s => (contacts.on who s.1 i s.2).F) ∧
      IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R})
        (fun s => (contacts.on who s.1 i s.2).Q) ∧
      IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R})
        (fun s => (contacts.on who s.1 i s.2).load) ∧
      IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R})
        fun s => (contacts.on who s.1 i s.2).pressing := by
  have place {F : Type} [NormedAddCommGroup F] {f : (ι → RodPlace ℝ³) → F}
      (steady : IsSteady (coloniesWithin ι thin thick R) f) :
      IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R}) fun s => f s.1 :=
    steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _
  have force (a b : ι) :=
    (contacts.pair (who a).1 (who b).1).isSteady_force (E := ℝ³) (thick := thick) (R := R) thin_pos
  have moments (a b : ι) :=
    (contacts.pair (who a).1 (who b).1).isSteady_moment (E := ℝ³) (thick := thick) (R := R) thin_pos
  have loads (a b : ι) :=
    (contacts.pair (who a).1 (who b).1).isSteady_load (E := ℝ³) (thick := thick) (R := R) thin_pos
  have joint_force (a b : ι) :=
    (contacts.joint (who a).1 (who b).1).isSteady_force (E := ℝ³) (thick := thick) (R := R) thin_pos
  have joint_moments (a b : ι) :=
    (contacts.joint (who a).1 (who b).1).isSteady_moment (E := ℝ³) (thick := thick) (R := R)
      thin_pos
  have joint_loads (a b : ι) :=
    (contacts.joint (who a).1 (who b).1).isSteady_load (E := ℝ³) (thick := thick) (R := R) thin_pos
  have F := ((isSteady_surfaces Surface.F _ (fun _ mem => (regular _ mem).isSteady_F R) i).add
    (isSteady_pairSum (fun a b => (force a b).neg) force i)).add
      (isSteady_jointSum (fun a => (who a).2) joint_force (fun a b => (joint_force a b).neg) i)
  have Q := ((isSteady_surfaces Surface.Q _ (fun _ mem => (regular _ mem).isSteady_Q R) i).add
    (isSteady_pairSum (fun a b => (moments a b).1) (fun a b => (moments a b).2) i)).add
      (isSteady_jointSum (fun a => (who a).2) (fun a b => (joint_moments a b).1)
        (fun a b => (joint_moments a b).2) i)
  have load := ((isSteady_surfaces Surface.load _
    (fun _ mem => (regular _ mem).isSteady_load R) i).add
      (isSteady_pairSum (fun a b => (loads a b).1) (fun a b => (loads a b).2) i)).add
        (isSteady_jointSum (fun a => (who a).2) (fun a b => (joint_loads a b).1)
          (fun a b => (joint_loads a b).2) i)
  refine ⟨(place F).add (.of_coordinate (fun _ within => (norm_fst_le _).trans within.2)
      fun _ _ => (le_max_left _ _).trans (le_max_right _ _)),
    (place Q).add (.of_coordinate
      (fun _ within => ((norm_fst_le _).trans (norm_snd_le _)).trans within.2)
      fun _ _ => ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    (IsSteady.const 0).max ((place load).add (.of_coordinate
      (fun _ within => ((norm_snd_le _).trans (norm_snd_le _)).trans within.2)
      fun _ _ => ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))),
    place (isSteady_surfaces Surface.pressing _
      (fun _ mem => (regular _ mem).isSteady_pressing R) i)⟩

/-- **A load presses and never pulls.** -/
theorem load_on_nonneg (who : ι → S × Tips) (x : ι → RodPlace ℝ³) (i : ι) (pull : Pull) :
    0 ≤ (contacts.on who x i pull).load :=
  le_max_left _ _

/-- **Surfaces press and never pull.** -/
theorem pressing_on_nonneg (presses : contacts.Presses) (who : ι → S × Tips)
    (x : ι → RodPlace ℝ³) (i : ι) (pull : Pull) :
    0 ≤ (contacts.on who x i pull).pressing := by
  refine List.sum_nonneg fun a a_mem => ?_
  obtain ⟨surface, mem, rfl⟩ := List.mem_map.mp a_mem
  exact (presses surface mem).pressing_nonneg _

/-- **The force on a cell is bounded** by how far out it lies and by how many cells there are, and
by how hard its links pull. -/
theorem exists_norm_F_le [Finite S] (thin_pos : 0 < thin)
    (regular : contacts.IsRegular thin thick) :
    ∃ A, 0 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (who : ι → S × Tips) (R : ℝ),
      ∀ x ∈ coloniesWithin ι thin thick R, ∀ i pull,
        ‖(contacts.on who x i pull).F‖ ≤ A * (1 + R + Fintype.card ι) + ‖pull.1‖ := by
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
    2 * ((contacts.pair a b).k * (2 * |thick|) + (contacts.pair a b).hold) +
      (contacts.joint a b).strength
  have most_nonneg (a b : S) : 0 ≤ most a b := by
    have := (contacts.pair a b).k_nonneg
    have := (contacts.pair a b).hold_nonneg
    have := (contacts.joint a b).strength_nonneg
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
      (norm_add_le_of_le (each _) (each _)).trans <| by
        linarith [(contacts.joint a b).strength_nonneg]
    exact both.trans (most_le a b)
  have joint_le (a b : S) (q : RodPlace ℝ³ × RodPlace ℝ³) :
      ‖(contacts.joint a b).force q‖ ≤ P := by
    refine ((contacts.joint a b).norm_force_le q).trans (le_trans ?_ (most_le a b))
    have := (contacts.pair a b).k_nonneg
    have := (contacts.pair a b).hold_nonneg
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨A + 3 * P, by positivity, fun {ι} _ _ who R x within i pull => ?_⟩
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within i).1
  have others : ‖pairSum (fun a b q => -(contacts.pair (who a).1 (who b).1).force q)
      (fun a b q => (contacts.pair (who a).1 (who b).1).force q) x i‖ ≤ Fintype.card ι * P :=
    norm_pairSum_le P_nonneg (fun a b q mem => (norm_neg _).trans_le (force_le R _ _ q mem))
      (fun a b q mem => force_le R _ _ q mem) within i
  have joints : ‖jointSum (fun a => (who a).2)
      (fun a b q => (contacts.joint (who a).1 (who b).1).force q)
      (fun a b q => -(contacts.joint (who a).1 (who b).1).force q) x i‖ ≤
        Fintype.card ι * (2 * P) :=
    norm_jointSum_le _ P_nonneg (fun a b q _ => joint_le _ _ q)
      (fun a b q _ => (norm_neg _).trans_le (joint_le _ _ q)) within i
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le_of_le (norm_add_le_of_le (A_le R _ (within i)) others) joints).trans ?_
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith [mul_nonneg A_nonneg this, mul_nonneg P_nonneg R_nonneg]

/-- **The load on a cell is bounded** in a region, by how many cells there are and by how hard its
links press on it. -/
theorem exists_load_le [Finite S] (thin_pos : 0 < thin) (regular : contacts.IsRegular thin thick)
    (R : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (who : ι → S × Tips),
      ∀ x ∈ coloniesWithin ι thin thick R, ∀ i pull,
        (contacts.on who x i pull).load ≤ A * (1 + Fintype.card ι) + |pull.2.2| := by
  have walls : ∃ A, 0 ≤ A ∧ ∀ x ∈ rodsWithin ℝ³ thin thick R,
      ‖(contacts.surfaces.map fun surface => surface.load x).sum‖ ≤ A := by
    unfold IsRegular at regular
    generalize contacts.surfaces = surfaces at regular
    induction surfaces with
    | nil => exact ⟨0, le_rfl, fun x _ => by simp⟩
    | cons surface surfaces step =>
      obtain ⟨A, A_le⟩ := ((regular surface List.mem_cons_self).isSteady_load R).bounded
      obtain ⟨B, B_nonneg, B_le⟩ := step fun other mem => regular other (List.mem_cons_of_mem _ mem)
      refine ⟨|A| + B, by positivity, fun x within => ?_⟩
      rw [List.map_cons, List.sum_cons]
      exact norm_add_le_of_le ((A_le x within).trans (le_abs_self A)) (B_le x within)
  obtain ⟨A, A_nonneg, A_le⟩ := walls
  have pairs := fun a b => (contacts.pair a b).isSteady_load (E := ℝ³) (thick := thick) (R := R)
    thin_pos
  have joints := fun a b => (contacts.joint a b).isSteady_load (E := ℝ³) (thick := thick) (R := R)
    thin_pos
  choose B B_le using fun a b => (pairs a b).1.bounded
  choose C C_le using fun a b => (pairs a b).2.bounded
  choose D D_le using fun a b => (joints a b).1.bounded
  choose E E_le using fun a b => (joints a b).2.bounded
  have := Fintype.ofFinite S
  let most (a b : S) : ℝ := |B a b| + |C a b| + |D a b| + |E a b|
  have most_nonneg (a b : S) : 0 ≤ most a b := by positivity
  let P := ∑ a, ∑ b, most a b
  have P_nonneg : 0 ≤ P := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => most_nonneg a b
  have most_le (a b : S) : most a b ≤ P :=
    (Finset.single_le_sum (fun b _ => most_nonneg a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, most a b)
        (fun a _ => Finset.sum_nonneg fun b _ => most_nonneg a b) (Finset.mem_univ a))
  have parts (a b : S) : B a b ≤ P ∧ C a b ≤ P ∧ D a b ≤ P ∧ E a b ≤ P := by
    have := most_le a b
    have := le_abs_self (B a b)
    have := le_abs_self (C a b)
    have := le_abs_self (D a b)
    have := le_abs_self (E a b)
    have := abs_nonneg (B a b)
    have := abs_nonneg (C a b)
    have := abs_nonneg (D a b)
    have := abs_nonneg (E a b)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨A + 3 * P, by positivity, fun {ι} _ _ who x within i pull => ?_⟩
  have others := norm_pairSum_le P_nonneg
    (first := fun a b => (contacts.pair (who a).1 (who b).1).firstLoad)
    (second := fun a b => (contacts.pair (who a).1 (who b).1).secondLoad)
    (fun a b q mem => (B_le _ _ q mem).trans (parts _ _).1)
    (fun a b q mem => (C_le _ _ q mem).trans (parts _ _).2.1) within i
  have held := norm_jointSum_le (fun a => (who a).2) P_nonneg
    (first := fun a b => (contacts.joint (who a).1 (who b).1).firstLoad)
    (second := fun a b => (contacts.joint (who a).1 (who b).1).secondLoad)
    (fun a b q mem => (D_le _ _ q mem).trans (parts _ _).2.2.1)
    (fun a b q mem => (E_le _ _ q mem).trans (parts _ _).2.2.2) within i
  have cells : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine max_le (by positivity) ((le_abs_self _).trans ((abs_add_le _ _).trans
    (add_le_add_left ((norm_add_le_of_le (norm_add_le_of_le (A_le _ (within i)) others)
      held).trans ?_) _)))
  nlinarith [mul_nonneg A_nonneg cells]

/-! ### Nothing that pushes -/

/-- **Nothing pushes**: no surface, and laws between cells with no stiffness. -/
def none : Contacts S where
  surfaces := []
  pair _ _ := ⟨0, 1, 0, 1, le_rfl, le_rfl, by norm_num, one_pos⟩
  joint _ _ := ⟨0, 1, le_rfl, zero_le_one⟩

/-- Then nothing is done to any cell that no link holds. -/
theorem on_none (who : ι → S × Tips) (x : ι → RodPlace ℝ³) (i : ι) :
    none.on who x i 0 = ⟨0, 0, 0, 0⟩ := by
  have unmoved (a b : S) (q : RodPlace ℝ³ × RodPlace ℝ³) (side : ℝ) :
      (none.pair a b).pushForce q side = 0 ∧ (none.pair a b).pullForce q side = 0 := by
    constructor
    · simp [none, PairLaw.pushForce, PairLaw.push]
    · rw [PairLaw.pullForce, PairLaw.draw, PairLaw.pull_of_hold _ rfl, zero_mul, zero_smul,
        smul_zero]
  have still (a b : S) (q : RodPlace ℝ³ × RodPlace ℝ³) (side : ℝ) :
      (none.pair a b).contactForce q side = 0 := by
    rw [PairLaw.contactForce, (unmoved a b q side).1, (unmoved a b q side).2, sub_zero]
  have slack (a b : S) (q : RodPlace ℝ³ × RodPlace ℝ³) : (none.joint a b).force q = 0 := by
    simp [none, JointLaw.force, heldInBall]
  ext1 <;> simp [on, pairSum, jointSum, slack, JointLaw.firstMoment, JointLaw.secondMoment,
    JointLaw.firstLoad, JointLaw.secondLoad, PairLaw.force, PairLaw.firstMoment,
    PairLaw.secondMoment,
    PairLaw.firstLoad, PairLaw.secondLoad, PairLaw.firstContactLoad, PairLaw.secondContactLoad,
    still, unmoved] <;> simp [none]

/-! ### Joints that let go -/

section Past

variable {who : ι → S × Tips} {x : ι → RodPlace ℝ³} {i : ι}

omit [LinearOrder ι] in
/-- **How far the joint at the upper tip of a cell is past its strength**: its tension less the most
that it carries, and less than nothing for a tip that is free. -/
noncomputable def past (contacts : Contacts S) (who : ι → S × Tips) (x : ι → RodPlace ℝ³) (i : ι) :
    ℝ :=
  Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j =>
    if (who i).2.Joins (who j).2 then
      (contacts.joint (who i).1 (who j).1).tension (x i, x j) -
        (contacts.joint (who i).1 (who j).1).strength
    else -1

omit [LinearOrder ι] in
/-- **A joint that is past its strength holds two cells.** -/
theorem exists_of_past (past : 0 ≤ contacts.past who x i) : ∃ j, (who i).2.Joins (who j).2 := by
  obtain ⟨j, _, most⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩ fun j =>
    if (who i).2.Joins (who j).2 then
      (contacts.joint (who i).1 (who j).1).tension (x i, x j) -
        (contacts.joint (who i).1 (who j).1).strength
    else -1
  refine ⟨j, by_contra fun free => ?_⟩
  rw [Contacts.past, most, ite_eq_right free] at past
  norm_num at past

omit [LinearOrder ι] in
/-- So the tip of its cell is not free. -/
theorem upper_isSome_of_past (past : 0 ≤ contacts.past who x i) : (who i).2.upper.isSome :=
  (exists_of_past past).elim fun _ joins => joins.1

omit [LinearOrder ι] in
/-- **How far a joint is past its strength varies continuously** with the places of the cells. -/
theorem continuous_past (contacts : Contacts S) (who : ι → S × Tips) (i : ι) :
    Continuous fun x => contacts.past who x i := by
  unfold past
  refine Continuous.finset_sup'_apply _ fun j _ => ?_
  split_ifs
  · refine .sub ?_ continuous_const
    unfold JointLaw.tension JointLaw.gap JointLaw.tipReach rodPoint
    fun_prop
  · exact continuous_const

end Past

/-! ### Poles that touch -/

section Touch

/-- **How near a pole of a cell is to the nearest surface**, for the distance `ρ` that links reach
over: one where it touches, and zero where every surface is at least `ρ` away. -/
noncomputable def touch (contacts : Contacts S) (ρ : ℝ) (x : RodPlace ℝ³) (up : Bool) : ℝ :=
  (contacts.surfaces.map fun surface => nearnessAcross ρ (surface.gap x up)).foldr max 0

/-- It is between zero and one. -/
theorem touch_mem (contacts : Contacts S) (ρ : ℝ) (x : RodPlace ℝ³) (up : Bool) :
    contacts.touch ρ x up ∈ Set.Icc 0 1 := by
  unfold touch
  induction contacts.surfaces with
  | nil => simp
  | cons surface surfaces step =>
    exact ⟨le_max_of_le_right step.1,
      max_le (max_le (min_le_left _ _) zero_le_one) step.2⟩

/-- **It has no jump** as the cell moves. -/
theorem isSteady_touch (regular : contacts.IsRegular thin thick) (ρ R : ℝ) (up : Bool) :
    IsSteady (rodsWithin ℝ³ thin thick R) fun x => contacts.touch ρ x up := by
  unfold touch
  unfold IsRegular at regular
  generalize contacts.surfaces = surfaces at regular
  induction surfaces with
  | nil => exact .const 0
  | cons surface surfaces step =>
    refine .max ?_ (step fun other mem => regular other (List.mem_cons_of_mem _ mem))
    unfold nearnessAcross
    simp only [div_eq_mul_inv]
    exact ((IsSteady.const 1).min ((IsSteady.const 1).sub
      (((regular surface List.mem_cons_self).isSteady_gap R up).mul (.const _)))).max (.const 0)

end Touch

/-! ### The law -/

/-- **The place of a rod**, of its center, its axis, its length, and its radius. -/
def _root_.MicroSimulator.Rod.place (rod : Rod) : RodPlace ℝ³ :=
  (rod.x, rod.p, rod.l, rod.r)

/-- **The law of these contacts**: what is done to each cell is the sum over all that push and pull,
for the kind and the joints of a cell, and for the pull of its links, which its mark gives. -/
noncomputable def law (contacts : Contacts S) (presses : contacts.Presses) {M : Type*}
    (who : M → S × Tips) (pull : M → RodPlace ℝ³ → Pull) : ContactLaw M where
  Exerts rod mark g := ∀ i, g i = contacts.on (fun i => who (mark i)) (fun i => (rod i).place) i
    (pull (mark i) (rod i).place)
  load_nonneg exerts i := by
    rw [exerts i]
    exact load_on_nonneg _ _ i _
  pressing_nonneg exerts i := by
    rw [exerts i]
    exact pressing_on_nonneg presses _ _ i _

end Contacts

end MicroSimulator
