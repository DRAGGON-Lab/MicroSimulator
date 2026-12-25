module

public import Mathlib.Analysis.InnerProductSpace.Basic /- inner product -/

/-!
# Quantities that are bounded and vary no faster than their argument

A system of equations has one solution when its rates vary no faster than a multiple of the change
of the state. The rates of a mechanical model are built from places and axes by sums, products,
inner products, and the larger or smaller of two numbers. A product is so bounded only where its
factors are bounded, so the two properties are carried together: a quantity is *steady* on a set of
states when it is bounded there and changes by at most a multiple of the distance between two
states.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] {S : Set X}

/-- **A steady quantity** is bounded on a set of states and changes by at most a multiple of the
distance between two of them. -/
structure IsSteady (S : Set X) (f : X → E) : Prop where
  /-- the quantity is bounded -/
  bounded : ∃ B, ∀ x ∈ S, ‖f x‖ ≤ B
  /-- the quantity varies no faster than a multiple of the state -/
  lipschitz : ∃ K, ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ K * dist x y

namespace IsSteady

variable {f g : X → E} {a b : X → ℝ}

/-- A quantity that changes by at most what a steady one does, up to a factor, and is bounded. -/
theorem of_le (bounded : ∃ B, ∀ x ∈ S, ‖f x‖ ≤ B) {F : Type*} [NormedAddCommGroup F] {h : X → F}
    (steady : IsSteady S h) {C : ℝ} (C_nonneg : 0 ≤ C)
    (le : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖h x - h y‖) : IsSteady S f := by
  obtain ⟨K, K_le⟩ := steady.lipschitz
  refine ⟨bounded, C * K, fun x x_mem y y_mem => (le x x_mem y y_mem).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (K_le x x_mem y y_mem) C_nonneg

/-- A constant is steady. -/
theorem const (c : E) : IsSteady S fun _ => c :=
  ⟨⟨‖c‖, fun _ _ => le_rfl⟩, 0, fun _ _ _ _ => by simp⟩

/-- The sum of steady quantities is steady. -/
theorem add (steady_f : IsSteady S f) (steady_g : IsSteady S g) :
    IsSteady S fun x => f x + g x := by
  obtain ⟨⟨B, B_le⟩, K, K_le⟩ := steady_f
  obtain ⟨⟨C, C_le⟩, L, L_le⟩ := steady_g
  refine ⟨⟨B + C, fun x x_mem => norm_add_le_of_le (B_le x x_mem) (C_le x x_mem)⟩, K + L,
    fun x x_mem y y_mem => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact norm_add_le_of_le (K_le x x_mem y y_mem) (L_le x x_mem y y_mem)

/-- The opposite of a steady quantity is steady. -/
theorem neg (steady : IsSteady S f) : IsSteady S fun x => -f x := by
  obtain ⟨⟨B, B_le⟩, K, K_le⟩ := steady
  exact ⟨⟨B, fun x x_mem => (norm_neg _).trans_le (B_le x x_mem)⟩, K, fun x x_mem y y_mem => by
    rw [neg_sub_neg, norm_sub_rev]
    exact K_le x x_mem y y_mem⟩

/-- The difference of steady quantities is steady. -/
theorem sub (steady_f : IsSteady S f) (steady_g : IsSteady S g) :
    IsSteady S fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using steady_f.add steady_g.neg

/-- A product that is bounded by the product of the sizes of its factors is steady with them. -/
theorem bilinear {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] {h : X → F}
    (product : E → F → G) (sub_left : ∀ u v w, product (u - v) w = product u w - product v w)
    (sub_right : ∀ u v w, product u (v - w) = product u v - product u w)
    (le : ∀ u v, ‖product u v‖ ≤ ‖u‖ * ‖v‖) (steady_f : IsSteady S f) (steady_h : IsSteady S h) :
    IsSteady S fun x => product (f x) (h x) := by
  obtain ⟨⟨B, B_le⟩, K, K_le⟩ := steady_f
  obtain ⟨⟨C, C_le⟩, L, L_le⟩ := steady_h
  refine ⟨⟨B * C, fun x x_mem => (le _ _).trans ?_⟩, K * C + B * L, fun x x_mem y y_mem => ?_⟩
  · exact mul_le_mul (B_le x x_mem) (C_le x x_mem) (norm_nonneg _)
      ((norm_nonneg _).trans (B_le x x_mem))
  · have split : product (f x) (h x) - product (f y) (h y) =
        product (f x - f y) (h x) + product (f y) (h x - h y) := by
      rw [sub_left, sub_right]
      abel
    have first := mul_le_mul (K_le x x_mem y y_mem) (C_le x x_mem) (norm_nonneg _)
      ((norm_nonneg _).trans (K_le x x_mem y y_mem))
    have second := mul_le_mul (B_le y y_mem) (L_le x x_mem y y_mem) (norm_nonneg _)
      ((norm_nonneg _).trans (B_le y y_mem))
    rw [split]
    calc _ ≤ K * dist x y * C + B * (L * dist x y) :=
          norm_add_le_of_le ((le _ _).trans first) ((le _ _).trans second)
      _ = _ := by ring

/-- A steady multiple of a steady vector is steady. -/
theorem smul [NormedSpace ℝ E] (steady_a : IsSteady S a) (steady_f : IsSteady S f) :
    IsSteady S fun x => a x • f x :=
  bilinear (fun (r : ℝ) (v : E) => r • v) (fun _ _ _ => sub_smul _ _ _)
    (fun _ _ _ => smul_sub _ _ _) (fun _ _ => (norm_smul _ _).le) steady_a steady_f

/-- The product of steady numbers is steady. -/
theorem mul (steady_a : IsSteady S a) (steady_b : IsSteady S b) : IsSteady S fun x => a x * b x :=
  steady_a.smul steady_b

/-- The inner product of steady vectors is steady. -/
theorem inner [InnerProductSpace ℝ E] (steady_f : IsSteady S f) (steady_g : IsSteady S g) :
    IsSteady S fun x => ⟪f x, g x⟫ :=
  bilinear (fun u v : E => ⟪u, v⟫) (fun _ _ _ => inner_sub_left _ _ _)
    (fun _ _ _ => inner_sub_right _ _ _) norm_inner_le_norm steady_f steady_g

/-- The length of a steady vector is steady. -/
theorem norm (steady : IsSteady S f) : IsSteady S fun x => ‖f x‖ :=
  of_le (by simpa only [norm_norm] using steady.bounded) steady zero_le_one
    fun x _ y _ => by simpa using abs_norm_sub_norm_le (f x) (f y)

/-- The larger of two steady numbers is steady. -/
theorem max (steady_a : IsSteady S a) (steady_b : IsSteady S b) :
    IsSteady S fun x => max (a x) (b x) := by
  have half : (fun x => Max.max (a x) (b x)) =
      fun x => (1 / 2 : ℝ) * (a x + b x + ‖a x - b x‖) := by
    funext x
    rw [Real.norm_eq_abs]
    rcases le_total (a x) (b x) with le | le
    · rw [max_eq_right le, abs_of_nonpos (sub_nonpos.mpr le)]
      ring
    · rw [max_eq_left le, abs_of_nonneg (sub_nonneg.mpr le)]
      ring
  rw [half]
  exact (const _).mul ((steady_a.add steady_b).add (steady_a.sub steady_b).norm)

/-- The smaller of two steady numbers is steady. -/
theorem min (steady_a : IsSteady S a) (steady_b : IsSteady S b) :
    IsSteady S fun x => min (a x) (b x) := by
  simpa only [max_neg_neg, neg_neg] using (steady_a.neg.max steady_b.neg).neg

/-- A finite sum of steady quantities is steady. -/
theorem sum {ι : Type*} {f : ι → X → E} (s : Finset ι) (steady : ∀ i ∈ s, IsSteady S (f i)) :
    IsSteady S fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSteady.const (S := S) (0 : E)
  | insert i s new step =>
    simp only [Finset.sum_insert new]
    exact (steady i (Finset.mem_insert_self _ _)).add
      (step fun j j_mem => steady j (Finset.mem_insert_of_mem j_mem))

/-- What is steady stays so where its argument is read off a larger space by a map that moves no
point farther. -/
theorem along {Y : Type*} [PseudoMetricSpace Y] {S' : Set Y} {g : Y → X} (steady : IsSteady S f)
    (maps : Set.MapsTo g S' S) (le : ∀ y z, dist (g y) (g z) ≤ dist y z) :
    IsSteady S' fun y => f (g y) := by
  obtain ⟨⟨B, B_le⟩, K, K_le⟩ := steady
  refine ⟨⟨B, fun y y_mem => B_le _ (maps y_mem)⟩, |K|, fun y y_mem z z_mem => ?_⟩
  exact (K_le _ (maps y_mem) _ (maps z_mem)).trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
    dist_nonneg).trans (mul_le_mul_of_nonneg_left (le y z) (abs_nonneg K)))

/-- The inverse of a steady number that stays above a positive one is steady. -/
theorem inv (steady : IsSteady S a) {δ : ℝ} (δ_pos : 0 < δ) (above : ∀ x ∈ S, δ ≤ a x) :
    IsSteady S fun x => (a x)⁻¹ := by
  have positive : ∀ x ∈ S, 0 < a x := fun x x_mem => δ_pos.trans_le (above x x_mem)
  refine of_le ⟨δ⁻¹, fun x x_mem => ?_⟩ steady (C := (δ * δ)⁻¹) (by positivity)
    fun x x_mem y y_mem => ?_
  · rw [norm_inv, Real.norm_of_nonneg (positive x x_mem).le]
    exact inv_anti₀ δ_pos (above x x_mem)
  · rw [inv_sub_inv (positive x x_mem).ne' (positive y y_mem).ne', norm_div, norm_sub_rev,
      norm_mul, Real.norm_of_nonneg (positive x x_mem).le,
      Real.norm_of_nonneg (positive y y_mem).le, div_eq_inv_mul]
    have := mul_le_mul (above x x_mem) (above y y_mem) δ_pos.le (positive x x_mem).le
    gcongr

/-- A quantity that is steady on every ball, taken at a steady place, is steady. -/
theorem comp {F : Type*} [NormedAddCommGroup F] {push : E → F}
    (steady_push : ∀ R, IsSteady {p : E | ‖p‖ ≤ R} push) (steady : IsSteady S f) :
    IsSteady S fun x => push (f x) := by
  obtain ⟨R, R_le⟩ := steady.bounded
  obtain ⟨⟨B, B_le⟩, K, K_le⟩ := steady_push R
  refine of_le ⟨B, fun x x_mem => B_le _ (R_le x x_mem)⟩ steady (abs_nonneg K)
    fun x x_mem y y_mem => ?_
  refine (K_le _ (R_le x x_mem) _ (R_le y y_mem)).trans ?_
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)

/-- A place within a ball is steady. -/
theorem place (R : ℝ) : IsSteady {p : E | ‖p‖ ≤ R} fun p => p :=
  ⟨⟨R, fun _ within => within⟩, 1, fun p _ q _ => by rw [one_mul, dist_eq_norm]⟩

end IsSteady

/-- **What is steady on every set of a family is locally Lipschitz** along a change that stays in
one of them nearby. -/
theorem IsSteady.locallyLipschitz {X Y F : Type*} [PseudoEMetricSpace X] [PseudoMetricSpace Y]
    [NormedAddCommGroup F] {S : ℝ → Set Y} {f : Y → F} (steady : ∀ R, IsSteady (S R) f) {h : X → Y}
    (hh : LocallyLipschitz h) (within : ∀ x, ∃ R, ∀ᶠ y in nhds x, h y ∈ S R) :
    LocallyLipschitz fun x => f (h x) := by
  intro x
  obtain ⟨R, inside⟩ := within x
  obtain ⟨K, K_le⟩ := (steady R).lipschitz
  obtain ⟨L, t, t_mem, near⟩ := hh x
  refine ⟨K.toNNReal * L, _, Filter.inter_mem t_mem inside, ?_⟩
  refine LipschitzOnWith.comp (t := S R) (g := f) ?_ (near.mono Set.inter_subset_left)
    fun y y_mem => y_mem.2
  refine LipschitzOnWith.of_dist_le_mul fun a a_mem b b_mem => ?_
  rw [dist_eq_norm]
  exact (K_le a a_mem b b_mem).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg)

end MicroSimulator
