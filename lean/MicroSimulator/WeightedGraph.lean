module

public import Mathlib.Algebra.Order.Star.Real /- the order of ℝ, for positive matrices -/
public import Mathlib.LinearAlgebra.Matrix.PosDef /- Matrix.PosDef -/

/-!
# The Laplacian of a weighted graph

Two parts of the flow solver share one kind of matrix. Viscosity joins each face to the faces
beside it, and in shallow flow a conductance joins each column of fluid to its neighbors. Either
way a symmetric weight `w_ij ≥ 0` joins two vertices of a graph, and each vertex gives up
`w_ij (x_i - x_j)` to each other. What a vertex gives up in total is the graph's *Laplacian* `L`
applied to `x`,

  `(L x)_i = Σ_j w_ij (x_i - x_j)`.

The Laplacian is symmetric and its energy is a sum of squares, one for each joined pair,

  `x · L x = ½ Σ_i Σ_j w_ij (x_i - x_j)²`,

so the energy vanishes exactly when `x` takes the same value at any two joined vertices. `L` alone
therefore never fixes a solution: a uniform `x` costs nothing. Adding a coefficient `e_i ≥ 0` at
each vertex, which pulls its value toward zero, fixes it as soon as every vertex is joined through
the graph to one where `e` is positive. Then `L + diag(e)` is positive definite, `posDef`, and its
linear system has exactly one solution.
-/

@[expose] public section

open Matrix Relation

namespace MicroSimulator.WeightedGraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Laplacian** of the weights `w`: the total weight of each vertex on the diagonal, less the
weights. -/
def laplacian {K : Type*} [AddCommGroup K] (w : ι → ι → K) : Matrix ι ι K :=
  diagonal (fun i => ∑ j, w i j) - of w

/-- **The Laplacian applied to a field** is what each vertex gives up, `Σ_j w_ij (x_i - x_j)`. -/
theorem laplacian_mulVec {K : Type*} [CommRing K] (w : ι → ι → K) (x : ι → K) (i : ι) :
    (laplacian w *ᵥ x) i = ∑ j, w i j * (x i - x j) := by
  rw [laplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp [mulVec, dotProduct, mul_sub, Finset.sum_mul]

variable {w : ι → ι → ℝ} {e x : ι → ℝ}

/-- **The energy of the Laplacian** is a sum of squares, `x · L x = ½ Σ_i Σ_j w_ij (x_i - x_j)²`. -/
theorem dotProduct_laplacian (symm : ∀ i j, w i j = w j i) (x : ι → ℝ) :
    x ⬝ᵥ laplacian w *ᵥ x = 1 / 2 * ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  have expanded : x ⬝ᵥ laplacian w *ᵥ x = ∑ i, ∑ j, x i * (w i j * (x i - x j)) := by
    simp only [dotProduct, laplacian_mulVec, Finset.mul_sum]
  have swapped : ∑ i, ∑ j, x i * (w i j * (x i - x j)) =
      ∑ i, ∑ j, x j * (w i j * (x j - x i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symm j i]
  have doubled : ∑ i, ∑ j, w i j * (x i - x j) ^ 2 =
      ∑ i, ∑ j, x i * (w i j * (x i - x j)) + ∑ i, ∑ j, x j * (w i j * (x j - x i)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [expanded, doubled, ← swapped]
  ring

/-- **The Laplacian is symmetric.** -/
theorem transpose_laplacian (symm : ∀ i j, w i j = w j i) : (laplacian w)ᵀ = laplacian w := by
  rw [laplacian, transpose_sub, diagonal_transpose]
  congr 1
  ext i j
  exact symm j i

/-- **A field of no energy is the same at two joined vertices**, however long the chain of weights
that joins them. -/
theorem eq_of_energy_eq_zero (symm : ∀ i j, w i j = w j i) (nonneg : ∀ i j, 0 ≤ w i j)
    (no_energy : x ⬝ᵥ laplacian w *ᵥ x = 0) {i k : ι}
    (joined : ReflTransGen (fun a b => 0 < w a b) i k) : x i = x k := by
  rw [dotProduct_laplacian symm] at no_energy
  have square_nonneg : ∀ i j, 0 ≤ w i j * (x i - x j) ^ 2 :=
    fun i j => mul_nonneg (nonneg i j) (sq_nonneg _)
  have across : ∀ a b, 0 < w a b → x a = x b := by
    intro a b weight
    have row := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => square_nonneg i j).mp (by linarith) a (Finset.mem_univ a)
    have square := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => square_nonneg a j).mp row b
      (Finset.mem_univ b)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp square).resolve_left weight.ne'))
  induction joined with
  | refl => rfl
  | tail _ step previous => rw [previous, across _ _ step]

/-- **The exchange of a set of vertices** with those outside it, `Σ_{i ∈ S} Σ_{j ∉ S} w_ij (x_i -
x_j)`.
-/
def exchange (w : ι → ι → ℝ) (S : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j * (x i - x j)

/-- **What a set of vertices gives up, it gives to those outside**: between two vertices of the set
the differences cancel. -/
theorem sum_laplacian_mulVec_eq_exchange (symm : ∀ i j, w i j = w j i) (S : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ S, (laplacian w *ᵥ x) i = exchange w S x := by
  have swapped : ∑ i ∈ S, ∑ j ∈ S, w i j * (x i - x j) =
      -∑ i ∈ S, ∑ j ∈ S, w i j * (x i - x j) := by
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symm j i]; ring
  have split : ∀ i, (laplacian w *ᵥ x) i =
      ∑ j ∈ S, w i j * (x i - x j) + ∑ j ∈ Sᶜ, w i j * (x i - x j) := fun i => by
    rw [laplacian_mulVec, Finset.sum_add_sum_compl]
  rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, exchange]
  linarith

/-- **What the vertices give up sums to zero.** -/
theorem sum_laplacian_mulVec (symm : ∀ i j, w i j = w j i) (x : ι → ℝ) :
    ∑ i, (laplacian w *ᵥ x) i = 0 := by
  rw [sum_laplacian_mulVec_eq_exchange symm, exchange]
  simp

/-- **A field is greatest at a source.** Where every vertex outside a set of `sources` gives up
nothing, and every vertex is joined to a source, some source holds the greatest value. -/
theorem exists_source_max (nonneg : ∀ i j, 0 ≤ w i j) {sources : Set ι} [Nonempty ι]
    (joined : ∀ i, ∃ s ∈ sources, ReflTransGen (fun a b => 0 < w a b) i s)
    (balanced : ∀ i ∉ sources, (laplacian w *ᵥ x) i = 0) : ∃ s ∈ sources, ∀ i, x i ≤ x s := by
  obtain ⟨top, greatest⟩ := Finite.exists_max x
  -- a vertex that gives up nothing and holds the greatest value shares it with its neighbors
  have spreads : ∀ a b, a ∉ sources → x a = x top → 0 < w a b → x b = x top := by
    intro a b inside at_top joins
    have balance := balanced a inside
    rw [laplacian_mulVec] at balance
    have term := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (nonneg a j) (by linarith [greatest j])).mp balance b (Finset.mem_univ b)
    linarith [(mul_eq_zero.mp term).resolve_left joins.ne']
  have reaches : ∀ k, ReflTransGen (fun a b => 0 < w a b) top k →
      x k = x top ∨ ∃ s ∈ sources, x s = x top := by
    intro k chain
    induction chain with
    | refl => exact .inl rfl
    | @tail a b _ step previous =>
      rcases previous with at_top | found
      · by_cases source : a ∈ sources
        · exact .inr ⟨a, source, at_top⟩
        · exact .inl (spreads a b source at_top step)
      · exact .inr found
  obtain ⟨s, source, chain⟩ := joined top
  rcases reaches s chain with at_top | ⟨t, source, at_top⟩
  · exact ⟨s, source, fun i => at_top ▸ greatest i⟩
  · exact ⟨t, source, fun i => at_top ▸ greatest i⟩

/-- **A field is least at a source**, under the same conditions. -/
theorem exists_source_min (nonneg : ∀ i j, 0 ≤ w i j) {sources : Set ι} [Nonempty ι]
    (joined : ∀ i, ∃ s ∈ sources, ReflTransGen (fun a b => 0 < w a b) i s)
    (balanced : ∀ i ∉ sources, (laplacian w *ᵥ x) i = 0) : ∃ s ∈ sources, ∀ i, x s ≤ x i := by
  obtain ⟨s, source, greatest⟩ := exists_source_max (x := -x) nonneg joined fun i inside => by
    rw [mulVec_neg, Pi.neg_apply, balanced i inside, neg_zero]
  exact ⟨s, source, fun i => neg_le_neg_iff.mp (greatest i)⟩

/-- **`L + diag(e)` is positive definite** where no coefficient is negative and every vertex is
joined, through the graph, to one whose coefficient is positive. -/
theorem posDef (symm : ∀ i j, w i j = w j i) (w_nonneg : ∀ i j, 0 ≤ w i j)
    (e_nonneg : ∀ i, 0 ≤ e i)
    (held : ∀ i, ∃ k, ReflTransGen (fun a b => 0 < w a b) i k ∧ 0 < e k) :
    (laplacian w + diagonal e).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add,
      transpose_laplacian symm, diagonal_transpose]
  · intro x x_ne_zero
    have split : star x ⬝ᵥ (laplacian w + diagonal e) *ᵥ x =
        x ⬝ᵥ laplacian w *ᵥ x + ∑ i, e i * x i ^ 2 := by
      rw [star_trivial, add_mulVec, dotProduct_add]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    have joined_nonneg : 0 ≤ x ⬝ᵥ laplacian w *ᵥ x := by
      rw [dotProduct_laplacian symm]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (w_nonneg i j) (sq_nonneg _))
    have held_nonneg : ∀ i ∈ Finset.univ, 0 ≤ e i * x i ^ 2 :=
      fun i _ => mul_nonneg (e_nonneg i) (sq_nonneg _)
    have held_sum_nonneg := Finset.sum_nonneg held_nonneg
    rw [split]
    by_contra not_positive
    apply x_ne_zero
    funext i
    obtain ⟨k, joined, e_pos⟩ := held i
    have term := (Finset.sum_eq_zero_iff_of_nonneg held_nonneg).mp (by linarith) k
      (Finset.mem_univ k)
    rw [eq_of_energy_eq_zero (x := x) symm w_nonneg (by linarith) joined]
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp term).resolve_left e_pos.ne')

end MicroSimulator.WeightedGraph
