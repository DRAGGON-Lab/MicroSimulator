module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike /- Lipschitz from a derivative -/
public import MicroSimulator.Foundations.Calculus /- ℝ³ -/

/-!
# Functions that are locally Lipschitz

A system of equations has one solution when its rates are locally Lipschitz: near each point they
change by at most a multiple of what their argument changes by. What is made of such functions by
sums, by products, and by any smooth function is one again. A product may be of numbers, of a linear
map and a vector, or of two linear maps, `LocallyLipschitz.bilinear`.
-/

@[expose] public section

open Topology

variable {X E F G : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A smooth function of a locally Lipschitz value** is locally Lipschitz. -/
theorem LocallyLipschitz.contDiffAt_comp {φ : E → F} {f : X → E} (hf : LocallyLipschitz f)
    (smooth : ∀ x, ContDiffAt ℝ 1 φ (f x)) : LocallyLipschitz fun x => φ (f x) := by
  intro x
  obtain ⟨K, s, s_mem, on_s⟩ := (smooth x).exists_lipschitzOnWith
  obtain ⟨L, t, t_mem, on_t⟩ := hf x
  exact ⟨K * L, t ∩ f ⁻¹' s,
    Filter.inter_mem t_mem (hf.continuous.continuousAt.preimage_mem_nhds s_mem),
    on_s.comp (on_t.mono Set.inter_subset_left) fun _ mem => mem.2⟩

/-- What changes near each point by no more than a multiple of what another changes by. -/
theorem LocallyLipschitz.of_dist_le_near {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : X → Z} (hg : LocallyLipschitz g)
    (le : ∀ x₀, ∃ C : ℝ, ∃ t ∈ 𝓝 x₀, ∀ x ∈ t, ∀ y ∈ t, dist (f x) (f y) ≤ C * dist (g x) (g y)) :
    LocallyLipschitz f := by
  intro x
  obtain ⟨K, t, t_mem, near⟩ := hg x
  obtain ⟨C, t', t'_mem, le⟩ := le x
  refine ⟨C.toNNReal * K, t ∩ t', Filter.inter_mem t_mem t'_mem, fun a a_mem b b_mem => ?_⟩
  calc edist (f a) (f b) ≤ C.toNNReal * edist (g a) (g b) := by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal, ← ENNReal.ofReal_mul' dist_nonneg]
        exact ENNReal.ofReal_le_ofReal (le a a_mem.2 b b_mem.2)
    _ ≤ C.toNNReal * (K * edist a b) := by
        gcongr
        exact near a_mem.1 b_mem.1
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

/-- What changes everywhere by no more than that. -/
theorem LocallyLipschitz.of_dist_le {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : X → Z} (hg : LocallyLipschitz g) {C : ℝ}
    (le : ∀ x y, dist (f x) (f y) ≤ C * dist (g x) (g y)) : LocallyLipschitz f :=
  hg.of_dist_le_near fun _ => ⟨C, _, Filter.univ_mem, fun x _ y _ => le x y⟩

/-- **A product of two** is locally Lipschitz, for any product that is linear in each and bounded
by them. -/
theorem LocallyLipschitz.bilinear (B : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun x => B (f x) (g x) :=
  (hf.prodMk hg).contDiffAt_comp (φ := fun p : E × F => B p.1 p.2)
    fun _ => B.isBoundedBilinearMap.contDiff.contDiffAt

/-- A linear map of one. -/
theorem LocallyLipschitz.linear (L : E →L[ℝ] F) {f : X → E} (hf : LocallyLipschitz f) :
    LocallyLipschitz fun x => L (f x) :=
  L.lipschitzWith.locallyLipschitz.comp hf

/-- One linear map after another, where both vary. -/
theorem LocallyLipschitz.clm_comp {T : X → F →L[ℝ] G} {S : X → E →L[ℝ] F}
    (hT : LocallyLipschitz T) (hS : LocallyLipschitz S) :
    LocallyLipschitz fun x => (T x).comp (S x) :=
  .bilinear (.compL ℝ E F G) hT hS

/-- What a linear map makes of a vector, where both vary. -/
theorem LocallyLipschitz.clm_apply {T : X → E →L[ℝ] F} {f : X → E} (hT : LocallyLipschitz T)
    (hf : LocallyLipschitz f) : LocallyLipschitz fun x => T x (f x) :=
  .bilinear (.id ℝ (E →L[ℝ] F)) hT hf

/-- A multiple of a vector, where both vary. -/
theorem LocallyLipschitz.smul_vector {a : X → ℝ} {f : X → E} (ha : LocallyLipschitz a)
    (hf : LocallyLipschitz f) : LocallyLipschitz fun x => a x • f x :=
  .bilinear (.lsmul ℝ ℝ) ha hf

omit [NormedSpace ℝ E] in
/-- A finite sum. -/
theorem LocallyLipschitz.finset_sum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) : LocallyLipschitz fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (α := X) (0 : E)
  | insert i s new step =>
    simp only [Finset.sum_insert new]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (step fun j j_mem => hf j (Finset.mem_insert_of_mem j_mem))

namespace MicroSimulator

/-- Several functions at once. -/
theorem locallyLipschitz_pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, PseudoEMetricSpace (F i)] {f : X → ∀ i, F i}
    (hf : ∀ i, LocallyLipschitz fun x => f x i) : LocallyLipschitz f := by
  intro x
  choose K t t_mem near using fun i => hf i x
  refine ⟨Finset.univ.sup K, ⋂ i, t i, Filter.iInter_mem.mpr t_mem, fun y y_mem z z_mem => ?_⟩
  refine edist_pi_le_iff.mpr fun i =>
    (near i (Set.mem_iInter.mp y_mem i) (Set.mem_iInter.mp z_mem i)).trans ?_
  gcongr
  exact Finset.le_sup (Finset.mem_univ i)

/-- The product of two. -/
theorem locallyLipschitz_mul {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun x => f x * g x :=
  hf.smul_vector hg

/-- What is not negative of one. -/
theorem locallyLipschitz_max_zero {f : X → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz fun x => max (f x) 0 :=
  hf.max_const 0

/-- One coordinate of a vector. -/
theorem locallyLipschitz_coordinate {f : X → ℝ³} (hf : LocallyLipschitz f) (j : Fin 3) :
    LocallyLipschitz fun x => f x j :=
  hf.linear (EuclideanSpace.proj j)

/-- A vector of its coordinates. -/
theorem locallyLipschitz_toLp {f : X → Fin 3 → ℝ} (hf : ∀ j, LocallyLipschitz fun x => f x j) :
    LocallyLipschitz fun x => (WithLp.toLp 2 (f x) : ℝ³) :=
  (PiLp.lipschitzWith_toLp 2 fun _ : Fin 3 => ℝ).locallyLipschitz.comp (locallyLipschitz_pi hf)

end MicroSimulator
