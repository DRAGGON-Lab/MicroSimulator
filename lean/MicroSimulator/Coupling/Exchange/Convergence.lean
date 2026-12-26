module

public import Mathlib.Algebra.Order.Chebyshev /- sq_sum_le_card_mul_sum_sq -/
public import MicroSimulator.Transport.Scheme.Convergence /- SmoothSignal.converges -/
public import Mathlib.MeasureTheory.Integral.DominatedConvergence /- a continuous integral -/
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace /- volume in space -/

/-!
# Signals that cells release and take up converge

A cell reads the signals around it as their mean with the weight `w` of its kernel, and it releases
and takes up signals with the same weight,

  `m_k(t, x) = Σ_j w_j(t, x) (R_jk(ρ_j) - U_jk(ρ_j) c_k(t, x))`,  `ρ_jk = ∫_K w_j c_k`.

Here `R` is what the cell releases and `U` the uptake per unit of concentration, both functions of
what the cell reads. A run has the concentrations at its sites alone. A cell in it reads the sum
`Σ_i V_i W_ji c_ki` over the sites, for the volume `V_i` of the space around site `i`, and it
answers the concentrations before the step.

This module proves that such a run converges to the signals, `Exchange.converges`. The sum that a
cell reads is near the integral because the weights and the signals are continuous
(`Exchange.abs_sum_sub_integral_le`). What a cell does follows a change of the signals at a bounded
rate, because `R` and `U` are bounded and change at a bounded rate with what it reads.

The weights of a cell move with it, and what it reads may move it in turn. The cells of a run are a
companion of its signals, `IsAttended`, with an error `a` of their own that the theorem bounds along
with that of the signals. How they move is not said here. `Coupling.Colony.Convergence` takes them
to change at a rate that the places and the readings of all of them decide.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

/-- **The exchange of cells** `j` with signals `k`, by the weights of the cells and by what each
does for what it reads. -/
structure Exchange (J κ : Type*) (K : Set ℝ³) (T : ℝ) where
  /-- `w`, the weight of each cell at each time and place -/
  w : J → ℝ → ℝ³ → ℝ
  /-- `R`, what a cell releases -/
  release : J → κ → ℝ → (κ → ℝ) → ℝ
  /-- `U`, what it takes up per unit of concentration -/
  uptake : J → κ → ℝ → (κ → ℝ) → ℝ
  /-- a bound on release and uptake -/
  most : ℝ
  /-- how fast they follow what the cell reads -/
  follows : ℝ
  /-- a cell moves without jumps -/
  continuous_w : ∀ j, ContinuousOn (fun p : ℝ × ℝ³ => w j p.1 p.2) (Icc 0 T ×ˢ K)
  /-- what it releases has no jumps -/
  continuous_release : ∀ j k, Continuous fun p : ℝ × (κ → ℝ) => release j k p.1 p.2
  /-- nor has what it takes up -/
  continuous_uptake : ∀ j k, Continuous fun p : ℝ × (κ → ℝ) => uptake j k p.1 p.2
  /-- the release is bounded -/
  release_le : ∀ j k t ρ, |release j k t ρ| ≤ most
  /-- so is the uptake -/
  uptake_le : ∀ j k t ρ, |uptake j k t ρ| ≤ most
  /-- the rate of following is not negative -/
  follows_nonneg : 0 ≤ follows
  /-- release follows what the cell reads -/
  release_near : ∀ j k t ρ ρ' B, (∀ l, |ρ l - ρ' l| ≤ B) →
    |release j k t ρ - release j k t ρ'| ≤ follows * B
  /-- so does uptake -/
  uptake_near : ∀ j k t ρ ρ' B, (∀ l, |ρ l - ρ' l| ≤ B) →
    |uptake j k t ρ - uptake j k t ρ'| ≤ follows * B

namespace Exchange

variable {J κ ι σ : Type*} [Fintype J] [Fintype ι] {K : Set ℝ³} {T : ℝ}
  {u : Fin 3 → ℝ → ℝ³ → ℝ} (exchange : Exchange J κ K T)

/-- What the cells make at a place, by their weights there, what they read, and the concentration
there. -/
noncomputable def madeOf (k : κ) (t : ℝ) (weight : J → ℝ) (ρ : J → κ → ℝ) (c : ℝ) : ℝ :=
  ∑ j, weight j * (exchange.release j k t (ρ j) - exchange.uptake j k t (ρ j) * c)

/-- **What a cell reads** of the signals. -/
noncomputable def reading (c : κ → ℝ → ℝ³ → ℝ) (t : ℝ) (j : J) (k : κ) : ℝ :=
  ∫ x in K, exchange.w j t x * c k t x

/-- What the cells of a run read, for the volumes `V` around the sites and the weights `W`. -/
noncomputable def readingAt (V : ι → ℝ) (W : J → ι → ℝ) (c : κ → ι → ℝ) (j : J) (k : κ) : ℝ :=
  ∑ i, V i * W j i * c k i

/-- **What a run makes** in a step at the time `t`, for the volumes `V` around the sites and the
weights `W` of the cells there. -/
noncomputable def madeAt (V : ι → ℝ) (W : J → ι → ℝ) (t : ℝ) (c : κ → ι → ℝ) (k : κ) (i : ι) : ℝ :=
  exchange.madeOf k t (fun j => W j i) (readingAt V W c) (c k i)

/-- **The space around the sites** `x` tiles the region, with no part of it farther than `d` from
its site. -/
structure IsTiled (K : Set ℝ³) (x : ι → ℝ³) (d : ℝ) (tile : ι → Set ℝ³) : Prop where
  /-- a tile has a volume -/
  measurable : ∀ i, MeasurableSet (tile i)
  /-- each part of the region is in one tile -/
  apart : Pairwise fun i j => Disjoint (tile i) (tile j)
  /-- the tiles fill the region -/
  fills : ⋃ i, tile i = K
  /-- a tile is close about its site -/
  near : ∀ i, ∀ y ∈ tile i, dist (x i) y ≤ d

/-- **A norm bounds the sums over the sites**, for the volumes `V` around them: the integral of a
field is at most `R` times its size. -/
def Sums (norm : SiteNorm ι) (V : ι → ℝ) (R : ℝ) : Prop :=
  ∀ f : ι → ℝ, |∑ i, V i * f i| ≤ R * norm.size f

omit [Fintype J] in
/-- The largest value bounds them by the volume of the region. -/
theorem sums_largest {V : ι → ℝ} (V_nonneg : ∀ i, 0 ≤ V i) :
    Sums (.largest ι) V (∑ i, V i) := fun f => by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (V_nonneg i)]
  exact mul_le_mul_of_nonneg_left (SiteNorm.abs_le_size_largest f i) (V_nonneg i)

omit [Fintype J] in
/-- The mean square bounds them by the root of that volume. -/
theorem sums_meanSquare (v : NNReal) :
    Sums (.meanSquare ι v) (fun _ => v) √(v * Fintype.card ι) := fun f => by
  rw [SiteNorm.size_meanSquare, ← Finset.mul_sum, ← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  have square := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  rw [Finset.card_univ] at square
  have := mul_le_mul_of_nonneg_left square (sq_nonneg (v : ℝ))
  linarith

omit [Fintype J] in
/-- **A sum over the sites is near the integral** of a function that changes little over a tile. -/
theorem abs_sum_sub_integral_le {x : ι → ℝ³} {d ω : ℝ} {tile : ι → Set ℝ³}
    (tiled : IsTiled K x d tile) (compact : IsCompact K) {f : ℝ³ → ℝ}
    (continuous : ContinuousOn f K) {F : ι → ℝ} (near : ∀ i, ∀ y ∈ tile i, |F i - f y| ≤ ω) :
    |∑ i, volume.real (tile i) * F i - ∫ y in K, f y| ≤ ω * volume.real K := by
  have inside (i : ι) : tile i ⊆ K := tiled.fills ▸ subset_iUnion tile i
  have finite (i : ι) : volume (tile i) ≠ ⊤ :=
    ((measure_mono (inside i)).trans_lt compact.measure_lt_top).ne
  have integrable (i : ι) : IntegrableOn f (tile i) :=
    (continuous.integrableOn_compact compact).mono_set (inside i)
  have parts : ∫ y in K, f y = ∑ i, ∫ y in tile i, f y := by
    conv_lhs => rw [← tiled.fills]
    exact integral_iUnion_fintype tiled.measurable tiled.apart integrable
  have volumes : volume.real K = ∑ i, volume.real (tile i) := by
    conv_lhs => rw [← tiled.fills]
    exact measureReal_iUnion_fintype tiled.apart tiled.measurable finite
  rw [parts, volumes, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have constant : volume.real (tile i) * F i = ∫ _ in tile i, F i := by
    rw [setIntegral_const, smul_eq_mul]
  rw [constant, ← integral_sub (integrableOn_const (finite i)) (integrable i)]
  exact norm_setIntegral_le_of_norm_le_const (f := fun y => F i - f y) (finite i).lt_top
    fun y y_mem => near i y y_mem

omit [Fintype J] in
/-- **What a cell of a run reads** is near what the cell reads, for the weights `W` of the run,
which are within `v` of `w`, and its concentrations `c`, whose error has a size of at most `B`. -/
theorem abs_sum_sub_reading_le {x : ι → ℝ³} {d R Bw B v B₀ ω : ℝ} {tile : ι → Set ℝ³}
    {norm : SiteNorm ι} (tiled : IsTiled K x d tile)
    (sums : Sums norm (fun i => volume.real (tile i)) R) (compact : IsCompact K) {w C : ℝ³ → ℝ}
    (continuous : ContinuousOn (fun y => w y * C y) K) (R_nonneg : 0 ≤ R) (Bw_nonneg : 0 ≤ Bw)
    {W c : ι → ℝ} (W_le : ∀ i, |W i| ≤ Bw) (near : norm.size (fun i => c i - C (x i)) ≤ B)
    (weighs : ∀ i, |W i - w (x i)| ≤ v) (C_le : ∀ i, |C (x i)| ≤ B₀) (v_nonneg : 0 ≤ v)
    (moved : ∀ i, ∀ y ∈ tile i, |w (x i) * C (x i) - w y * C y| ≤ ω) :
    |∑ i, volume.real (tile i) * W i * c i - ∫ y in K, w y * C y| ≤
      R * (Bw * B) + (v * B₀ + ω) * volume.real K := by
  -- the error of the signals
  have changed : |∑ i, volume.real (tile i) * (W i * (c i - C (x i)))| ≤ R * (Bw * B) := by
    refine (sums _).trans (mul_le_mul_of_nonneg_left ?_ R_nonneg)
    refine (norm.size_le (g := fun i => c i - C (x i)) Bw_nonneg le_rfl fun i => ?_).trans ?_
    · rw [abs_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (W_le i) (abs_nonneg _)
    · rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left near Bw_nonneg
  -- the errors of the weights and of the sum
  have summed : |∑ i, volume.real (tile i) * (W i * C (x i)) - ∫ y in K, w y * C y| ≤
      (v * B₀ + ω) * volume.real K := by
    refine abs_sum_sub_integral_le tiled compact continuous fun i y y_mem => ?_
    have weighed : |(W i - w (x i)) * C (x i)| ≤ v * B₀ := by
      rw [abs_mul]
      exact mul_le_mul (weighs i) (C_le i) (abs_nonneg _) v_nonneg
    refine le_trans (le_of_eq (congrArg _ ?_))
      ((abs_add_le _ _).trans (add_le_add weighed (moved i y y_mem)))
    ring
  have split : ∑ i, volume.real (tile i) * W i * c i =
      ∑ i, volume.real (tile i) * (W i * (c i - C (x i))) +
        ∑ i, volume.real (tile i) * (W i * C (x i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [split, add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add changed summed)

omit [Fintype J] [Fintype ι] in
/-- What a cell reads has no jumps in time. -/
theorem continuousOn_reading (compact : IsCompact K) {c : κ → ℝ → ℝ³ → ℝ}
    (continuous_c : ∀ k, ContinuousOn (fun p : ℝ × ℝ³ => c k p.1 p.2) (Icc 0 T ×ˢ K))
    (j : J) (k : κ) : ContinuousOn (fun t => exchange.reading c t j k) (Icc 0 T) := by
  have both := (exchange.continuous_w j).mul (continuous_c k)
  obtain ⟨B, le⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn both
  have at_time (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      ContinuousOn (fun x => exchange.w j t x * c k t x) K :=
    both.comp (f := fun x => (t, x)) (by fun_prop) fun x x_mem => ⟨t_mem, x_mem⟩
  refine continuousOn_of_dominated (bound := fun _ => B)
    (fun t t_mem => (at_time t t_mem).aestronglyMeasurable compact.measurableSet)
    (fun t t_mem => (ae_restrict_mem compact.measurableSet).mono fun x x_mem =>
      le (t, x) ⟨t_mem, x_mem⟩)
    (integrableOn_const compact.measure_lt_top.ne) ?_
  exact (ae_restrict_mem compact.measurableSet).mono fun x x_mem =>
    both.comp (f := fun t => (t, x)) (by fun_prop) fun t t_mem => ⟨t_mem, x_mem⟩

omit [Fintype ι] in
/-- What the cells make has no jumps. -/
theorem continuousOn_madeOf (compact : IsCompact K) {c : κ → ℝ → ℝ³ → ℝ}
    (continuous_c : ∀ k, ContinuousOn (fun p : ℝ × ℝ³ => c k p.1 p.2) (Icc 0 T ×ˢ K)) (k : κ) :
    ContinuousOn (fun p : ℝ × ℝ³ => exchange.madeOf k p.1 (fun j => exchange.w j p.1 p.2)
      (exchange.reading c p.1) (c k p.1 p.2)) (Icc 0 T ×ˢ K) := by
  have reads (j : J) : ContinuousOn (fun p : ℝ × ℝ³ => (p.1, exchange.reading c p.1 j))
      (Icc 0 T ×ˢ K) :=
    continuousOn_fst.prodMk (continuousOn_pi.mpr fun l =>
      (exchange.continuousOn_reading compact continuous_c j l).comp continuousOn_fst
        fun p p_mem => p_mem.1)
  exact continuousOn_finsetSum _ fun j _ => (exchange.continuous_w j).mul
    (((exchange.continuous_release j k).comp_continuousOn (reads j)).sub
      (((exchange.continuous_uptake j k).comp_continuousOn (reads j)).mul (continuous_c k)))

omit [Fintype ι] in
/-- **What cells make changes little** with what they read and with the concentration, for weights
of at most `Bw` and a concentration of at most `B₀`. -/
theorem abs_madeOf_sub_le {k : κ} {t Bw B₀ e e' C C' : ℝ} {weight : J → ℝ} {ρ ρ' : J → κ → ℝ}
    (weight_le : ∀ j, |weight j| ≤ Bw) (C'_le : |C'| ≤ B₀) (near : |C - C'| ≤ e')
    (reads : ∀ j l, |ρ j l - ρ' j l| ≤ e) :
    |exchange.madeOf k t weight ρ C - exchange.madeOf k t weight ρ' C'| ≤
      Fintype.card J * (Bw * (exchange.follows * e + exchange.most * e' +
        exchange.follows * e * B₀)) := by
  unfold madeOf
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => Bw *
    (exchange.follows * e + exchange.most * e' + exchange.follows * e * B₀)) fun j _ => ?_).trans
      (by simp))
  rw [← mul_sub, abs_mul]
  refine mul_le_mul (weight_le j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (weight_le j))
  have first := exchange.release_near j k t _ _ e (reads j)
  have second : |exchange.uptake j k t (ρ j) * (C - C')| ≤ exchange.most * e' := by
    rw [abs_mul]
    exact mul_le_mul (exchange.uptake_le j k t _) near (abs_nonneg _)
      ((abs_nonneg _).trans (exchange.uptake_le j k t (ρ j)))
  have third : |(exchange.uptake j k t (ρ j) - exchange.uptake j k t (ρ' j)) * C'| ≤
      exchange.follows * e * B₀ := by
    have uptakes := exchange.uptake_near j k t _ _ e (reads j)
    rw [abs_mul]
    exact mul_le_mul uptakes C'_le (abs_nonneg _) ((abs_nonneg _).trans uptakes)
  rw [show exchange.release j k t (ρ j) - exchange.uptake j k t (ρ j) * C -
      (exchange.release j k t (ρ' j) - exchange.uptake j k t (ρ' j) * C') =
        exchange.release j k t (ρ j) - exchange.release j k t (ρ' j) -
          exchange.uptake j k t (ρ j) * (C - C') -
          (exchange.uptake j k t (ρ j) - exchange.uptake j k t (ρ' j)) * C' by ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add first second)) third)

omit [Fintype ι] in
/-- What cells make changes little with their weights. -/
theorem abs_madeOf_sub_le_of_weight {k : κ} {t v B₀ C : ℝ} {weight weight' : J → ℝ}
    {ρ : J → κ → ℝ} (near : ∀ j, |weight j - weight' j| ≤ v) (C_le : |C| ≤ B₀) :
    |exchange.madeOf k t weight ρ C - exchange.madeOf k t weight' ρ C| ≤
      Fintype.card J * (v * (|exchange.most| + |exchange.most| * B₀)) := by
  have m_ge : exchange.most ≤ |exchange.most| := le_abs_self _
  unfold madeOf
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => v * (|exchange.most| + |exchange.most| * B₀)) fun j _ => ?_).trans (by simp))
  rw [← sub_mul, abs_mul]
  refine mul_le_mul (near j) ((abs_sub _ _).trans (add_le_add
    ((exchange.release_le _ _ _ _).trans m_ge) ?_)) (abs_nonneg _) ((abs_nonneg _).trans (near j))
  rw [abs_mul]
  exact mul_le_mul ((exchange.uptake_le _ _ _ _).trans m_ge) C_le (abs_nonneg _) (abs_nonneg _)

omit [Fintype ι] in
/-- The two together: the error of what cells make, for that of the concentration, of what the cells
read, and of their weights. -/
theorem abs_madeOf_sub_le_of_errors {k : κ} {t Bw B₀ e v C C' : ℝ} {weight weight' : J → ℝ}
    {ρ ρ' : J → κ → ℝ} (Bw_nonneg : 0 ≤ Bw) (weight_le : ∀ j, |weight j| ≤ Bw)
    (near : ∀ j, |weight j - weight' j| ≤ v) (C'_le : |C'| ≤ B₀)
    (reads : ∀ j l, |ρ j l - ρ' j l| ≤ e) :
    |exchange.madeOf k t weight ρ C - exchange.madeOf k t weight' ρ' C'| ≤
      Fintype.card J * (Bw * |exchange.most|) * |C - C'| +
        (Fintype.card J * (Bw * (exchange.follows * e * (1 + B₀))) +
          Fintype.card J * (v * (|exchange.most| * (1 + B₀)))) := by
  have read := exchange.abs_madeOf_sub_le (k := k) (t := t) weight_le C'_le le_rfl reads (C := C)
  have weighed := exchange.abs_madeOf_sub_le_of_weight (k := k) (t := t) (ρ := ρ') near C'_le
  have bounded := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_abs_self exchange.most) (abs_nonneg (C - C'))) Bw_nonneg)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  refine (abs_sub_le _ _ _).trans ((add_le_add read weighed).trans ?_)
  linarith

/-- **The cells of a run** are near those of the model, with the error `a` before each step. As long
as the errors of the cells and of the signals are at most `B`, which is at most `r`, and those of
what the cells read at most `e`, that of the cells grows by at most `L (B + e) + d` per unit of
time. The weights are off by at most `Λ B + d`, and so are the velocities on the sides. -/
structure IsAttended (norm : SiteNorm ι) (signals : κ → SmoothSignal K T u) (x : ι → ℝ³)
    (V : ι → ℝ) (w : ℕ → ι → Direction → ℝ) (W : ℕ → J → ι → ℝ) (a : ℕ → ℝ) (r L Λ d Δt : ℝ)
    (N : ℕ) (c : ℕ → κ → ι → ℝ) : Prop where
  /-- an error is not negative -/
  nonneg : ∀ n, 0 ≤ a n
  /-- the cells start near those of the model -/
  begins : a 0 ≤ d
  /-- they go on near them -/
  follows : ∀ n < N, ∀ B ≤ r, a n ≤ B → ∀ e ≥ 0, (∀ j k, |readingAt V (W n) (c n) j k -
    exchange.reading (fun k => (signals k).c) (n * Δt) j k| ≤ e) →
      a (n + 1) ≤ B + Δt * (L * (B + e) + d)
  /-- their weights are near those of the model -/
  weighs : ∀ n < N, ∀ B ≤ r, a n ≤ B →
    ∀ j i, |W n j i - exchange.w j (n * Δt) (x i)| ≤ Λ * B + d
  /-- the velocities on the sides are near those of the flow -/
  flows : ∀ n < N, ∀ B ≤ r, a n ≤ B → norm.size (fun i =>
    ∑ e, |w n i e - Difference.sign e * u e.1 ((n + 1 : ℕ) * Δt) (x i)|) ≤ Λ * B + d

/-- The errors in what is made, with what multiplies the errors `B`, `ω`, and `d` collected. -/
private theorem made_error_le {n w m f A c R Λ L q B ω d : ℝ} (c_nonneg : 0 ≤ c) (R_nonneg : 0 ≤ R)
    (L_nonneg : 0 ≤ L) (q_nonneg : 0 ≤ q) (ω_nonneg : 0 ≤ ω) (d_nonneg : 0 ≤ d) :
    n * (w * m) * B + (n * (w * (f * (A * B + (d * c + ω) * q) * (1 + c))) +
        n * ((Λ * B + d) * (m * (1 + c))) + ω) * R ≤
      (n * (w * m) + R * (n * (w * (f * A * (1 + c)) + Λ * (m * (1 + c))))) * B +
        (R * (n * (w * (f * q * (1 + c)))) + L * q + R) * ω +
        (R * (n * (m * (1 + c))) + (R * (n * (w * (f * q * (1 + c)))) + L * q + R) * c + 1) *
          d := by
  have extra : 0 ≤ L * q * ω + (L * q + R) * c * d + d := by positivity
  linarith

/-- What the errors of reading add to that of the cells is part of the same budget. -/
private theorem read_error_le {a b R c q ω d : ℝ} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b)
    (R_nonneg : 0 ≤ R) (c_nonneg : 0 ≤ c) (ω_nonneg : 0 ≤ ω) (d_nonneg : 0 ≤ d) :
    q * ω + (q * c + 1) * d ≤ (a + q + R) * ω + (b + (a + q + R) * c + 1) * d := by
  have extra : 0 ≤ (a + R) * ω + (b + (a + R) * c) * d := by positivity
  linarith

/-- **Signals that cells release and take up are approached by the scheme.** For every `ε` there is
a `d` such that a run on any grid whose sites tile the region, with a spacing, a step, and errors of
at most `d`, those of the cells and their weights among them, is within `ε` of the signals after
every step, and its cells are within `ε` of theirs. The errors are measured by any norm in which the
region has a size of at most `R` and that bounds the sums over the sites. -/
theorem converges [Finite κ] (signals : κ → SmoothSignal K T u) (compact : IsCompact K)
    (T_nonneg : 0 ≤ T)
    (continuous_u : ∀ axis, ContinuousOn (fun p : ℝ × ℝ³ => u axis p.1 p.2) (Icc 0 T ×ˢ K))
    (made : ∀ k, ∀ t ∈ Icc 0 T, ∀ y ∈ K, (signals k).made t y = exchange.madeOf k t
      (fun j => exchange.w j t y) (exchange.reading (fun k => (signals k).c) t) ((signals k).c t y))
    {R r L Λ ε : ℝ} (R_nonneg : 0 ≤ R) (r_pos : 0 < r) (L_nonneg : 0 ≤ L) (Λ_nonneg : 0 ≤ Λ)
    (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {ι σ : Type*} [Fintype ι] {norm : SiteNorm ι} {x : ι → ℝ³} {h : Fin 3 → ℝ}
      {behind : ι → Direction → Behind ι σ} {levels : κ → ℝ → σ → ℝ}
      {grids : ℕ → κ → TransportGrid ι} {ws : ℕ → ι → Direction → ℝ} {lams : ℕ → κ → ι → ℝ}
      {tile : ι → Set ℝ³} {W : ℕ → J → ι → ℝ} {a : ℕ → ℝ} {Δt : ℝ} {N : ℕ}
      {c : ℕ → κ → ι → ℝ},
      SmoothSignal.IsRun norm R signals levels x h behind grids ws lams
        (fun n => exchange.madeAt (fun i => volume.real (tile i)) (W n) (n * Δt) (c n)) d Δt N c →
      IsTiled K x d tile → Sums norm (fun i => volume.real (tile i)) R →
      exchange.IsAttended norm signals x (fun i => volume.real (tile i)) ws W a r L Λ d Δt N c →
        ∀ n ≤ N, a n ≤ ε ∧
          ∀ k, norm.size (fun i => c n k i - (signals k).c (n * Δt) (x i)) ≤ ε := by
  cases nonempty_fintype κ
  have whole : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod compact
  have continuous_c (k : κ) := (signals k).continuous_c
  obtain ⟨B₀, B₀_nonneg, c_le⟩ := exists_forall_abs_le whole continuous_c
  obtain ⟨B₁, B₁_nonneg, w_le⟩ := exists_forall_abs_le whole exchange.continuous_w
  let m : ℝ := |exchange.most|
  let q : ℝ := volume.real K
  have q_nonneg : 0 ≤ q := measureReal_nonneg
  have follows_nonneg := exchange.follows_nonneg
  -- the greatest weight, and how fast what is made follows the errors
  let B₂ : ℝ := B₁ + Λ * r + 1
  have B₂_nonneg : 0 ≤ B₂ := by positivity
  let A : ℝ := B₂ * R + Λ * B₀ * q
  let L₁ : ℝ := Fintype.card J * (B₂ * m) + R * (Fintype.card J *
    (B₂ * (exchange.follows * A * (1 + B₀)) + Λ * (m * (1 + B₀))))
  have L₁_nonneg : 0 ≤ L₁ := by positivity
  have A_nonneg : 0 ≤ A := by positivity
  obtain ⟨d₀, d₀_pos, close⟩ := SmoothSignal.converges (L := L * (1 + A) + L₁ + Λ) signals compact
    T_nonneg (by positivity) continuous_u R_nonneg r_pos ε_pos
  -- what the errors of reading and of the weights are multiplied by
  let P : ℝ := R * (Fintype.card J * (B₂ * (exchange.follows * q * (1 + B₀)))) + L * q + R
  let Q : ℝ := R * (Fintype.card J * (m * (1 + B₀))) + P * B₀ + 1
  let ω : ℝ := d₀ / (3 * (P + 1))
  have P_nonneg : 0 ≤ P := by positivity
  have Q_nonneg : 0 ≤ Q := by positivity
  have ω_pos : 0 < ω := by positivity
  obtain ⟨d₁, d₁_pos, product_near⟩ := exists_forall_abs_sub_le whole
    (f := fun (l : J × κ) p => exchange.w l.1 p.1 p.2 * (signals l.2).c p.1 p.2)
    (fun l => (exchange.continuous_w l.1).mul (continuous_c l.2)) ω_pos
  obtain ⟨d₂, d₂_pos, made_near⟩ := exists_forall_abs_sub_le whole
    (exchange.continuousOn_madeOf compact continuous_c) ω_pos
  let d : ℝ := min (min d₀ 1) (min (min d₁ d₂) (d₀ / (3 * (Q + 1))))
  have d_pos : 0 < d := by positivity
  have d_le₀ : d ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have d_le_one : d ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have d_le₁ : d ≤ d₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have d_le₂ : d ≤ d₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have d_le : d ≤ d₀ / (3 * (Q + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have P_small : P * ω ≤ d₀ / 3 := by
    have same : (P + 1) * ω = d₀ / 3 := by
      simp only [ω]
      field_simp
    nlinarith
  have Q_small : Q * d ≤ d₀ / 3 := by
    have most := mul_le_mul_of_nonneg_left d_le (by positivity : 0 ≤ Q + 1)
    have same : (Q + 1) * (d₀ / (3 * (Q + 1))) = d₀ / 3 := by field_simp
    nlinarith
  -- the budget, for errors of any size `B`
  have cells_le : L * q * ω + (L * q * B₀ + 1) * d ≤ P * ω + Q * d :=
    read_error_le (by positivity) (by positivity) R_nonneg B₀_nonneg ω_pos.le d_pos.le
  have made_le (B : ℝ) : Fintype.card J * (B₂ * m) * B +
      (Fintype.card J * (B₂ * (exchange.follows * (A * B + (d * B₀ + ω) * q) * (1 + B₀))) +
        Fintype.card J * ((Λ * B + d) * (m * (1 + B₀))) + ω) * R ≤ L₁ * B + P * ω + Q * d :=
    made_error_le B₀_nonneg R_nonneg L_nonneg q_nonneg ω_pos.le d_pos.le
  have A_eq : A = B₂ * R + Λ * B₀ * q := rfl
  have B₂_eq : B₂ = B₁ + Λ * r + 1 := rfl
  clear_value d ω Q P L₁ A B₂
  refine ⟨d, d_pos, fun {ι σ _ norm x h behind levels grids ws lams tile W a Δt N c} run tiled
    sums attended => ?_⟩
  have Δt_pos := run.Δt_pos
  have time_mem {n : ℕ} (n_le : n ≤ N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans run.ends⟩
  have inside (i : ι) : tile i ⊆ K := tiled.fills ▸ subset_iUnion tile i
  have weight_le {n : ℕ} (n_lt : n < N) {B : ℝ} (B_le : B ≤ r) (beside : a n ≤ B) (k : κ) (i : ι)
      (j : J) : |W n j i| ≤ B₂ := by
    have bound := w_le j (n * Δt, x i) ⟨time_mem n_lt.le, (run.fits k).mem i⟩
    have := abs_sub_abs_le_abs_sub (W n j i) (exchange.w j (n * Δt) (x i))
    have := attended.weighs n n_lt B B_le beside j i
    have := mul_le_mul_of_nonneg_left B_le Λ_nonneg
    simp only at bound
    rw [B₂_eq]
    linarith
  -- what each cell of the run reads
  have reads {n : ℕ} (n_lt : n < N) {B : ℝ} (B_le : B ≤ r) (beside : a n ≤ B)
      (near : ∀ k, norm.size (fun i => c n k i - (signals k).c (n * Δt) (x i)) ≤ B) (j : J)
      (l : κ) : |readingAt (fun i => volume.real (tile i)) (W n) (c n) j l -
        exchange.reading (fun k => (signals k).c) (n * Δt) j l| ≤ A * B + (d * B₀ + ω) * q := by
    have t_mem := time_mem n_lt.le
    have x_mem (i : ι) : x i ∈ K := (run.fits l).mem i
    have B_nonneg : 0 ≤ B := (attended.nonneg n).trans beside
    refine (abs_sum_sub_reading_le tiled sums compact
      (((exchange.continuous_w j).mul (continuous_c l)).comp (f := fun y => ((n : ℝ) * Δt, y))
        (by fun_prop) fun y y_mem => ⟨t_mem, y_mem⟩) R_nonneg B₂_nonneg
      (fun i => weight_le n_lt B_le beside l i j) (near l)
      (fun i => attended.weighs n n_lt B B_le beside j i)
      (fun i => c_le l (_, x i) ⟨t_mem, x_mem i⟩) (by positivity)
      fun i y y_mem => product_near (j, l) (n * Δt, x i) ⟨t_mem, x_mem i⟩ (n * Δt, y)
        ⟨t_mem, inside i y_mem⟩ (by
          rw [dist_prod_same_left]
          exact (tiled.near i y y_mem).trans d_le₁)).trans_eq ?_
    rw [A_eq]
    ring
  refine close (run.mono d_le₀)
    { nonneg := attended.nonneg
      begins := attended.begins.trans d_le₀
      follows := fun n n_lt B B_le beside near => ?_
      flows := fun n n_lt B B_le beside => ?_
      makes := fun n n_lt B B_le beside near k => ?_ }
  · -- the cells
    have B_nonneg : 0 ≤ B := (attended.nonneg n).trans beside
    refine (attended.follows n n_lt B B_le beside _ (by positivity)
      (reads n_lt B_le beside near)).trans ?_
    have := mul_nonneg L₁_nonneg B_nonneg
    have := mul_nonneg Λ_nonneg B_nonneg
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ Δt_pos.le) _
    linarith
  · -- the velocities
    have B_nonneg : 0 ≤ B := (attended.nonneg n).trans beside
    have : 0 ≤ (L * (1 + A) + L₁) * B := by positivity
    have := attended.flows n n_lt B B_le beside
    linarith
  have t_mem := time_mem n_lt.le
  have x_mem (i : ι) : x i ∈ K := (run.fits k).mem i
  have B_nonneg : 0 ≤ B := (attended.nonneg n).trans beside
  have weighs := attended.weighs n n_lt B B_le beside
  -- the error of reading
  let e : ℝ := A * B + (d * B₀ + ω) * q
  have e_nonneg : 0 ≤ e := by positivity
  let S : ℝ := Fintype.card J * (B₂ * (exchange.follows * e * (1 + B₀))) +
    Fintype.card J * ((Λ * B + d) * (m * (1 + B₀))) + ω
  have S_nonneg : 0 ≤ S := by positivity
  refine (norm.size_le (g := fun i => c n k i - (signals k).c (n * Δt) (x i))
    (A := Fintype.card J * (B₂ * m)) (B := S) (by positivity) S_nonneg fun i => ?_).trans ?_
  · have later := made_near k (n * Δt, x i) ⟨t_mem, x_mem i⟩ ((n + 1 : ℕ) * Δt, x i)
      ⟨time_mem n_lt, x_mem i⟩ (by
        rw [dist_prod_same_right, Real.dist_eq, abs_sub_comm, Nat.cast_add_one, add_one_mul,
          add_sub_cancel_left, abs_of_pos Δt_pos]
        exact run.Δt_le.trans d_le₂)
    rw [made k _ (time_mem n_lt) _ (x_mem i), ← add_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (exchange.abs_madeOf_sub_le_of_errors B₂_nonneg
      (weight_le n_lt B_le beside k i) (fun j => weighs j i) (c_le k (_, x i) ⟨t_mem, x_mem i⟩)
      (reads n_lt B_le beside near)) later)
  · have := mul_le_mul_of_nonneg_left (near k)
      (by positivity : 0 ≤ Fintype.card J * (B₂ * m))
    have := mul_le_mul_of_nonneg_left run.one_le S_nonneg
    have total : Fintype.card J * (B₂ * m) * B + S * R ≤ L₁ * B + P * ω + Q * d := made_le B
    have : 0 ≤ (L * (1 + A) + Λ) * B := by positivity
    linarith

end Exchange

end MicroSimulator
