module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp /- smoothness by coordinates -/
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric /- second derivatives commute -/
public import Mathlib.Analysis.Calculus.MeanValue /- a small slope moves little -/
public import MicroSimulator.Foundations.Calculus /- ℝ³, div -/

/-!
# A flow read at displaced places

If every place `x` reads a velocity `w` at a displaced place `Φ x`, the velocities that it reads are
in general those of a flow that is compressed, since `Φ` stretches one direction more than another.
The motion

  `(∇Φ)⁻¹ (w ∘ Φ) det ∇Φ`

is not compressed where `w` is not (Piola). The matrix in front of `w ∘ Φ` is that of the cofactors
of `∇Φ`, `cofactor`. Its columns have no divergence, `sum_fderiv_cofactor`, so by the product rule
the divergence is that of `w` in proportion to `det ∇Φ`, `div_displaced`.

For a small displacement along a smooth field, `Φ x = x + t ν x`, the cofactors are near those of
the identity and change slowly, `exists_cofactor_near`.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace MicroSimulator

/-- `∂Φ_c/∂x_a`, how fast the coordinate `c` of the displaced place changes along the axis `a`. -/
noncomputable def stretch (Φ : ℝ³ → ℝ³) (c a : Fin 3) (x : ℝ³) : ℝ :=
  fderiv ℝ Φ x (EuclideanSpace.single a 1) c

/-- **The cofactors** of the slope of a displacement. -/
noncomputable def cofactor (Φ : ℝ³ → ℝ³) (a b : Fin 3) (x : ℝ³) : ℝ :=
  stretch Φ (b + 1) (a + 1) x * stretch Φ (b + 2) (a + 2) x -
    stretch Φ (b + 1) (a + 2) x * stretch Φ (b + 2) (a + 1) x

/-- **A velocity read at displaced places**, turned and scaled so that it is not compressed. -/
noncomputable def displaced (Φ : ℝ³ → ℝ³) (w : Fin 3 → ℝ³ → ℝ) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun a => ∑ b, cofactor Φ a b x * w b (Φ x)

variable {Φ : ℝ³ → ℝ³} {w : Fin 3 → ℝ³ → ℝ}

/-- The slope is smooth. -/
theorem contDiff_stretch (smooth : ContDiff ℝ ∞ Φ) (c a : Fin 3) :
    ContDiff ℝ ∞ (stretch Φ c a) := by
  have slope : ContDiff ℝ ∞ fun x => fderiv ℝ Φ x (EuclideanSpace.single a 1) :=
    (smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (EuclideanSpace.proj c : ℝ³ →L[ℝ] ℝ).contDiff.comp slope

/-- So are the cofactors. -/
theorem contDiff_cofactor (smooth : ContDiff ℝ ∞ Φ) (a b : Fin 3) :
    ContDiff ℝ ∞ (cofactor Φ a b) :=
  ((contDiff_stretch smooth _ _).mul (contDiff_stretch smooth _ _)).sub
    ((contDiff_stretch smooth _ _).mul (contDiff_stretch smooth _ _))

/-- **It does not matter in which order one differentiates.** -/
theorem fderiv_stretch_comm (smooth : ContDiff ℝ ∞ Φ) (c a b : Fin 3) (x : ℝ³) :
    fderiv ℝ (stretch Φ c a) x (EuclideanSpace.single b 1) =
      fderiv ℝ (stretch Φ c b) x (EuclideanSpace.single a 1) := by
  have twice (a b : Fin 3) : fderiv ℝ (stretch Φ c a) x (EuclideanSpace.single b 1) =
      fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) c := by
    have slope : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
      (smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have whole := (EuclideanSpace.proj c : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x
      (slope.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single a (1 : ℝ)) x))
    change fderiv ℝ ((EuclideanSpace.proj c : ℝ³ →L[ℝ] ℝ) ∘
      fun x => fderiv ℝ Φ x (EuclideanSpace.single a 1)) x _ = _
    rw [whole.fderiv]
    simp
  have symmetric := (smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [twice, twice, symmetric]

/-- The slope of a cofactor. -/
theorem fderiv_cofactor (smooth : ContDiff ℝ ∞ Φ) (a b : Fin 3) (x v : ℝ³) :
    fderiv ℝ (cofactor Φ a b) x v =
      (stretch Φ (b + 1) (a + 1) x * fderiv ℝ (stretch Φ (b + 2) (a + 2)) x v +
        stretch Φ (b + 2) (a + 2) x * fderiv ℝ (stretch Φ (b + 1) (a + 1)) x v) -
      (stretch Φ (b + 1) (a + 2) x * fderiv ℝ (stretch Φ (b + 2) (a + 1)) x v +
        stretch Φ (b + 2) (a + 1) x * fderiv ℝ (stretch Φ (b + 1) (a + 2)) x v) := by
  have slope (c a : Fin 3) : HasFDerivAt (stretch Φ c a) (fderiv ℝ (stretch Φ c a) x) x :=
    ((contDiff_stretch smooth c a).differentiable (by simp) x).hasFDerivAt
  have whole : HasFDerivAt (cofactor Φ a b) _ x :=
    ((slope (b + 1) (a + 1)).mul (slope (b + 2) (a + 2))).sub
      ((slope (b + 1) (a + 2)).mul (slope (b + 2) (a + 1)))
  rw [whole.fderiv]
  rfl

/-- **The columns of cofactors have no divergence** (Piola). -/
theorem sum_fderiv_cofactor (smooth : ContDiff ℝ ∞ Φ) (b : Fin 3) (x : ℝ³) :
    ∑ a, fderiv ℝ (cofactor Φ a b) x (EuclideanSpace.single a 1) = 0 := by
  simp only [Fin.sum_univ_three, fderiv_cofactor smooth]
  have turn (c : Fin 3) := fderiv_stretch_comm smooth c
  have one := fun c => turn c 1 0 x
  have two := fun c => turn c 2 0 x
  have three := fun c => turn c 2 1 x
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, one, two, three]
  ring

/-- **How much room** a small volume takes up once it is displaced, in proportion. -/
noncomputable def swelling (Φ : ℝ³ → ℝ³) (x : ℝ³) : ℝ := ∑ a, cofactor Φ a 0 x * stretch Φ 0 a x

/-- It is the determinant of the slope. -/
theorem det_fderiv (Φ : ℝ³ → ℝ³) (x : ℝ³) : (fderiv ℝ Φ x).det = swelling Φ x := by
  have entry (c a : Fin 3) : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ Φ x : ℝ³ →ₗ[ℝ] ℝ³) c a =
        stretch Φ c a x := by
    simp [LinearMap.toMatrix_apply, stretch]
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [entry, swelling, cofactor, Fin.sum_univ_three]
  simp
  ring

/-- **Cofactors invert the slope**, up to its determinant. -/
theorem sum_cofactor_mul_stretch (x : ℝ³) (b c : Fin 3) :
    ∑ a, cofactor Φ a b x * stretch Φ c a x = if c = b then swelling Φ x else 0 := by
  simp only [swelling, Fin.sum_univ_three, cofactor]
  fin_cases b <;> fin_cases c <;> simp <;> ring

/-- They do so from the other side too. -/
theorem sum_cofactor_mul_stretch' (x : ℝ³) (a j : Fin 3) :
    ∑ c, cofactor Φ a c x * stretch Φ c j x = if a = j then swelling Φ x else 0 := by
  simp only [swelling, Fin.sum_univ_three, cofactor]
  fin_cases a <;> fin_cases j <;> simp <;> ring

/-- The displaced velocity is smooth. -/
theorem contDiff_displaced (smooth : ContDiff ℝ ∞ Φ) (w_smooth : ∀ b, ContDiff ℝ ∞ (w b)) :
    ContDiff ℝ ∞ (displaced Φ w) := by
  refine (contDiff_piLp 2).mpr fun a => ?_
  have whole : ContDiff ℝ ∞ fun x => ∑ b, cofactor Φ a b x * w b (Φ x) :=
    ContDiff.sum fun b _ => (contDiff_cofactor smooth a b).mul ((w_smooth b).comp smooth)
  exact whole

/-- **The slopes of a displaced velocity.** -/
theorem fderiv_displaced (smooth : ContDiff ℝ ∞ Φ) (w_smooth : ∀ b, ContDiff ℝ ∞ (w b))
    (a j : Fin 3) (x : ℝ³) : fderiv ℝ (displaced Φ w) x (EuclideanSpace.single j 1) a =
      ∑ b, (fderiv ℝ (cofactor Φ a b) x (EuclideanSpace.single j 1) * w b (Φ x) +
        ∑ c, cofactor Φ a b x * stretch Φ c j x *
          fderiv ℝ (w b) (Φ x) (EuclideanSpace.single c 1)) := by
  have whole := ((contDiff_displaced smooth w_smooth).differentiable (by simp) x).hasFDerivAt
  have along := (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x whole
  have term (b : Fin 3) : HasFDerivAt (fun x => cofactor Φ a b x * w b (Φ x))
      (cofactor Φ a b x • (fderiv ℝ (w b) (Φ x)).comp (fderiv ℝ Φ x) +
        w b (Φ x) • fderiv ℝ (cofactor Φ a b) x) x :=
    ((contDiff_cofactor smooth a b).differentiable (by simp) x).hasFDerivAt.mul
      (((w_smooth b).differentiable (by simp) (Φ x)).hasFDerivAt.comp x
        (smooth.differentiable (by simp) x).hasFDerivAt)
  have sum := HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => term b
  have same := congrArg (· (EuclideanSpace.single j (1 : ℝ))) (along.unique sum)
  refine same.trans ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- the slope of the displacement, by coordinates
  have split : fderiv ℝ Φ x (EuclideanSpace.single j 1) =
      ∑ c, stretch Φ c j x • (EuclideanSpace.single c 1 : ℝ³) := by
    ext d
    simp [stretch, Pi.single_apply]
  change cofactor Φ a b x * fderiv ℝ (w b) (Φ x) (fderiv ℝ Φ x (EuclideanSpace.single j 1)) +
    w b (Φ x) * fderiv ℝ (cofactor Φ a b) x (EuclideanSpace.single j 1) = _
  rw [split, map_sum, Finset.mul_sum, add_comm, mul_comm (w b (Φ x))]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, mul_assoc]

/-- **It is compressed as the velocity is**, in proportion to the room that places take up. -/
theorem div_displaced (smooth : ContDiff ℝ ∞ Φ) (w_smooth : ∀ b, ContDiff ℝ ∞ (w b)) (x : ℝ³) :
    div (displaced Φ w) x =
      swelling Φ x * ∑ b, fderiv ℝ (w b) (Φ x) (EuclideanSpace.single b 1) := by
  have first : ∑ a, ∑ b, fderiv ℝ (cofactor Φ a b) x (EuclideanSpace.single a 1) * w b (Φ x) =
      0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul, sum_fderiv_cofactor smooth, zero_mul]
  have second : ∑ a, ∑ b, ∑ c, cofactor Φ a b x * stretch Φ c a x *
      fderiv ℝ (w b) (Φ x) (EuclideanSpace.single c 1) =
        swelling Φ x * ∑ b, fderiv ℝ (w b) (Φ x) (EuclideanSpace.single b 1) := by
    calc _ = ∑ b, ∑ c, (∑ a, cofactor Φ a b x * stretch Φ c a x) *
          fderiv ℝ (w b) (Φ x) (EuclideanSpace.single c 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [sum_cofactor_mul_stretch]
  have whole : div (displaced Φ w) x =
      ∑ a, fderiv ℝ (displaced Φ w) x (EuclideanSpace.single a 1) a := rfl
  rw [whole]
  simp only [fderiv_displaced smooth w_smooth, Finset.sum_add_distrib]
  rw [first, second, zero_add]

/-! ### Small displacements -/

/-- **Every place moved a little along a field.** -/
noncomputable def nudge (ν : ℝ³ → ℝ³) (t : ℝ) (x : ℝ³) : ℝ³ := x + t • ν x

variable {ν : ℝ³ → ℝ³}

/-- A nudge is smooth. -/
theorem contDiff_nudge (smooth : ContDiff ℝ ∞ ν) (t : ℝ) : ContDiff ℝ ∞ (nudge ν t) :=
  contDiff_id.add (smooth.const_smul t)

/-- Its slope. -/
theorem fderiv_nudge (smooth : ContDiff ℝ ∞ ν) (t : ℝ) (x : ℝ³) :
    fderiv ℝ (nudge ν t) x = .id ℝ ℝ³ + t • fderiv ℝ ν x :=
  ((hasFDerivAt_id x).add
    ((smooth.differentiable (by simp) x).hasFDerivAt.const_smul t)).fderiv

/-- The slope of a nudge by coordinates. -/
theorem stretch_nudge (smooth : ContDiff ℝ ∞ ν) (t : ℝ) (c a : Fin 3) (x : ℝ³) :
    stretch (nudge ν t) c a x = (if c = a then 1 else 0) + t * stretch ν c a x := by
  rw [stretch, fderiv_nudge smooth]
  simp [stretch]

/-- **The cofactors of a small nudge** are near those of no nudge, and change slowly. -/
theorem exists_cofactor_near (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∀ a b,
      |cofactor (nudge ν t) a b x - if a = b then 1 else 0| ≤ C * t ∧
        (∀ j, |fderiv ℝ (cofactor (nudge ν t) a b) x (EuclideanSpace.single j 1)| ≤ C * t) ∧
          ∀ c j, |cofactor (nudge ν t) a b x * stretch (nudge ν t) c j x -
            (if a = b then 1 else 0) * (if c = j then 1 else 0)| ≤ C * t := by
  obtain ⟨K, K_le⟩ := (compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (smooth.continuous_fderiv (by simp))
  have K_nonneg : 0 ≤ K := (norm_nonneg _).trans (K_le 0)
  have steep (c a : Fin 3) (x : ℝ³) : |stretch ν c a x| ≤ K := by
    refine (PiLp.norm_apply_le (p := 2) (fderiv ℝ ν x (EuclideanSpace.single a 1)) c).trans ?_
    refine ((fderiv ℝ ν x).le_opNorm _).trans ?_
    simpa using K_le x
  have curved (p : Fin 3 × Fin 3) : ∃ B, ∀ x, ‖fderiv ℝ (stretch ν p.1 p.2) x‖ ≤ B := by
    have support : HasCompactSupport (stretch ν p.1 p.2) :=
      (compact.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : ℝ³ →L[ℝ] ℝ³ => L (EuclideanSpace.single p.2 1) p.1) (by simp)
    exact (support.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((contDiff_stretch smooth _ _).continuous_fderiv (by simp))
  choose B B_le using curved
  have B_nonneg (p : Fin 3 × Fin 3) : 0 ≤ B p := (norm_nonneg _).trans (B_le p 0)
  let N : ℝ := K + ∑ p, B p
  have N_nonneg : 0 ≤ N := add_nonneg K_nonneg (Finset.sum_nonneg fun p _ => B_nonneg p)
  have first (c a : Fin 3) (x : ℝ³) : |stretch ν c a x| ≤ N :=
    (steep c a x).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => B_nonneg p))
  have second (c a j : Fin 3) (x : ℝ³) :
      |fderiv ℝ (stretch ν c a) x (EuclideanSpace.single j 1)| ≤ N := by
    refine ((fderiv ℝ (stretch ν c a) x).le_opNorm _).trans ?_
    have one := Finset.single_le_sum (f := B) (fun p _ => B_nonneg p) (Finset.mem_univ (c, a))
    have two := B_le (c, a) x
    have unit : ‖(EuclideanSpace.single j 1 : ℝ³)‖ = 1 := by simp
    rw [unit, mul_one]
    linarith
  -- a product of two numbers near zero or one is near the product of these
  have product {e e' n n' t : ℝ} (t_mem : t ∈ Set.Icc (0 : ℝ) 1) (e_le : |e| ≤ 1) (e'_le : |e'| ≤ 1)
      (n_le : |n| ≤ N) (n'_le : |n'| ≤ N) :
      |(e + t * n) * (e' + t * n') - e * e'| ≤ (2 * N + N ^ 2) * t := by
    have split : (e + t * n) * (e' + t * n') - e * e' = t * (e * n' + n * e' + t * (n * n')) := by
      ring
    rw [split, abs_mul, abs_of_nonneg t_mem.1, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ t_mem.1
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul t, abs_mul, abs_of_nonneg t_mem.1]
    have one := mul_le_mul e_le n'_le (abs_nonneg _) zero_le_one
    have two := mul_le_mul n_le e'_le (abs_nonneg _) N_nonneg
    have three := mul_le_mul t_mem.2 (mul_le_mul n_le n'_le (abs_nonneg _) N_nonneg)
      (by positivity) zero_le_one
    linarith
  have unit (p : Prop) [Decidable p] : |(if p then 1 else 0 : ℝ)| ≤ 1 := by
    split_ifs <;> simp
  let C₁ : ℝ := 2 * (2 * N + N ^ 2)
  have C₁_nonneg : 0 ≤ C₁ := by positivity
  have size {t : ℝ} (t_mem : t ∈ Set.Icc (0 : ℝ) 1) (c a : Fin 3) (x : ℝ³) :
      |stretch (nudge ν t) c a x| ≤ 1 + N := by
    rw [stretch_nudge smooth]
    refine (abs_add_le _ _).trans (add_le_add (unit _) ?_)
    rw [abs_mul, abs_of_nonneg t_mem.1]
    exact (mul_le_mul t_mem.2 (first c a x) (abs_nonneg _) zero_le_one).trans_eq (one_mul N)
  have near {t : ℝ} (t_mem : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ³) (a b : Fin 3) :
      |cofactor (nudge ν t) a b x - if a = b then 1 else 0| ≤ C₁ * t := by
    have one := product t_mem (unit (b + 1 = a + 1)) (unit (b + 2 = a + 2))
      (first (b + 1) (a + 1) x) (first (b + 2) (a + 2) x)
    have two := product t_mem (unit (b + 1 = a + 2)) (unit (b + 2 = a + 1))
      (first (b + 1) (a + 2) x) (first (b + 2) (a + 1) x)
    have identity : ((if a = b then 1 else 0 : ℝ)) =
        (if b + 1 = a + 1 then 1 else 0) * (if b + 2 = a + 2 then 1 else 0) -
          (if b + 1 = a + 2 then 1 else 0) * (if b + 2 = a + 1 then 1 else 0) := by
      fin_cases a <;> fin_cases b <;> simp
    rw [identity]
    simp only [cofactor, stretch_nudge smooth]
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add one two).trans_eq ?_)
    ring
  refine ⟨4 * ((1 + N) * N) + C₁ * (1 + N) + N + C₁, by positivity,
    fun t t_mem x a b => ⟨?_, fun j => ?_, fun c j => ?_⟩⟩
  · refine (near t_mem x a b).trans (mul_le_mul_of_nonneg_right ?_ t_mem.1)
    have : 0 ≤ 4 * ((1 + N) * N) + C₁ * (1 + N) + N := by positivity
    linarith
  · have slope (c a : Fin 3) : |fderiv ℝ (stretch (nudge ν t) c a) x (EuclideanSpace.single j 1)| ≤
        N * t := by
      have same : stretch (nudge ν t) c a =
          fun x => (if c = a then 1 else 0) + t * stretch ν c a x :=
        funext (stretch_nudge smooth t c a)
      have inner := ((contDiff_stretch smooth c a).differentiable (by simp) x).hasFDerivAt
      have whole := (inner.const_mul t).const_add (if c = a then 1 else 0)
      rw [same, whole.fderiv]
      change |t * fderiv ℝ (stretch ν c a) x (EuclideanSpace.single j 1)| ≤ _
      rw [abs_mul, abs_of_nonneg t_mem.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (second c a j x) t_mem.1
    have term (c a c' a' : Fin 3) : |stretch (nudge ν t) c a x *
        fderiv ℝ (stretch (nudge ν t) c' a') x (EuclideanSpace.single j 1)| ≤
          (1 + N) * (N * t) := by
      rw [abs_mul]
      exact mul_le_mul (size t_mem c a x) (slope c' a') (abs_nonneg _) (by positivity)
    rw [fderiv_cofactor (contDiff_nudge smooth t)]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (term _ _ _ _) (term _ _ _ _))) ((abs_add_le _ _).trans
        (add_le_add (term _ _ _ _) (term _ _ _ _)))).trans ?_)
    have : 0 ≤ (C₁ * (1 + N) + N + C₁) * t := mul_nonneg (by positivity) t_mem.1
    linarith
  · have split : cofactor (nudge ν t) a b x * stretch (nudge ν t) c j x -
        (if a = b then 1 else 0) * (if c = j then 1 else 0) =
          (cofactor (nudge ν t) a b x - if a = b then 1 else 0) * stretch (nudge ν t) c j x +
            (if a = b then 1 else 0) * (t * stretch ν c j x) := by
      rw [stretch_nudge smooth]
      ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul t, abs_of_nonneg t_mem.1]
    have one := mul_le_mul (near t_mem x a b) (size t_mem c j x) (abs_nonneg _)
      (mul_nonneg C₁_nonneg t_mem.1)
    have two := mul_le_mul (unit (a = b)) (mul_le_mul_of_nonneg_left (first c j x) t_mem.1)
      (mul_nonneg t_mem.1 (abs_nonneg _)) zero_le_one
    have : 0 ≤ (4 * ((1 + N) * N) + C₁) * t := mul_nonneg (by positivity) t_mem.1
    linarith

/-- **A small nudge** keeps places apart, and does not crowd them. -/
theorem exists_nudge_spreads (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν) :
    ∃ T > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, Function.Injective (nudge ν t) ∧
      ∀ x, 1 / 8 ≤ |(fderiv ℝ (nudge ν t) x).det| := by
  obtain ⟨K, K_le⟩ := (compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (smooth.continuous_fderiv (by simp))
  have K_nonneg : 0 ≤ K := (norm_nonneg _).trans (K_le 0)
  have open_det : ∀ᶠ L : ℝ³ →L[ℝ] ℝ³ in 𝓝 (.id ℝ ℝ³), 1 / 8 < |L.det| := by
    have continuous : Continuous fun L : ℝ³ →L[ℝ] ℝ³ => |L.det| :=
      ContinuousLinearMap.continuous_det.abs
    refine continuous.continuousAt.eventually (lt_mem_nhds ?_)
    norm_num [ContinuousLinearMap.det]
  obtain ⟨ρ, ρ_pos, near⟩ := Metric.eventually_nhds_iff.mp open_det
  refine ⟨min (1 / 2) (ρ / 2) / (K + 1), by positivity, fun t t_mem => ?_⟩
  have small : t * K ≤ min (1 / 2) (ρ / 2) := by
    have := (le_div_iff₀ (by positivity : 0 < K + 1)).mp t_mem.2
    nlinarith [t_mem.1]
  refine ⟨fun x y same => ?_, fun x => (near ?_).le⟩
  · have moved := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ν) (C := K)
      (fun x _ => smooth.differentiable (by simp) x) (fun x _ => K_le x) (Set.mem_univ x)
        (Set.mem_univ y)
    have back : y - x = -(t • (ν y - ν x)) := by
      have same : x + t • ν x = y + t • ν y := same
      rw [smul_sub]
      have := sub_eq_zero.mpr same
      rw [← sub_eq_zero, ← neg_eq_zero, ← this]
      abel
    have size : ‖y - x‖ ≤ 1 / 2 * ‖y - x‖ := by
      calc ‖y - x‖ = t * ‖ν y - ν x‖ := by
            conv_lhs => rw [back]
            rw [norm_neg, norm_smul, Real.norm_of_nonneg t_mem.1]
        _ ≤ t * (K * ‖y - x‖) := mul_le_mul_of_nonneg_left moved t_mem.1
        _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (small.trans (min_le_left _ _)) (norm_nonneg _)
    have none : ‖y - x‖ = 0 := le_antisymm (by linarith [norm_nonneg (y - x)]) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp none)).symm
  · rw [fderiv_nudge smooth, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg t_mem.1]
    have := (mul_le_mul_of_nonneg_left (K_le x) t_mem.1).trans (small.trans (min_le_right _ _))
    linarith

end MicroSimulator
