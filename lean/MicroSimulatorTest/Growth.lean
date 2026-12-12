import Numerics
import MicroSimulator

/-!
# Growth

The Monod rate and the load responses, used from outside the library.
-/

open MicroSimulator Numerics Matrix

/-- With the trap study's coefficients, the Monod rate at the inlet concentration is `2/3`. -/
example : monod 1 5 10 = 2 / 3 := by
  norm_num [monod]

/-- A linear response with stall load `200` stops elongation at a load of `250`. -/
example : LoadResponse.linear 0 200 (by norm_num) 250 = 0 :=
  (LoadResponse.linear_eq_zero_iff _).mpr (by norm_num)

/-- A response is applied to a load as `f F`, and lies between zero and one. -/
example (f : LoadResponse) (F : ℝ) (F_nonneg : 0 ≤ F) : 0 ≤ f F ∧ f F ≤ 1 :=
  ⟨f.nonneg F F_nonneg, f.le_one F F_nonneg⟩

/-- A contact problem whose rows are all contacts is solved by the classical conditions. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] (problem : ContactProblem ι κ) (g : ι → ℝ)
    (contacts : ∀ j, problem.lower j = 0 ∧ problem.upper j = ⊤) (solution : problem.IsSolution g)
    (j : ι) : g j * problem.gap g j = 0 :=
  ((ContactProblem.isSolution_iff_classical contacts).mp solution).2.2 j

/-- Where every row is a spring and the responses are continuous, a contact problem has exactly
one solution. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] (problem : ContactProblem ι κ)
    (continuous : ∀ i, ContinuousOn (problem.f i) (Set.Ici 0))
    (springs : ∀ j, 0 < problem.c j) : ∃! g, problem.IsSolution g :=
  ContactProblem.existsUnique_isSolution continuous springs

/-- The problem of the engine's documentation, with a positive definite resistance `M` and the
separation `h Jᵀ M⁻¹ J`, is a contact problem, so with springs it has exactly one solution. -/
example {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq ν] (h : ℝ) (φ : ι → ℝ)
    (J : Matrix ν ι ℝ) (M : Matrix ν ν ℝ) (Λ : Matrix κ ι ℝ) (ρ : κ → ℝ) (f : κ → LoadResponse)
    (c : ι → ℝ) (lower upper : ι → EReal) (h_pos : 0 < h) (posDef_M : M.PosDef)
    (Λ_nonneg : ∀ i j, 0 ≤ Λ i j) (ρ_nonneg : ∀ i, 0 ≤ ρ i) (c_nonneg : ∀ j, 0 ≤ c j)
    (within_bounds : ∃ g : ι → ℝ, ∀ j, lower j ≤ g j ∧ g j ≤ upper j)
    (pushes : ∀ i j, Λ i j ≠ 0 → 0 ≤ lower j)
    (continuous : ∀ i, ContinuousOn (f i) (Set.Ici 0)) (springs : ∀ j, 0 < c j) :
    ∃! g, (ContactProblem.ofResistance h φ J M Λ ρ f c lower upper h_pos posDef_M Λ_nonneg
      ρ_nonneg c_nonneg within_bounds pushes).IsSolution g :=
  ContactProblem.existsUnique_isSolution continuous springs

/-- The gap of the documented problem is `φ + h Jᵀ M⁻¹ J g - h Λᵀ (ρ ∘ f(Λ g)) + c ∘ g`. -/
example {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq ν] (h : ℝ) (φ : ι → ℝ)
    (J : Matrix ν ι ℝ) (M : Matrix ν ν ℝ) (Λ : Matrix κ ι ℝ) (ρ : κ → ℝ) (f : κ → LoadResponse)
    (c : ι → ℝ) (lower upper : ι → EReal) (h_pos : 0 < h) (posDef_M : M.PosDef)
    (Λ_nonneg : ∀ i j, 0 ≤ Λ i j) (ρ_nonneg : ∀ i, 0 ≤ ρ i) (c_nonneg : ∀ j, 0 ≤ c j)
    (within_bounds : ∃ g : ι → ℝ, ∀ j, lower j ≤ g j ∧ g j ≤ upper j)
    (pushes : ∀ i j, Λ i j ≠ 0 → 0 ≤ lower j) (g : ι → ℝ) :
    (ContactProblem.ofResistance h φ J M Λ ρ f c lower upper h_pos posDef_M Λ_nonneg ρ_nonneg
      c_nonneg within_bounds pushes).gap g =
      φ + h • (Jᵀ * M⁻¹ * J) *ᵥ g - h • Λᵀ *ᵥ (fun i => ρ i * f i ((Λ *ᵥ g) i)) + c * g :=
  ContactProblem.gap_ofResistance ..

/-- A row at its lower bound with a positive gap has no residual. -/
example : contactRowResidual 0 3 0 ⊤ = 0 := by
  norm_num [contactRowResidual]

/-- A row that carries force across an open gap has the gap as its residual. -/
example : contactRowResidual 2 3 0 ⊤ = 3 := by
  norm_num [contactRowResidual]

/-- A rod at rest between two walls carries its stall load, here `4`. -/
example :
    (twoWalls 1 1 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).IsSolution
      (fun _ => 4) :=
  twoWalls_isSolution

/-- A group of ten links of strength `520` carries up to `5200`. -/
example :
    (LinkGroup.mk 10 1000 520 (by norm_num) (by norm_num) (by norm_num)).capacity = 5200 := by
  norm_num [LinkGroup.capacity]

/-- A link that lets go at rate `k` survives two steps with the product of the chances of
surviving each. -/
example (k : ℝ) :
    1 - stepProbability k (1 + 2) = (1 - stepProbability k 1) * (1 - stepProbability k 2) :=
  one_sub_stepProbability_add

/-- A cell that doubles its biomass halves a concentration that nothing replenishes. -/
example : dilute 6 1 2 = 3 := by
  norm_num [dilute]
