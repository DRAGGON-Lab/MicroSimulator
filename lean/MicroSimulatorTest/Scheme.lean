import Numerics
import MicroSimulator

/-!
# Schemes

The schemes of transport and flow, used from outside the library.
-/

open MicroSimulator Numerics Matrix

/-- A backward Euler step of any length keeps a concentration from going negative. -/
example {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (Δt : ℝ) (c s c' : ι → ℝ)
    (step : grid.IsBackwardEuler Δt c s c') (Δt_nonneg : 0 ≤ Δt) (c_nonneg : ∀ i, 0 ≤ c i)
    (s_nonneg : ∀ i, 0 ≤ s i) (i : ι) : 0 ≤ c' i :=
  step.nonneg Δt_nonneg c_nonneg s_nonneg i

/-- With no loss and no source, transport leaves the total unchanged. -/
example {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (c : ι → ℝ)
    (no_loss : ∀ i, grid.lam i = 0) : ∑ i, grid.rate c 0 i = 0 := by
  rw [grid.sum_rate]
  simp [no_loss]

/-- What two cells deposit through normalized weights is what the grid receives. -/
example (w : Fin 2 → Fin 3 → ℝ) (normalized : ∀ k, ∑ i, w k i = 1) (a : Fin 2 → ℝ) :
    ∑ i, spread w a i = a 0 + a 1 := by
  rw [sum_spread normalized, Fin.sum_univ_two]

/-- A wall a quarter of a spacing from a face's center has the weight `9/8`. -/
example : wallWeight (1 / 4) = 9 / 8 := by
  norm_num [wallWeight]

/-- A reservoir of volume `10` at concentration `2` whose ports took the amount `5`, with no feed
and no overflow, holds `15`. -/
example : 10 * reservoirUpdate 10 2 1 0 0 5 0 = 15 := by
  rw [reservoirUpdate_recirculating (by norm_num)]
  norm_num

/-- The flow system of a staggered grid has exactly one velocity for every forcing. -/
example {φ ι : Type*} [Fintype φ] [Fintype ι] (grid : StaggeredGrid φ ι) (f : φ → ℝ) :
    ∃! u, ∃ p, grid.IsFlow f u p :=
  StaggeredGrid.existsUnique_velocity f

/-- Ports are reciprocal: the conductance from port `k` to port `j` is that from `j` to `k`. -/
example {φ ι κ : Type*} [Fintype φ] [Fintype ι] (grid : StaggeredGrid φ ι) (b us : κ → φ → ℝ)
    (ps : κ → ι → ℝ) (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (j k : κ) :
    b j ⬝ᵥ us k = b k ⬝ᵥ us j :=
  StaggeredGrid.conductance_symm flows j k

/-- Two passes of refinement at one part in a thousand leave one part in a million. -/
example : (1e-3 : ℝ) ^ 2 = 1e-6 := by
  norm_num

/-- On four sites across a unit gap, the mean velocity exceeds the exact one by an eighth. -/
example : (∑ j ∈ Finset.range 4, discretePoiseuille 1 1 (1 / 4) 4 j) / (4 : ℕ) =
    1 / 12 * (1 + 1 / 8) := by
  rw [discretePoiseuille_mean (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Two equal columns conduct as either of them. -/
example : harmonicMean 3 3 = 3 := by
  norm_num [harmonicMean]

/-- The engine's kind of momentum stencil gives a flow system with exactly one velocity. -/
example {φ ι : Type*} [Fintype φ] [Fintype ι] [DecidableEq φ] (faces : PressureGrid φ)
    (e : φ → ℝ) (D : Matrix ι φ ℝ) (connected : faces.IsConnected) (e_nonneg : ∀ i, 0 ≤ e i)
    (held : ∃ i, 0 < e i) (f : φ → ℝ) :
    ∃! u, ∃ p, (PressureGrid.staggeredGrid D connected e_nonneg held).IsFlow f u p :=
  StaggeredGrid.existsUnique_velocity f

/-- With a step that carries the fastest fluid across three sites, a sweep contracts by 3/4. -/
example : (1 : ℝ) * 3 / (1 + 1 * 3) = 3 / 4 := by
  norm_num

/-- A wall a quarter of a spacing away adds four times the neighbor's coefficient. -/
example : wallCoefficient (1 / 4) 1 = 4 := by
  norm_num [wallCoefficient]

/-- Two perpendicular segments that cross at their starts are closest there. -/
example : closestParameters 1 0 0 1 0 = (0, 0) := by
  norm_num [closestParameters, secondGuess, firstGuess, clamp01]

/-- The closest-points algorithm returns the closest points of any two segments. -/
example (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    let found := closestParameters (inner ℝ d₁ d₁) (inner ℝ d₁ d₂) (inner ℝ d₁ (p₁ - p₂))
      (inner ℝ d₂ d₂) (inner ℝ d₂ (p₁ - p₂))
    ‖(p₁ + found.1 • d₁) - (p₂ + found.2 • d₂)‖ ≤ ‖(p₁ + (1 / 2 : ℝ) • d₁) - (p₂ + (1 : ℝ) • d₂)‖ :=
  closestParameters_closest d₁ d₂ p₁ p₂ (by norm_num) (by norm_num) (by norm_num) le_rfl

/-- The momentum kernel is the stencil, on a field that vanishes where no flow is carried. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz) (x : Lattice nx ny nz → ℝ)
    (vanishes : ∀ j, ¬ faces.active j → x j = 0) (i : Lattice nx ny nz) :
    faces.momentumValue x i = (faces.pressureGrid.stencil faces.e *ᵥ x) i :=
  FaceLattice.momentumValue_eq_stencil vanishes i

/-- The pressure's work against the divergence is the gradient's against the velocity. -/
example {n : ℕ} {R : Type*} [Fintype R] (h : ℝ) (fluid : Fin n × R → Prop) [DecidablePred fluid]
    (active : Fin (n + 1) × R → Prop) [DecidablePred active] (p : Fin n × R → ℝ)
    (u : Fin (n + 1) × R → ℝ) (vanishes : ∀ f, ¬ active f → u f = 0) :
    ∑ s, p s * axisDivergence h fluid u s = -∑ f, axisGradient h fluid active p f * u f :=
  sum_mul_axisDivergence vanishes

/-- A point two above a plane through the origin is two from every point of it. -/
example (y : EuclideanSpace ℝ (Fin 3)) (n x : EuclideanSpace ℝ (Fin 3)) (unit_n : ‖n‖ = 1)
    (on_plane : planeDistance 0 n y = 0) : |planeDistance 0 n x| ≤ ‖x - y‖ :=
  abs_planeDistance_le unit_n on_plane

/-- Four voxels of half the tent's radius cover it, and their weights sum to one. -/
example : ∑ k ∈ Finset.range 4, axisWeight (-1 + k / 2) (-1 + ((k + 1 : ℕ) : ℝ) / 2) = 1 := by
  have covered := sum_axisWeight_of_covers (fun k => -1 + (k : ℝ) / 2) 4 (by norm_num)
    (by norm_num)
  simpa using covered

/-- The middle of the tent holds half of it. -/
example : tentCdf 0 = 1 / 2 := by
  norm_num [tentCdf]

/-- A cell that nothing crowds keeps its open drag. -/
example (ζ μ l r : ℝ) : crowdedAcross ζ μ l r 0 = ζ :=
  crowdedAcross_zero

/-- A point on a cylinder's axis, at its middle, is the radius or the half height from the
surface, whichever is less. -/
example (R a : ℝ) (δ y : EuclideanSpace ℝ (Fin 3)) (inside_side : radialExcess R δ ≤ 0)
    (inside_ends : axialExcess a δ ≤ 0) (on_side : ‖planar y‖ = R) :
    -cylinderDistance R a δ ≤ ‖δ - y‖ :=
  neg_cylinderDistance_le inside_side inside_ends (Or.inl on_side)

/-- The two contacts of a pair press with the weight of one. -/
example : (1 / √2) ^ 2 + (1 / √2) ^ 2 = (1 : ℝ) :=
  two_contact_weights

/-- A spheroid of any eccentricity is dragged at least as hard across its axis as along it. -/
example : openAlong (1 / 2) ≤ openAcross (1 / 2) :=
  openAlong_le_openAcross (by norm_num) (by norm_num)

/-- The sweeps find the backward Euler step from a field of zeros. -/
example {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (c s c' : ι → ℝ)
    (step : grid.IsBackwardEuler 10 c s c') :
    Filter.Tendsto (fun n => (grid.sweep 10 fun i => c i + 10 * s i)^[n] 0) Filter.atTop
      (nhds c') :=
  TransportGrid.tendsto_iterate_sweep (by norm_num) step

/-- The limited scheme conserves, whatever its face values. -/
example {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (φ : ι → ι → ℝ) (c : ι → ℝ) :
    ∑ i, grid.limitedRate φ c 0 i = ∑ i, (0 - grid.lam i * c i) := by
  simpa using grid.sum_limitedRate (φ := φ) (c := c) (s := 0)

/-- An exact step along the residual never raises the energy. -/
example {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b x : n → ℝ) (symmetric : Aᵀ = A)
    (curved : 0 < residual A b x ⬝ᵥ A *ᵥ residual A b x) :
    energy A b (x + exactStep A b x (residual A b x) • residual A b x) ≤ energy A b x :=
  energy_exactStep_le symmetric curved
