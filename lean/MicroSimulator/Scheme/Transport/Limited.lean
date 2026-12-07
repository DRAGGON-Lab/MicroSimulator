module

public import MicroSimulator.Scheme.Transport.FaceFlux /- TransportGrid -/
public import MicroSimulator.Scheme.Transport.VanLeer /- vanLeerFaceValue -/

/-!
# The limited scheme on the grid

The first-order scheme of `FaceFlux` carries, through each face, the concentration of the site
upwind of it. The limited scheme carries a *face value* instead, which `VanLeer` builds from the
upwind site, the downwind site, and the site two upwind:

  `q_ij = max(u_ij, 0) φ_ij - max(u_ji, 0) φ_ji`,

where `φ_ij` is the value the face between `i` and `j` carries when the flow runs from `i` to
`j`. The kernels compute this as the upwind flux plus a correction, the velocity times the van
Leer increment.

Two properties of the first-order scheme have to survive the change.

* *Conservation.* A face still carries out of one site what it carries into the other, whatever
  the face values are, so the amount of solute changes only through the sources and the losses.
* *Positivity.* A face value of the van Leer limiter lies between zero and twice its upwind
  concentration. A site therefore loses at most twice what the first-order scheme would take
  through each face, and an explicit step keeps concentrations from going negative when

    `Δt (Σ_j (k_ij + 2 max(u_ij, 0)) + λ_i) ≤ 1`,

  the first-order condition with the advective part doubled.

The engine computes the correction in `van_leer_correction`, in `cpp/cuda/kernels/signals.cuh`
and `cpp/metal/kernels/grid_transport.metal`, and from `van_leer_increment` in
`cpp/core/signals.cpp`.
-/

@[expose] public section

namespace MicroSimulator

namespace TransportGrid

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (φ : ι → ι → ℝ) (c s : ι → ℝ)

/-- **The limited flux** from site `i` to site `j`, with the face values `φ`,
`q_ij = max(u_ij, 0) φ_ij - max(u_ji, 0) φ_ji`. -/
def limitedFlux (i j : ι) : ℝ :=
  max (grid.u i j) 0 * φ i j - max (grid.u j i) 0 * φ j i

/-- **The rate of change under the limited scheme**,
`Σ_j (k_ij (c_j - c_i) - q_ij) - λ_i c_i + s_i`. -/
def limitedRate (i : ι) : ℝ :=
  ∑ j, (grid.k i j * (c j - c i) - grid.limitedFlux φ i j) - grid.lam i * c i + s i

/-- **What a site can lose under the limited scheme**,
`Σ_j (k_ij + 2 max(u_ij, 0)) + λ_i`. -/
def limitedLoss (i : ι) : ℝ :=
  ∑ j, (grid.k i j + 2 * max (grid.u i j) 0) + grid.lam i

variable {φ c s}

/-- A face carries out of one site what it carries into the other. -/
theorem limitedFlux_antisymm (i j : ι) : grid.limitedFlux φ i j = -grid.limitedFlux φ j i := by
  unfold limitedFlux
  ring

/-- **The limited scheme conserves.** Whatever the face values, the total changes only through
the sources and the losses. -/
theorem sum_limitedRate : ∑ i, grid.limitedRate φ c s i = ∑ i, (s i - grid.lam i * c i) := by
  have exchanged : ∑ i, ∑ j, (grid.k i j * (c j - c i) - grid.limitedFlux φ i j) = 0 := by
    apply sum_sum_eq_zero_of_antisymm
    intro i j
    rw [grid.limitedFlux_antisymm i j, grid.k_symm i j]
    ring
  have split : ∀ i, grid.limitedRate φ c s i =
      ∑ j, (grid.k i j * (c j - c i) - grid.limitedFlux φ i j) + (s i - grid.lam i * c i) := by
    intro i
    unfold limitedRate
    ring
  simp only [split, Finset.sum_add_distrib, exchanged, zero_add]

/-- **An explicit step of the limited scheme keeps concentrations from going negative**, when
every face value lies between zero and twice its upwind concentration and the step is short
enough for what a site can lose. -/
theorem limited_forwardEuler_nonneg {Δt : ℝ} (Δt_nonneg : 0 ≤ Δt) (c_nonneg : ∀ i, 0 ≤ c i)
    (s_nonneg : ∀ i, 0 ≤ s i) (φ_nonneg : ∀ i j, 0 ≤ φ i j) (φ_le : ∀ i j, φ i j ≤ 2 * c i)
    (i : ι) (stable : Δt * grid.limitedLoss i ≤ 1) :
    0 ≤ c i + Δt * grid.limitedRate φ c s i := by
  have by_face : ∀ j, -(grid.k i j + 2 * max (grid.u i j) 0) * c i ≤
      grid.k i j * (c j - c i) - grid.limitedFlux φ i j := by
    intro j
    have conducts := grid.k_nonneg i j
    have out_nonneg : 0 ≤ max (grid.u i j) 0 := le_max_right _ _
    have in_nonneg : 0 ≤ max (grid.u j i) 0 := le_max_right _ _
    have received := mul_nonneg conducts (c_nonneg j)
    have carried_in := mul_nonneg in_nonneg (φ_nonneg j i)
    have carried_out := mul_le_mul_of_nonneg_left (φ_le i j) out_nonneg
    unfold limitedFlux
    nlinarith
  have summed : -(∑ j, (grid.k i j + 2 * max (grid.u i j) 0)) * c i ≤
      ∑ j, (grid.k i j * (c j - c i) - grid.limitedFlux φ i j) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by
      have bound := by_face j
      linarith
  have rate_ge : -grid.limitedLoss i * c i ≤ grid.limitedRate φ c s i := by
    have source := s_nonneg i
    unfold limitedRate limitedLoss
    linarith
  have scaled := mul_le_mul_of_nonneg_left rate_ge Δt_nonneg
  have room : 0 ≤ (1 - Δt * grid.limitedLoss i) * c i :=
    mul_nonneg (by linarith) (c_nonneg i)
  nlinarith

omit [Fintype ι] in
/-- **The van Leer face values qualify.** In a field that is nowhere negative, the limited face
value built from any choice `far i j` of the site two upwind of the face lies between zero and
twice the upwind concentration. -/
theorem vanLeerFaceValue_bounds (far : ι → ι → ι) (c_nonneg : ∀ i, 0 ≤ c i) (i j : ι) :
    0 ≤ vanLeerFaceValue (c i) (c j) (c (far i j)) ∧
      vanLeerFaceValue (c i) (c j) (c (far i j)) ≤ 2 * c i := by
  refine ⟨?_, vanLeerFaceValue_le_two_mul (c_nonneg i) (c_nonneg (far i j))⟩
  have between := vanLeerFaceValue_mem_uIcc (upwind := c i) (downwind := c j)
    (far := c (far i j))
  rw [Set.mem_uIcc] at between
  rcases between with ⟨lower, _⟩ | ⟨lower, _⟩
  · exact (c_nonneg i).trans lower
  · exact (c_nonneg j).trans lower

/-- **An explicit step of the van Leer scheme keeps concentrations from going negative** under
the doubled condition. -/
theorem vanLeer_forwardEuler_nonneg {Δt : ℝ} (far : ι → ι → ι) (Δt_nonneg : 0 ≤ Δt)
    (c_nonneg : ∀ i, 0 ≤ c i) (s_nonneg : ∀ i, 0 ≤ s i) (i : ι)
    (stable : Δt * grid.limitedLoss i ≤ 1) :
    0 ≤ c i + Δt *
      grid.limitedRate (fun i j => vanLeerFaceValue (c i) (c j) (c (far i j))) c s i :=
  grid.limited_forwardEuler_nonneg Δt_nonneg c_nonneg s_nonneg
    (fun i j => (vanLeerFaceValue_bounds far c_nonneg i j).1)
    (fun i j => (vanLeerFaceValue_bounds far c_nonneg i j).2) i stable

end TransportGrid

end MicroSimulator
