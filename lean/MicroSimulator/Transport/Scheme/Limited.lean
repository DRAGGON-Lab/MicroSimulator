module

public import MicroSimulator.Transport.Scheme.FaceFlux /- TransportGrid -/
public import MicroSimulator.Transport.Scheme.Limiter /- vanLeerFaceValue -/

/-!
# The limited scheme on the grid

The first-order scheme of `FaceFlux` carries, through each face, the concentration of the site
upwind of it. The limited scheme carries a *face value* instead, which `Limiter` builds from the
upwind site, the downwind site, and the site two upwind:

  `q_ij = max(u_ij, 0) φ_ij - max(u_ji, 0) φ_ji`,

where `φ_ij` is the value the face between `i` and `j` carries when the flow runs from `i` to
`j`.

A face still carries out of one site what it carries into the other, whatever the face values
are, so the amount of solute changes only through the sources and the losses. And in a field that
is nowhere negative, a face value of the van Leer limiter lies between zero and twice its upwind
concentration, so a site loses at most twice what the first-order scheme would take through each
face.
-/

@[expose] public section

namespace MicroSimulator

namespace TransportGrid

section Definitions

variable {ι : Type*} [Fintype ι] {K : Type} [Field K] [LinearOrder K] (grid : TransportGrid ι K)
  (φ : ι → ι → K) (c s : ι → K)

/-- **The limited flux** from site `i` to site `j`, with the face values `φ`,
`q_ij = max(u_ij, 0) φ_ij - max(u_ji, 0) φ_ji`. -/
def limitedFlux (i j : ι) : K :=
  max (grid.u i j) 0 * φ i j - max (grid.u j i) 0 * φ j i

/-- **The rate of change under the limited scheme**,
`Σ_j (k_ij (c_j - c_i) - q_ij) - λ_i c_i + s_i`. -/
def limitedRate (i : ι) : K :=
  ∑ j, (grid.k i j * (c j - c i) - grid.limitedFlux φ i j) - grid.lam i * c i + s i

end Definitions

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι) {φ : ι → ι → ℝ} {c s : ι → ℝ}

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

omit [Fintype ι] in
/-- **The van Leer face values are bounded.** In a field that is nowhere negative, the limited face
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

end TransportGrid

end MicroSimulator
