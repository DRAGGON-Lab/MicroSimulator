module

public import MicroSimulator.Engine.Arithmetic /- half -/
public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Spec /- blockResidual -/

/-!
# The resolved solve

The resolved solver does not compute its answer by a fixed expression: it iterates until a test
on the residual passes. What is specified of the solve is therefore the system it solves, the
residual it measures, and, for the case the fixture holds it to, the exact answer.

*The system of flow along one axis.* The solver's system of flow along `axis` holds the pressure
correction to a linear profile that falls from one, a spacing before the first site along the
axis, to zero, a spacing past the last. Its forcing is the fall of that profile over one spacing,

  `f = 1 / ((n + 1) h)`,

at every face of the axis that carries flow, for the `n` sites and the spacing `h` of the axis,
and zero at every other face, `axisForce`. Its continuity target is zero. The system is solved
at unit viscosity.

*The residual.* The residual of an approximation `(u, p)` is `blockResidual` of `BlockSystem`
with a continuity target of zero: `f - (A u + G p)` at each face that carries flow, and
`-c D u` at each fluid site, for the scale `c` of the continuity rows. The solve stops when

  `√((Σ_faces r² + Σ_sites r²) / Σ_faces f²) ≤ τ`

for the relative tolerance `τ` it is given.

*The exact answer between two plates.* On a grid one site deep along a third axis, every site
fluid, the faces of `axis` open at its two ends and the grid's edges across the other axis,
`across`, walls, the flow does not vary along the axis, and across it is the discrete profile of
`DiscretePoiseuille`, with `G = f` and unit viscosity: at the faces of `axis` whose sites stand
`j` spacings across,

  `u = G / 2 · y (N h - y) + G h² / 8`,   `y = (j + ½) h`,

for the `N` sites and the spacing `h` across, `channelVelocity`; zero at the faces of every other
component; and a pressure correction of zero. `Flow.Kernels.Resolved.Solve.Bridge` proves that this
is `discretePoiseuille`, and the oracle checks, exactly over `ℚ`, that its residual vanishes on the
grids of the fixture.

The engine forms the system of one axis in the constructor of `ResolvedFlowSystem`, measures the
residual and tests it in `solve_refined` of `cpp/core/flow_resolved_system.hpp`, and has each
backend solve for corrections with its own `solve_resolved_system`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K]

/-- **The forcing of flow along one axis**: `1 / ((n + 1) h)` at every face of the axis that
carries flow, for the `n` sites and the spacing `h` of the axis, and zero at every other face. -/
def axisForce (grid : Grid K) (active : FaceField grid.shape Bool) (axis : Fin 3) :
    FaceField grid.shape K :=
  fun component i =>
    if component = axis ∧ active component i = true then
      1 / ((((grid.shape.dim axis : ℕ) : K) + 1) * grid.spacing axis)
    else 0

variable [OfNat K 2] [OfNat K 8]

/-- **The flow between two plates on the grid**: at a face of `axis` whose sites stand `j`
spacings across, `G / 2 · y (N h - y) + G h² / 8` with `y = (j + ½) h`, for the forcing `G` of
the axis and the `N` sites and the spacing `h` across; zero at the faces of every other
component. -/
def channelVelocity (grid : Grid K) (axis across : Fin 3) : FaceField grid.shape K :=
  fun component i =>
    if component = axis then
      let force : K := 1 / ((((grid.shape.dim axis : ℕ) : K) + 1) * grid.spacing axis)
      let h := grid.spacing across
      let y := (((Lattice.coordinate i across : ℕ) : K) + half) * h
      force / 2 * (y * (((grid.shape.dim across : ℕ) : K) * h - y)) + force * (h * h) / 8
    else 0

end Flow.Kernels

end MicroSimulator
