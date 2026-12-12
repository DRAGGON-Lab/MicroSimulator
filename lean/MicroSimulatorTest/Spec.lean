import MicroSimulator.Flow.Kernels.Resolved.Momentum.Contract
import MicroSimulator.Flow.Kernels.Resolved.Momentum.Bridge

/-!
# The specification

The statements that bind the specification of the momentum operator to the engine's layout and
to the theorems of `MomentumKernel`, used from outside the library.
-/

open MicroSimulator Flow.Kernels Engine Matrix

/-- A face is read back from its flat index. -/
example (s : Shape) (component : Fin 3) (i : s.Faces component) :
    s.faceAt (s.faceIndex component i) = some ⟨component, i⟩ :=
  s.faceAt_faceIndex component i

/-- The flat index of a face is below the number of faces. -/
example (s : Shape) (component : Fin 3) (i : s.Faces component) :
    s.faceIndex component i < s.faceTotal :=
  s.faceIndex_lt component i

/-- On buffers, the operator is the specification at every face. -/
example (grid : Grid ℚ) (buffers : MomentumBuffers ℚ) (component : Fin 3)
    (i : grid.shape.Faces component) :
    (momentumBuffer grid buffers)[grid.shape.faceIndex component i]! =
      momentum grid (faceField grid.shape buffers.input) (faceField grid.shape buffers.active)
        (faceField grid.shape buffers.present) (faceField grid.shape buffers.faceDrag)
        component i :=
  momentumBuffer_faceIndex grid buffers component i

/-- Over `ℝ`, the specification is the operator of `MomentumKernel`. -/
example {grid : Grid ℝ} {active present : FaceField grid.shape Bool}
    {faceDrag : FaceField grid.shape ℝ} (valid : IsMomentumInput grid active present faceDrag)
    (input : FaceField grid.shape ℝ) (component : Fin 3) (i : grid.shape.Faces component) :
    momentum grid input active present faceDrag component i =
      (faceLattice valid component).momentumValue (input component) i :=
  momentum_eq_momentumValue valid input component i

/-- Over `ℝ`, the specification is the stencil on fields that vanish where no flow is carried. -/
example {grid : Grid ℝ} {active present : FaceField grid.shape Bool}
    {faceDrag : FaceField grid.shape ℝ} (valid : IsMomentumInput grid active present faceDrag)
    (input : FaceField grid.shape ℝ) (component : Fin 3)
    (vanishes : ∀ j, active component j = false → input component j = 0)
    (i : grid.shape.Faces component) :
    momentum grid input active present faceDrag component i =
      ((faceLattice valid component).pressureGrid.stencil (faceLattice valid component).e
        *ᵥ input component) i :=
  momentum_eq_stencil valid input component vanishes i
