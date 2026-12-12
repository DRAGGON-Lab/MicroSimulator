import Oracle.Flow.Resolved.Gradient
import Oracle.Flow.Resolved.Divergence
import Oracle.Flow.Resolved.Convection
import Oracle.Flow.Resolved.BlockOperator
import Oracle.Flow.Resolved.BlockSystem
import Oracle.Flow.Resolved.Solve
import Oracle.Flow.Resolved.Momentum
import Oracle.Flow.Resolved.WallShear
import Oracle.Flow.Inertial.Step
import Oracle.Flow.Inertial.TwoStep
import Oracle.Flow.Ports.Schedule
import Oracle.Flow.Ports.Combination
import Oracle.Flow.Ports.Elimination
import Oracle.Flow.Ports.Superposition
import Oracle.Flow.Depth.Operator
import Oracle.Flow.Depth.Velocity
import Oracle.Flow.Depth.Scatter
import Oracle.Flow.Resolved.PressureOperator
import Oracle.Flow.Resolved.Assembly
import Oracle.Flow.Drift.Rates
import Oracle.Flow.Drift.Advance

/-!
# The oracle

Writes the fixtures that hold the engine's kernels to the specification, each a JSON file in
`tests/spec/` of the repository at the path its `Fixture` names. A fixture is added by writing
its module under `Oracle/` and adding it to `fixtures` below.

  `lake exe oracle ../tests/spec`

writes every fixture, from `lean/`.
-/

namespace Oracle

/-- Every fixture. -/
def fixtures : List Fixture := [
  momentumFixture,
  gradientFixture,
  divergenceFixture,
  convectionFixture,
  wallShearFixture,
  blockOperatorFixture,
  forceFixture,
  solveFixture,
  inertialStepFixture,
  twoStepFixture,
  portScheduleFixture,
  portFlowFixture,
  portEliminationFixture,
  portSuperpositionFixture,
  depthOperatorFixture,
  depthVelocityFixture,
  depthScatterFixture,
  pressureOperatorFixture,
  assemblyFixture,
  ratesFixture,
  advanceFixture]

end Oracle

/-- Writes every fixture into the directory it is given. -/
def main (arguments : List String) : IO UInt32 := do
  let [directory] := arguments
    | IO.eprintln "usage: lake exe oracle <directory>"
      return 2
  for fixture in Oracle.fixtures do
    match fixture.json with
    | .error reason =>
      IO.eprintln s!"{fixture.path}: {reason}"
      return 1
    | .ok json =>
      let path : System.FilePath := directory / fixture.path
      if let some parent := path.parent then IO.FS.createDirAll parent
      IO.FS.writeFile path (Oracle.render json ++ "\n")
      IO.println s!"wrote {path}"
  return 0
