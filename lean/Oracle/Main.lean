import Oracle.Flow.Gradient
import Oracle.Flow.Divergence
import Oracle.Flow.Convection
import Oracle.Flow.BlockOperator
import Oracle.Flow.BlockSystem
import Oracle.Flow.SolveContract
import Oracle.Flow.Momentum
import Oracle.Flow.WallShear
import Oracle.Flow.InertialStep
import Oracle.Flow.TwoStep
import Oracle.Flow.PortSchedule
import Oracle.Flow.Ports
import Oracle.Flow.PortElimination
import Oracle.Flow.DepthOperator
import Oracle.Flow.DepthVelocity
import Oracle.Flow.DepthScatter
import Oracle.Flow.PressureOperator
import Oracle.Flow.Assembly
import Oracle.Drift.Rates
import Oracle.Drift.DriftAdvance

/-!
# The oracle

Writes the fixtures that hold the engine's kernels to the specification, each a JSON file in
`tests/spec/` of the repository at the path its `Fixture` names. A fixture is added by writing
its module under `Oracle/` and adding it to `fixtures` below.

  `lake build Oracle && lake env lean --run Oracle/Main.lean ../tests/spec`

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
    | IO.eprintln "usage: lake env lean --run Oracle/Main.lean <directory>"
      return 2
  for fixture in Oracle.fixtures do
    match fixture.json with
    | .error reason =>
      IO.eprintln s!"{fixture.path}: {reason}"
      return 1
    | .ok json =>
      let path : System.FilePath := directory / fixture.path
      if let some parent := path.parent then IO.FS.createDirAll parent
      IO.FS.writeFile path (json.pretty 100 ++ "\n")
      IO.println s!"wrote {path}"
  return 0
