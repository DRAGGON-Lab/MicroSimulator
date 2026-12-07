module

public import MicroSimulator.Model.Growth.LoadResponse /- LoadResponse and its three responses -/
public import MicroSimulator.Model.Growth.YieldingLength /- lengthUnderLoad, compression -/
public import MicroSimulator.Scheme.Contact.AssembledProblem /- assembledProblem and its gap -/

/-!
# Growth under load

A cell in the contact step holds two numbers, its length `l` and its *compression* `C`, and its
*length at rest* is their sum `R = l + C`. Over a substep of length `dt` in which the solve finds
the axial load `F` on the cell, the step writes back a new length and a new compression. This
module states that update as the kernels compute it and proves what it does to `R` and to `l`.

## The growth factor

The solve multiplies the nominal elongation rate of a cell by a factor of its load, under one of
three laws, tested in this order.

* *Exponential.* `exp(-s max(F, 0))` for the sensitivity `s`.
* *Linear.* `clamp(1 - (F - F_free) / (F_stall - F_free), 0, 1)`.
* *None.* `1`.

The module proves that under each law the factor lies between zero and one at every load,
tensile loads included, that it never increases with the load, that it is one at every load up to
zero, and that it is continuous. So each law is a `LoadResponse`, `contactGrowthResponse`, and
the theorems of that module and of `Complementarity` hold for the kernel's factor. The linear law
is the linear response of `LoadResponse` at every load, and it is zero exactly at and beyond the
stall load. The exponential law is the exponential response at every load that is not negative.
At a tensile load the two differ: the kernel holds the factor at one, and `e^{-sF}` exceeds one.
The solve never forms a tensile load, because a row with a lever only pushes.

The hypotheses are those the host checks before a step: the sensitivity is not negative, the
free load is not negative, and the stall load exceeds the free load.

## The substep

With axial compliance `a = 1 / K`, the step gives the cell the rate of yield and the held load

  `e = a R / dt`,   `held = C / (a R)`,

and the solve changes its length at the rate

  `l' = growth(F) - e (F - held)`,   `growth(F) = ρ f(F)` if `ρ > 0`, and `ρ` otherwise,

for the nominal rate `ρ`, the cell's growth rate times its length at rest as the whole step
began. A cell that shrinks is not slowed by its load. When the substep is accepted the step
writes

  `l ← l + dt l'`,   `R ← R + dt (l' + e (F - held))`,   `C ← max(R - l, 0)`.

For a substep with a length, a positive compliance, and a positive length at rest, the module
proves the following, all exactly.

* The length at rest advances by the growth alone, `R ← R + dt growth(F)`, for a load that is
  not negative. With a rate and a factor that are not negative it never decreases; with a factor
  of at most one it gains at most `dt ρ`; and where the factor is zero it does not change.
* The compression becomes `a R F = R F / K`, with the length at rest of the substep's start.
* The length becomes `R + dt growth(F) - R F / K`. Its change is the growth term less the elastic
  term, `dt growth(F) - dt e (F - held)`, and the elastic term is the change of the compression.
  These are the two terms `Rows` puts in the gap of a row, so the gap the solve drives to zero is
  the gap of the lengths the step writes back.
* Against the law of `YieldingLength` at the new length at rest, the length written is longer by

    `dt growth(F) F / K`:

  what the substep adds to the length at rest is not compressed in that substep. The remainder
  is zero for a cell that bears no load and for a cell that does not grow. The load the new
  compression holds is accordingly `F R / (R + dt growth(F))`, a little less than `F`.
* A cell freed of its load has its length at rest and no compression after the substep.
* Under a tensile load the compression is held at zero, and the length at rest the step keeps is
  the stretched length, `R + dt growth(F) - a R F`.
* The state repeats from one substep to the next exactly when the cell does not grow and its
  compression is what the load presses out, `C = R F / K`; its length is then `R (1 - F / K)`.

## A rod between two walls

The module idealizes one case: a cell whose two caps touch two walls along its axis, with nothing
else moving it. Each wall is a row with the lever one half, no torque, and the wall's compliance
`c`. With the linear law, a held load equal to the stall load, and offsets `-c F_stall`, the
multipliers `F_stall` on both rows solve the contact problem the engine assembles, and with a
positive compliance nothing else does. The rod at rest therefore carries the stall load, overlaps
each wall by `c F_stall`, is compressed by `R F_stall / K`, and has the length
`R (1 - F_stall / K)`. The rows are stated directly and not through `stepMakeRow`.

## What is not stated

The step refuses a move that would leave a length negative or not finite, and tries the substep
again at half its length or less. The rounding of binary32 is not modeled.

The engine computes the factor in `contact_growth_factor` and the rate of change of a length in
`contact_respond_body`, in `cpp/cpu/kernels/contact_solve.hpp`,
`cpp/cuda/kernels/contact_solve.cuh`, and `cpp/metal/kernels/contact_solve.metal`; the rate of
yield and the held load in `step_bodies`, the new length in `step_move`, and the new length at
rest and compression in `step_accept`, in `cpp/cpu/kernels/contact_step.hpp`,
`cpp/cuda/kernels/contact_step.cuh`, and `cpp/metal/kernels/contact_step_kernels.metal`. The host
states the factor a second time as `growth_load_factor` and checks its parameters in
`validate_growth_load_response`, in `cpp/core/contact_dynamics.cpp`. The three backends hold the
same arithmetic. CUDA clamps the linear law with the lower bound first, which over the reals is
the same number.
-/

@[expose] public section

open Matrix Real
open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ## The growth factor -/

/-- **The laws by which load slows elongation.** The engine holds them as the constants
`growth_load_law_none`, `growth_load_law_exponential`, and `growth_load_law_linear`. -/
inductive GrowthLoadLaw where
  /-- elongation ignores load -/
  | none
  /-- elongation falls exponentially with load -/
  | exponential
  /-- elongation falls in a straight line from the free load to the stall load -/
  | linear
  deriving DecidableEq

/-- **The factor by which an axial load slows elongation.** The engine computes it as
`contact_growth_factor`, which tests for the exponential law, then for the linear law, and
returns one otherwise. -/
noncomputable def contactGrowthFactor (law : GrowthLoadLaw)
    (sensitivity freeLoad stallLoad load : ℝ) : ℝ :=
  if law = .exponential then exp (-sensitivity * (if 0 < load then load else 0))
  else if law = .linear then
    max 0 (min (1 - (load - freeLoad) / (stallLoad - freeLoad)) 1)
  else 1

variable {law : GrowthLoadLaw} {sensitivity freeLoad stallLoad load : ℝ}

/-- Without a law the factor is one. -/
theorem contactGrowthFactor_none :
    contactGrowthFactor .none sensitivity freeLoad stallLoad load = 1 :=
  rfl

/-- The exponential law, with the load held at zero from below as a maximum. -/
theorem contactGrowthFactor_exponential :
    contactGrowthFactor .exponential sensitivity freeLoad stallLoad load =
      exp (-sensitivity * max load 0) := by
  change exp (-sensitivity * (if 0 < load then load else 0)) = _
  split_ifs with pressed
  · rw [max_eq_left pressed.le]
  · rw [max_eq_right (not_lt.mp pressed)]

/-- The linear law, as the kernel's clamp. -/
theorem contactGrowthFactor_linear :
    contactGrowthFactor .linear sensitivity freeLoad stallLoad load =
      max 0 (min (1 - (load - freeLoad) / (stallLoad - freeLoad)) 1) :=
  rfl

/-- **Load never reverses growth**: the factor is not negative, under every law and at every
load. With `contactGrowthFactor_le_one` it is what bounds the growth of a substep. -/
theorem contactGrowthFactor_nonneg :
    0 ≤ contactGrowthFactor law sensitivity freeLoad stallLoad load := by
  cases law
  · exact zero_le_one
  · rw [contactGrowthFactor_exponential]
    exact (exp_pos _).le
  · exact le_max_left _ _

/-- **Load never speeds growth**: the factor is at most one, under every law and at every load,
a tensile load included. -/
theorem contactGrowthFactor_le_one (sensitivity_nonneg : 0 ≤ sensitivity) :
    contactGrowthFactor law sensitivity freeLoad stallLoad load ≤ 1 := by
  cases law
  · exact le_rfl
  · rw [contactGrowthFactor_exponential]
    exact exp_le_one_iff.mpr
      (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg sensitivity_nonneg (le_max_right _ _)))
  · exact max_le zero_le_one (min_le_right _ _)

/-- **A heavier load never gives faster growth**: the factor does not increase, over all loads.
It is what makes the potential of the law concave and the energy of the contact problem
convex. -/
theorem antitone_contactGrowthFactor (sensitivity_nonneg : 0 ≤ sensitivity)
    (free_lt_stall : freeLoad < stallLoad) :
    Antitone (contactGrowthFactor law sensitivity freeLoad stallLoad) := by
  intro load load' load_le
  cases law
  · exact le_rfl
  · rw [contactGrowthFactor_exponential, contactGrowthFactor_exponential]
    apply exp_le_exp.mpr
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max_right 0 load_le) sensitivity_nonneg)
  · have range_pos : 0 < stallLoad - freeLoad := sub_pos.mpr free_lt_stall
    have ratio_le : (load - freeLoad) / (stallLoad - freeLoad)
        ≤ (load' - freeLoad) / (stallLoad - freeLoad) :=
      div_le_div_of_nonneg_right (by linarith) range_pos.le
    exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)

/-- **Up to the free load the linear law leaves elongation unhindered.** -/
theorem contactGrowthFactor_linear_of_le_free (free_lt_stall : freeLoad < stallLoad)
    (load_le_free : load ≤ freeLoad) :
    contactGrowthFactor .linear sensitivity freeLoad stallLoad load = 1 := by
  have range_pos : 0 < stallLoad - freeLoad := sub_pos.mpr free_lt_stall
  have ratio_nonpos : (load - freeLoad) / (stallLoad - freeLoad) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) range_pos.le
  rw [contactGrowthFactor_linear, min_eq_right (by linarith), max_eq_right zero_le_one]

/-- **A cell that nothing presses grows at its nominal rate**: the factor is one at zero load and
at every tensile load, under every law. -/
theorem contactGrowthFactor_of_nonpos (free_nonneg : 0 ≤ freeLoad)
    (free_lt_stall : freeLoad < stallLoad) (load_nonpos : load ≤ 0) :
    contactGrowthFactor law sensitivity freeLoad stallLoad load = 1 := by
  cases law
  · rfl
  · rw [contactGrowthFactor_exponential, max_eq_right load_nonpos, mul_zero, exp_zero]
  · exact contactGrowthFactor_linear_of_le_free free_lt_stall (load_nonpos.trans free_nonneg)

/-- **The linear law of the kernel is the linear response**, at every load. -/
theorem contactGrowthFactor_linear_eq (free_lt_stall : freeLoad < stallLoad) :
    contactGrowthFactor .linear sensitivity freeLoad stallLoad load =
      LoadResponse.linear freeLoad stallLoad free_lt_stall load := by
  have range_ne : stallLoad - freeLoad ≠ 0 := (sub_pos.mpr free_lt_stall).ne'
  have ratio : 1 - (load - freeLoad) / (stallLoad - freeLoad) =
      (stallLoad - load) / (stallLoad - freeLoad) := by
    field_simp
    ring
  change max 0 (min (1 - (load - freeLoad) / (stallLoad - freeLoad)) 1) =
    max 0 (min 1 ((stallLoad - load) / (stallLoad - freeLoad)))
  rw [ratio, min_comm]

/-- **Under the linear law elongation stops exactly at and beyond the stall load.** -/
theorem contactGrowthFactor_linear_eq_zero_iff (free_lt_stall : freeLoad < stallLoad) :
    contactGrowthFactor .linear sensitivity freeLoad stallLoad load = 0 ↔ stallLoad ≤ load := by
  rw [contactGrowthFactor_linear_eq free_lt_stall]
  exact LoadResponse.linear_eq_zero_iff free_lt_stall

/-- **The exponential law of the kernel is the exponential response**, at every load that is not
negative. -/
theorem contactGrowthFactor_exponential_eq (sensitivity_nonneg : 0 ≤ sensitivity)
    (load_nonneg : 0 ≤ load) :
    contactGrowthFactor .exponential sensitivity freeLoad stallLoad load =
      LoadResponse.exponential sensitivity sensitivity_nonneg load := by
  rw [contactGrowthFactor_exponential, max_eq_left load_nonneg, neg_mul]
  rfl

/-- **Under a tensile load the kernel's exponential law is below the exponential response**: the
kernel holds the factor at one, and `e^{-sF}` exceeds one. The two agree wherever the solve
evaluates them, because it forms no tensile load. -/
theorem contactGrowthFactor_exponential_lt (sensitivity_pos : 0 < sensitivity)
    (load_neg : load < 0) :
    contactGrowthFactor .exponential sensitivity freeLoad stallLoad load <
      LoadResponse.exponential sensitivity sensitivity_pos.le load := by
  rw [contactGrowthFactor_exponential, max_eq_right load_neg.le, mul_zero, exp_zero]
  exact one_lt_exp_iff.mpr (neg_pos.mpr (mul_neg_of_pos_of_neg sensitivity_pos load_neg))

/-- **The exponential law never stalls.** -/
theorem contactGrowthFactor_exponential_pos :
    0 < contactGrowthFactor .exponential sensitivity freeLoad stallLoad load := by
  rw [contactGrowthFactor_exponential]
  exact exp_pos _

/-- **The factor is continuous in the load**, under every law. It is the hypothesis under which
the contact problem has a solution. -/
theorem continuous_contactGrowthFactor :
    Continuous (contactGrowthFactor law sensitivity freeLoad stallLoad) := by
  cases law
  · exact continuous_const
  · have exponential : contactGrowthFactor .exponential sensitivity freeLoad stallLoad =
        fun load => exp (-sensitivity * max load 0) :=
      funext fun _ => contactGrowthFactor_exponential
    rw [exponential]
    exact continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
  · exact continuous_const.max
      ((continuous_const.sub ((continuous_id.sub continuous_const).div_const _)).min
        continuous_const)

/-- **Each law of the kernel is a load response**, for a sensitivity that is not negative and a
stall load above the free load. Its function is `contactGrowthFactor`, so the theorems of
`LoadResponse` and of `Complementarity` are about the factor the solve applies. -/
noncomputable def contactGrowthResponse (law : GrowthLoadLaw)
    (sensitivity freeLoad stallLoad : ℝ) (sensitivity_nonneg : 0 ≤ sensitivity)
    (free_lt_stall : freeLoad < stallLoad) : LoadResponse where
  toFun := contactGrowthFactor law sensitivity freeLoad stallLoad
  antitone := (antitone_contactGrowthFactor sensitivity_nonneg free_lt_stall).antitoneOn _
  nonneg _ _ := contactGrowthFactor_nonneg
  le_one _ _ := contactGrowthFactor_le_one sensitivity_nonneg

/-- **The potential of each law is concave**, which is what makes the energy the solve
minimizes convex. -/
theorem concaveOn_W_contactGrowthResponse (sensitivity_nonneg : 0 ≤ sensitivity)
    (free_lt_stall : freeLoad < stallLoad) :
    ConcaveOn ℝ (Set.Ici 0)
      (contactGrowthResponse law sensitivity freeLoad stallLoad sensitivity_nonneg
        free_lt_stall).W :=
  LoadResponse.concaveOn_W _

section Assembled

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {rows : ι → ContactRow κ}
  {bodies : κ → ContactBody} {dt : ℝ} {system : IsContactSystem rows bodies dt}

/-- **The gap of the assembled problem is the gap the solve computes with the kernel's factor**,
at every vector of multipliers. -/
theorem gap_assembledProblem_contactGrowthFactor (sensitivity_nonneg : 0 ≤ sensitivity)
    (free_lt_stall : freeLoad < stallLoad) (g : ι → ℝ) (j : ι) :
    (assembledProblem rows bodies
      (contactGrowthResponse law sensitivity freeLoad stallLoad sensitivity_nonneg free_lt_stall)
      dt system).gap g j =
      contactRowGap (rows j)
        (fun b => contactRespondBody rows (bodies b)
          (contactGrowthFactor law sensitivity freeLoad stallLoad) g b) (g j) dt :=
  gap_assembledProblem g j

/-- **Under each law of the kernel the engine's problem has exactly one solution**, where every
row is a spring. -/
theorem existsUnique_isSolution_contactGrowthResponse (sensitivity_nonneg : 0 ≤ sensitivity)
    (free_lt_stall : freeLoad < stallLoad) (springs : ∀ j, 0 < (rows j).compliance) :
    ∃! g, (assembledProblem rows bodies
      (contactGrowthResponse law sensitivity freeLoad stallLoad sensitivity_nonneg free_lt_stall)
      dt system).IsSolution g :=
  existsUnique_isSolution_assembledProblem continuous_contactGrowthFactor.continuousOn springs

end Assembled

/-! ## The rate at which a length changes -/

/-- **The rate at which a cell's length at rest grows** under the load `load`: the nominal rate
times the factor of the load where the cell elongates, and the nominal rate itself where it
shrinks. The engine computes it within `contact_respond_body`. -/
noncomputable def contactGrowthRate (nominal : ℝ) (factor : ℝ → ℝ) (load : ℝ) : ℝ :=
  if 0 < nominal then nominal * factor load else nominal

/-- **The rate at which a cell's length changes**: its growth less what its length yields to the
load beyond the load its compression holds. The engine computes it within
`contact_respond_body`. -/
noncomputable def contactLengthRate (nominal : ℝ) (factor : ℝ → ℝ) (elastic held load : ℝ) : ℝ :=
  contactGrowthRate nominal factor load - elastic * (load - held)

/-- **The rate of yield of a cell**, `a (l + C) / dt` for the axial compliance `a`: how fast its
length gives way per unit of load over the substep. The engine computes it within
`step_bodies`. -/
noncomputable def stepElastic (axialCompliance l compression dt : ℝ) : ℝ :=
  if 0 < dt then axialCompliance * (l + compression) / dt else 0

/-- **The load a cell's compression holds**, `C / (a (l + C))`. The engine computes it within
`step_bodies`. -/
noncomputable def stepHeld (axialCompliance l compression : ℝ) : ℝ :=
  if 0 < axialCompliance * (l + compression) then
    compression / (axialCompliance * (l + compression))
  else 0

/-- **The length a move gives a cell**, `l + l' dt`. The engine computes it within
`step_move`. -/
def stepMoveLength (l rate dt : ℝ) : ℝ :=
  l + rate * dt

/-- **The growth an accepted substep found**: the rate at which the length changed, with what
the length yielded added back. The engine computes it within `step_accept`. -/
def stepAcceptGrown (rate elastic held load : ℝ) : ℝ :=
  rate + elastic * (load - held)

/-- **The length at rest after an accepted substep.** The engine computes it within
`step_accept`. -/
def stepAcceptRest (l compression grown dt : ℝ) : ℝ :=
  l + compression + dt * grown

/-- **The compression after an accepted substep**: what the length at rest has over the length,
and never less than zero. The engine computes it within `step_accept`. -/
noncomputable def stepAcceptCompression (rest trial : ℝ) : ℝ :=
  if 0 < rest - trial then rest - trial else 0

variable {nominal yieldRate heldLoad dt axialCompliance : ℝ} {factor : ℝ → ℝ}

/-- **The growth of a cell that elongates is not negative**, where the factor is not. -/
theorem contactGrowthRate_nonneg (nominal_nonneg : 0 ≤ nominal)
    (factor_nonneg : 0 ≤ factor load) : 0 ≤ contactGrowthRate nominal factor load := by
  unfold contactGrowthRate
  split_ifs
  · exact mul_nonneg nominal_nonneg factor_nonneg
  · exact nominal_nonneg

/-- **A cell grows no faster than its nominal rate**, where the factor is at most one. -/
theorem contactGrowthRate_le (nominal_nonneg : 0 ≤ nominal) (factor_le_one : factor load ≤ 1) :
    contactGrowthRate nominal factor load ≤ nominal := by
  unfold contactGrowthRate
  split_ifs
  · exact mul_le_of_le_one_right nominal_nonneg factor_le_one
  · exact le_rfl

/-- **A stalled cell does not grow.** -/
theorem contactGrowthRate_of_stalled (nominal_nonneg : 0 ≤ nominal) (stalled : factor load = 0) :
    contactGrowthRate nominal factor load = 0 := by
  unfold contactGrowthRate
  split_ifs with elongates
  · rw [stalled, mul_zero]
  · exact le_antisymm (not_lt.mp elongates) nominal_nonneg

/-- **Shrinkage is never scaled**: a cell whose nominal rate is not positive changes its length
at rest at that rate whatever its load. -/
theorem contactGrowthRate_of_nonpos (nominal_nonpos : nominal ≤ 0) :
    contactGrowthRate nominal factor load = nominal := by
  unfold contactGrowthRate
  split_ifs with elongates
  · exact absurd elongates (not_lt.mpr nominal_nonpos)
  · rfl

/-- **Under the linear law a cell that elongates stops growing exactly at and beyond the stall
load.** -/
theorem contactGrowthRate_linear_eq_zero_iff (nominal_pos : 0 < nominal)
    (free_lt_stall : freeLoad < stallLoad) :
    contactGrowthRate nominal (contactGrowthFactor .linear sensitivity freeLoad stallLoad) load
      = 0 ↔ stallLoad ≤ load := by
  unfold contactGrowthRate
  split_ifs
  rw [mul_eq_zero, contactGrowthFactor_linear_eq_zero_iff free_lt_stall]
  exact or_iff_right nominal_pos.ne'

/-- **The growth an accepted substep finds is the growth the solve applied**, exactly: adding
back what the length yielded leaves the nominal rate times the factor of the load. -/
theorem stepAcceptGrown_contactLengthRate :
    stepAcceptGrown (contactLengthRate nominal factor yieldRate heldLoad load) yieldRate heldLoad
        load =
      contactGrowthRate nominal factor load := by
  unfold stepAcceptGrown contactLengthRate
  ring

/-- The compression an accepted substep keeps is the larger of the difference and zero. -/
theorem stepAcceptCompression_eq_max (rest trial : ℝ) :
    stepAcceptCompression rest trial = max (rest - trial) 0 := by
  unfold stepAcceptCompression
  split_ifs with compressed
  · rw [max_eq_left compressed.le]
  · rw [max_eq_right (not_lt.mp compressed)]

section Bodies

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] {cell : StepCell}
  {growthRate restLength compression : ℝ} {driftLinear driftAngular : ℝ³} {fluid : FluidDrag}
  {fixed : Bool}

/-- **The nominal rate of a body** is the growth rate times the length at rest as the step
began. -/
theorem stepBodies_nominal :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).nominal = growthRate * restLength := by
  cases fixed <;> rfl

/-- **The rate of yield of a body** is `stepElastic` at the cell's length and compression. -/
theorem stepBodies_elastic :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).elastic = stepElastic axialCompliance cell.l compression dt := by
  cases fixed <;> rfl

/-- **The load a body holds** is `stepHeld` at the cell's length and compression. -/
theorem stepBodies_held :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).held = stepHeld axialCompliance cell.l compression := by
  cases fixed <;> rfl

/-- **The rate at which the solve changes a cell's length** is `contactLengthRate` at the load
the rows scatter to the cell. -/
theorem lengthRate_contactRespondBody_eq (rows : ι → ContactRow κ) (body : ContactBody)
    (factor : ℝ → ℝ) (g : ι → ℝ) (b : κ) :
    (contactRespondBody rows body factor g b).lengthRate =
      contactLengthRate body.nominal factor body.elastic body.held (contactLoad rows g b) :=
  rfl

end Bodies

/-! ## The substep -/

/-- **The length of a cell as the contact step holds it**: its length and its compression. The
kernels hold the length as the fourth component of the cell's center and the compression as the
third component of its rates. -/
@[ext]
structure LoadedLength where
  /-- `l`, the length of the centerline -/
  l : ℝ
  /-- `C`, what the load has pressed out of the length at rest -/
  compression : ℝ

namespace LoadedLength

variable (s : LoadedLength)

/-- **The length at rest**, `R = l + C`. -/
def rest : ℝ :=
  s.l + s.compression

/-- **The rate of yield** of the cell over a substep of length `dt`, as `step_bodies` sets it. -/
noncomputable def elastic (axialCompliance dt : ℝ) : ℝ :=
  stepElastic axialCompliance s.l s.compression dt

/-- **The load the compression holds** as a substep begins, as `step_bodies` sets it. -/
noncomputable def held (axialCompliance : ℝ) : ℝ :=
  stepHeld axialCompliance s.l s.compression

/-- **The rate at which the solve changes the length** under the load `load`. -/
noncomputable def rate (axialCompliance dt nominal : ℝ) (factor : ℝ → ℝ) (load : ℝ) : ℝ :=
  contactLengthRate nominal factor (s.elastic axialCompliance dt) (s.held axialCompliance) load

/-- **An accepted substep**, of length `dt`, in which the solve found the load `load` on the
cell: the length moved at the rate of the solve, and the compression left over it by the length
at rest. The engine computes the first in `step_move` and the second in `step_accept`. -/
noncomputable def step (axialCompliance dt nominal : ℝ) (factor : ℝ → ℝ) (load : ℝ) :
    LoadedLength where
  l := stepMoveLength s.l (s.rate axialCompliance dt nominal factor load) dt
  compression :=
    stepAcceptCompression
      (stepAcceptRest s.l s.compression
        (stepAcceptGrown (s.rate axialCompliance dt nominal factor load)
          (s.elastic axialCompliance dt) (s.held axialCompliance) load) dt)
      (stepMoveLength s.l (s.rate axialCompliance dt nominal factor load) dt)

variable {s}

/-- **Over a substep a unit of load presses `a R` out of the length**: the rate of yield times
the substep is the compliance of the length at rest. -/
theorem dt_mul_elastic (dt_pos : 0 < dt) :
    dt * s.elastic axialCompliance dt = axialCompliance * s.rest := by
  unfold elastic stepElastic rest
  split_ifs
  field_simp

/-- **The held load is the load that presses out the compression**, `a R held = C`. -/
theorem compliance_mul_rest_mul_held (yields : 0 < axialCompliance * s.rest) :
    axialCompliance * s.rest * s.held axialCompliance = s.compression := by
  have yields' : 0 < axialCompliance * (s.l + s.compression) := yields
  unfold held stepHeld
  split_ifs
  exact mul_div_cancel₀ _ yields.ne'

/-- **The held load is the load at which the length is the yielding length**: every state the
step holds satisfies `l = R (1 - held / K)`. -/
theorem lengthUnderLoad_held (yields : 0 < axialCompliance * s.rest) :
    lengthUnderLoad s.rest (s.held axialCompliance) axialCompliance⁻¹ = s.l := by
  have holds := compliance_mul_rest_mul_held yields
  unfold lengthUnderLoad
  rw [div_inv_eq_mul]
  unfold rest at holds ⊢
  linarith

/-- **A compression of `a R F` holds the load `F`.** -/
theorem held_eq_of_compression_eq (yields : 0 < axialCompliance * s.rest)
    (pressed : s.compression = axialCompliance * s.rest * load) :
    s.held axialCompliance = load := by
  have holds := compliance_mul_rest_mul_held yields
  rw [pressed] at holds
  exact mul_left_cancel₀ yields.ne' holds

/-- **The length an accepted substep writes**, `R + dt growth(F) - a R F`, at every load. -/
theorem l_step (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) :
    (s.step axialCompliance dt nominal factor load).l =
      s.rest + dt * contactGrowthRate nominal factor load - axialCompliance * s.rest * load := by
  have yield := dt_mul_elastic (s := s) (axialCompliance := axialCompliance) dt_pos
  have holds := compliance_mul_rest_mul_held yields
  change s.l + (contactGrowthRate nominal factor load
    - s.elastic axialCompliance dt * (load - s.held axialCompliance)) * dt = _
  unfold rest at yield holds ⊢
  linear_combination (s.held axialCompliance - load) * yield + holds

/-- **The compression an accepted substep writes**, `max(a R F, 0)`, at every load: what the
load presses out of the length at rest the substep began with. -/
theorem compression_step (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) :
    (s.step axialCompliance dt nominal factor load).compression =
      max (axialCompliance * s.rest * load) 0 := by
  have yield := dt_mul_elastic (s := s) (axialCompliance := axialCompliance) dt_pos
  have holds := compliance_mul_rest_mul_held yields
  have left_over : stepAcceptRest s.l s.compression
      (stepAcceptGrown (s.rate axialCompliance dt nominal factor load)
        (s.elastic axialCompliance dt) (s.held axialCompliance) load) dt
      - stepMoveLength s.l (s.rate axialCompliance dt nominal factor load) dt =
      axialCompliance * s.rest * load := by
    unfold stepAcceptRest stepAcceptGrown stepMoveLength
    unfold rest at yield holds ⊢
    linear_combination (load - s.held axialCompliance) * yield - holds
  change stepAcceptCompression _ _ = _
  rw [stepAcceptCompression_eq_max, left_over]

/-- **The length at rest advances by the growth alone**, `R + dt growth(F)`, under a load that
is not negative: the elastic term moves length between the cell's length and its compression and
leaves their sum. -/
theorem rest_step (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) :
    (s.step axialCompliance dt nominal factor load).rest =
      s.rest + dt * contactGrowthRate nominal factor load := by
  have pressed : 0 ≤ axialCompliance * s.rest * load := mul_nonneg yields.le load_nonneg
  change (s.step axialCompliance dt nominal factor load).l
    + (s.step axialCompliance dt nominal factor load).compression = _
  rw [l_step dt_pos yields, compression_step dt_pos yields, max_eq_left pressed]
  ring

/-- **Under a tensile load the compression is held at zero**, and the length at rest the step
keeps is the stretched length, beyond `R + dt growth(F)` by `-a R F`. The solve forms no tensile
load, so this is what the clamp of `step_accept` would do and not what a step does. -/
theorem rest_step_of_nonpos (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonpos : load ≤ 0) :
    (s.step axialCompliance dt nominal factor load).rest =
      s.rest + dt * contactGrowthRate nominal factor load - axialCompliance * s.rest * load := by
  have pulled : axialCompliance * s.rest * load ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos yields.le load_nonpos
  change (s.step axialCompliance dt nominal factor load).l
    + (s.step axialCompliance dt nominal factor load).compression = _
  rw [l_step dt_pos yields, compression_step dt_pos yields, max_eq_right pulled, add_zero]

/-- **Growth never reverses**: over a substep the length at rest of a cell that elongates does
not decrease. -/
theorem rest_le_rest_step (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) (nominal_nonneg : 0 ≤ nominal) (factor_nonneg : 0 ≤ factor load) :
    s.rest ≤ (s.step axialCompliance dt nominal factor load).rest := by
  rw [rest_step dt_pos yields load_nonneg]
  exact le_add_of_nonneg_right
    (mul_nonneg dt_pos.le (contactGrowthRate_nonneg nominal_nonneg factor_nonneg))

/-- **Growth never exceeds the nominal rate**: over a substep the length at rest gains at most
`dt` times the nominal rate. -/
theorem rest_step_le (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) (nominal_nonneg : 0 ≤ nominal) (factor_le_one : factor load ≤ 1) :
    (s.step axialCompliance dt nominal factor load).rest ≤ s.rest + dt * nominal := by
  rw [rest_step dt_pos yields load_nonneg]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (contactGrowthRate_le nominal_nonneg factor_le_one) dt_pos.le) _

/-- **A stalled cell's length at rest does not change.** -/
theorem rest_step_of_stalled (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) (nominal_nonneg : 0 ≤ nominal) (stalled : factor load = 0) :
    (s.step axialCompliance dt nominal factor load).rest = s.rest := by
  rw [rest_step dt_pos yields load_nonneg, contactGrowthRate_of_stalled nominal_nonneg stalled,
    mul_zero, add_zero]

/-- **Under each law of the kernel the length at rest of a cell that elongates neither decreases
nor gains more than `dt` times the nominal rate.** It is the bound on the growth of a substep
with no hypothesis on the law but those the host checks. -/
theorem rest_step_contactGrowthFactor_mem (dt_pos : 0 < dt)
    (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (nominal_nonneg : 0 ≤ nominal) (sensitivity_nonneg : 0 ≤ sensitivity) :
    (s.step axialCompliance dt nominal
      (contactGrowthFactor law sensitivity freeLoad stallLoad) load).rest ∈
      Set.Icc s.rest (s.rest + dt * nominal) :=
  ⟨rest_le_rest_step dt_pos yields load_nonneg nominal_nonneg contactGrowthFactor_nonneg,
    rest_step_le dt_pos yields load_nonneg nominal_nonneg
      (contactGrowthFactor_le_one sensitivity_nonneg)⟩

/-- **Under the linear law a cell at or beyond its stall load keeps its length at rest.** -/
theorem rest_step_linear_of_stall_le (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) (nominal_nonneg : 0 ≤ nominal)
    (free_lt_stall : freeLoad < stallLoad) (stall_le : stallLoad ≤ load) :
    (s.step axialCompliance dt nominal
      (contactGrowthFactor .linear sensitivity freeLoad stallLoad) load).rest = s.rest :=
  rest_step_of_stalled dt_pos yields load_nonneg nominal_nonneg
    ((contactGrowthFactor_linear_eq_zero_iff free_lt_stall).mpr stall_le)

/-- **The compression written is that of the yielding length**, `R F / K`, at the length at rest
the substep began with. -/
theorem compression_step_eq (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) :
    (s.step axialCompliance dt nominal factor load).compression =
      MicroSimulator.compression s.rest load axialCompliance⁻¹ := by
  have pressed : 0 ≤ axialCompliance * s.rest * load := mul_nonneg yields.le load_nonneg
  rw [compression_step dt_pos yields, max_eq_left pressed, compression_eq, div_inv_eq_mul]
  ring

/-- **The length written, against the yielding length.** It is `R' (1 - F / K)` at the new
length at rest `R'`, and longer by `dt growth(F) F / K`: what the substep adds to the length at
rest is not compressed in that substep. The remainder is of first order in the substep. -/
theorem l_step_eq_lengthUnderLoad (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) :
    (s.step axialCompliance dt nominal factor load).l =
      lengthUnderLoad (s.step axialCompliance dt nominal factor load).rest load
          axialCompliance⁻¹
        + dt * contactGrowthRate nominal factor load * (axialCompliance * load) := by
  rw [rest_step dt_pos yields load_nonneg, l_step dt_pos yields]
  unfold lengthUnderLoad
  rw [div_inv_eq_mul]
  ring

/-- **A stalled cell has exactly its yielding length**, `R (1 - F / K)`: with no growth the
update of the length has no remainder. -/
theorem l_step_of_stalled (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) (nominal_nonneg : 0 ≤ nominal) (stalled : factor load = 0) :
    (s.step axialCompliance dt nominal factor load).l =
      lengthUnderLoad s.rest load axialCompliance⁻¹ := by
  rw [l_step_eq_lengthUnderLoad dt_pos yields load_nonneg,
    rest_step_of_stalled dt_pos yields load_nonneg nominal_nonneg stalled,
    contactGrowthRate_of_stalled nominal_nonneg stalled, mul_zero, zero_mul, add_zero]

/-- **A load never lengthens a cell**: the length written is at most the length at rest
written, at every load. -/
theorem l_step_le_rest_step (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) :
    (s.step axialCompliance dt nominal factor load).l ≤
      (s.step axialCompliance dt nominal factor load).rest := by
  have compressed : 0 ≤ (s.step axialCompliance dt nominal factor load).compression := by
    rw [compression_step dt_pos yields]
    exact le_max_right _ _
  exact le_add_of_nonneg_right compressed

/-- **The length written is at least the yielding length** of the new length at rest, for a cell
that elongates. -/
theorem lengthUnderLoad_le_l_step (dt_pos : 0 < dt) (compliance_nonneg : 0 ≤ axialCompliance)
    (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (nominal_nonneg : 0 ≤ nominal) (factor_nonneg : 0 ≤ factor load) :
    lengthUnderLoad (s.step axialCompliance dt nominal factor load).rest load axialCompliance⁻¹
      ≤ (s.step axialCompliance dt nominal factor load).l := by
  rw [l_step_eq_lengthUnderLoad dt_pos yields load_nonneg]
  exact le_add_of_nonneg_right
    (mul_nonneg
      (mul_nonneg dt_pos.le (contactGrowthRate_nonneg nominal_nonneg factor_nonneg))
      (mul_nonneg compliance_nonneg load_nonneg))

/-- **A cell freed of its load recovers its length at rest** in the substep that frees it: it has
the length `R + dt growth(0)` and no compression. -/
theorem step_of_load_eq_zero (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) :
    s.step axialCompliance dt nominal factor 0 =
      { l := s.rest + dt * contactGrowthRate nominal factor 0, compression := 0 } := by
  ext
  · rw [l_step dt_pos yields, mul_zero, sub_zero]
  · rw [compression_step dt_pos yields, mul_zero, max_self]

/-- **The change of the length is the growth term less the elastic term**, exactly and at every
load: `dt growth(F) - dt e (F - held)`. These are the terms of the gap of a row. -/
theorem l_step_sub_l :
    (s.step axialCompliance dt nominal factor load).l - s.l =
      dt * contactGrowthRate nominal factor load
        - dt * (s.elastic axialCompliance dt * (load - s.held axialCompliance)) := by
  change s.l + (contactGrowthRate nominal factor load
    - s.elastic axialCompliance dt * (load - s.held axialCompliance)) * dt - s.l = _
  ring

/-- **The elastic term is the change of the compression**, `dt e (F - held) = C' - C`, under a
load that is not negative. -/
theorem compression_step_sub_compression (dt_pos : 0 < dt)
    (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load) :
    (s.step axialCompliance dt nominal factor load).compression - s.compression =
      dt * (s.elastic axialCompliance dt * (load - s.held axialCompliance)) := by
  have yield := dt_mul_elastic (s := s) (axialCompliance := axialCompliance) dt_pos
  have holds := compliance_mul_rest_mul_held yields
  have pressed : 0 ≤ axialCompliance * s.rest * load := mul_nonneg yields.le load_nonneg
  rw [compression_step dt_pos yields, max_eq_left pressed]
  linear_combination (s.held axialCompliance - load) * yield + holds

/-- **The load the new compression holds**, `F R / R'`: a little less than the load of the
substep, by the growth of the length at rest. -/
theorem held_step (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load)
    (yields_after : 0 < axialCompliance
      * (s.step axialCompliance dt nominal factor load).rest) :
    (s.step axialCompliance dt nominal factor load).held axialCompliance =
      load * s.rest / (s.step axialCompliance dt nominal factor load).rest := by
  have pressed : 0 ≤ axialCompliance * s.rest * load := mul_nonneg yields.le load_nonneg
  have holds := compliance_mul_rest_mul_held yields_after
  rw [compression_step dt_pos yields, max_eq_left pressed] at holds
  have rest_ne : (s.step axialCompliance dt nominal factor load).rest ≠ 0 := by
    intro rest_zero
    rw [rest_zero, mul_zero] at yields_after
    exact lt_irrefl _ yields_after
  have compliance_ne : axialCompliance ≠ 0 := by
    intro compliance_zero
    rw [compliance_zero, zero_mul] at yields
    exact lt_irrefl _ yields
  rw [eq_div_iff rest_ne]
  have cancel : axialCompliance
      * ((s.step axialCompliance dt nominal factor load).held axialCompliance
        * (s.step axialCompliance dt nominal factor load).rest) =
      axialCompliance * (load * s.rest) := by
    linear_combination holds
  exact mul_left_cancel₀ compliance_ne cancel

/-- **The states that repeat.** Under a load that is not negative, a substep leaves the length
and the compression as they are exactly when the cell does not grow and its compression is what
the load presses out of its length at rest. It is the condition for a cell to be at rest. -/
theorem step_eq_self_iff (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest)
    (load_nonneg : 0 ≤ load) :
    s.step axialCompliance dt nominal factor load = s ↔
      contactGrowthRate nominal factor load = 0
        ∧ s.compression = axialCompliance * s.rest * load := by
  have pressed : 0 ≤ axialCompliance * s.rest * load := mul_nonneg yields.le load_nonneg
  rw [LoadedLength.ext_iff, l_step dt_pos yields, compression_step dt_pos yields,
    max_eq_left pressed]
  constructor
  · rintro ⟨length_same, compression_same⟩
    refine ⟨?_, compression_same.symm⟩
    have no_growth : dt * contactGrowthRate nominal factor load = 0 := by
      unfold rest at length_same compression_same
      linarith
    exact (mul_eq_zero.mp no_growth).resolve_left dt_pos.ne'
  · rintro ⟨no_growth, compressed⟩
    refine ⟨?_, compressed.symm⟩
    rw [no_growth, mul_zero, add_zero, ← compressed]
    exact add_sub_cancel_right _ _

/-- **A cell at rest has its yielding length**, `l = R (1 - F / K)`. -/
theorem l_of_compression_eq (pressed : s.compression = axialCompliance * s.rest * load) :
    s.l = lengthUnderLoad s.rest load axialCompliance⁻¹ := by
  unfold lengthUnderLoad
  rw [div_inv_eq_mul]
  unfold rest at pressed ⊢
  linarith

end LoadedLength

/-! ## The lengths the step writes back are those of the contact problem -/

section WriteBack

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] {cell : StepCell}
  {growthRate restLength compression : ℝ} {driftLinear driftAngular : ℝ³} {fluid : FluidDrag}
  {fixed : Bool}

/-- **The length the step writes back is the length the contact problem moved.** For the body
`step_bodies` builds from a cell, the length after the substep is the cell's length advanced at
the rate the solve's gaps are taken under, so the length term in the gap of a row is that of the
length the step writes. `step_surface` keeps the nominal rate, the rate of yield, and the held
load of a body, which this theorem does not prove. -/
theorem l_step_eq_add_lengthRate (rows : ι → ContactRow κ) (factor : ℝ → ℝ) (g : ι → ℝ)
    (b : κ) :
    ((⟨cell.l, compression⟩ : LoadedLength).step axialCompliance dt (growthRate * restLength)
      factor (contactLoad rows g b)).l =
      cell.l + (contactRespondBody rows
        (stepBodies cell growthRate restLength compression driftLinear driftAngular
          axialCompliance dt fluid fixed) factor g b).lengthRate * dt := by
  rw [lengthRate_contactRespondBody_eq, stepBodies_nominal, stepBodies_elastic, stepBodies_held]
  rfl

end WriteBack

/-! ## A rod between two walls -/

/-- **The rows of a rod between two walls**: a cell with axis `p` whose two caps touch two walls
along its axis. Each wall pushes the cell along the axis, toward the other, with the lever one
half and no torque, and each row has the offset `offset` and the compliance `compliance` of a
wall. These are the rows `step_make_row` builds for such touches where the overlap is within the
recovery limit, stated directly. -/
noncomputable def twoWallRows (p : ℝ³) (offset compliance : ℝ) : Fin 2 → ContactRow Unit :=
  fun j =>
    { firstLinear := if j = 0 then p else -p
      firstLever := 1 / 2
      firstAngular := 0
      offset := offset
      secondLinear := 0
      secondLever := 0
      secondAngular := 0
      compliance := compliance
      first := ()
      second := none
      lower := 0
      upper := ⊤ }

section TwoWalls

variable {p : ℝ³} {offset compliance : ℝ} {body : ContactBody}

/-- **Each row of the rod is valid**, where the compliance of the walls is not negative. -/
theorem twoWallRows_isValid (compliance_nonneg : 0 ≤ compliance) (j : Fin 2) :
    (twoWallRows p offset compliance j).IsValid where
  compliance_nonneg := compliance_nonneg
  firstLever_nonneg := by change (0 : ℝ) ≤ 1 / 2; norm_num
  secondLever_nonneg := le_refl (0 : ℝ)
  lower_nonpos := le_refl (0 : EReal)
  upper_nonneg := le_top
  pushes := Or.inl rfl

/-- **The axial load of the rod** is half the sum of the forces of the two walls. -/
theorem contactLoad_twoWallRows (g : Fin 2 → ℝ) :
    contactLoad (twoWallRows p offset compliance) g () = (g 0 + g 1) / 2 := by
  have lever : ∀ j, (twoWallRows p offset compliance j).leverOn () = 1 / 2 := by
    intro j
    change (if () = () then (1 / 2 : ℝ) else 0)
      + (if (Option.none : Option Unit) = some () then (0 : ℝ) else 0) = 1 / 2
    simp
  unfold contactLoad
  rw [Fin.sum_univ_two, lever, lever]
  ring

/-- **Equal forces on the two caps balance**: they exert no net force on the rod. -/
theorem contactForce_twoWallRows (F : ℝ) :
    contactForce (twoWallRows p offset compliance) (fun _ => F) () = 0 := by
  have linear : ∀ j, (twoWallRows p offset compliance j).linearOn () =
      if j = 0 then p else -p := by
    intro j
    change (if () = () then (if j = 0 then p else -p) else 0)
      + (if (Option.none : Option Unit) = some () then (0 : ℝ³) else 0) = _
    simp
  unfold contactForce
  rw [Fin.sum_univ_two, linear, linear]
  simp

/-- **The gap of a wall under equal forces on the two caps**, for a rod that nothing else
moves: what the wall's spring allows, less half the change of the rod's length, on the offset. -/
theorem contactRowGap_twoWallRows (no_drift : body.driftLinear = 0) (factor : ℝ → ℝ)
    (F dt : ℝ) (j : Fin 2) :
    contactRowGap (twoWallRows p offset compliance j)
      (fun b => contactRespondBody (twoWallRows p offset compliance) body factor
        (fun _ => F) b) F dt =
      compliance * F
        - dt / 2 * contactLengthRate body.nominal factor body.elastic body.held F
        + offset := by
  have load : contactLoad (twoWallRows p offset compliance) (fun _ => F) () = F := by
    rw [contactLoad_twoWallRows]
    ring
  have still : (contactRespondBody (twoWallRows p offset compliance) body factor
      (fun _ => F) ()).linear = 0 := by
    change body.moved (contactForce (twoWallRows p offset compliance) (fun _ => F) ())
      + body.driftLinear = 0
    rw [contactForce_twoWallRows, no_drift, add_zero]
    unfold ContactBody.moved
    simp
  have rate : (contactRespondBody (twoWallRows p offset compliance) body factor
      (fun _ => F) ()).lengthRate =
      contactLengthRate body.nominal factor body.elastic body.held F := by
    rw [lengthRate_contactRespondBody_eq, load]
  change compliance * F
    + (dt * ((⟪(if j = 0 then p else -p), (contactRespondBody (twoWallRows p offset compliance)
        body factor (fun _ => F) ()).linear⟫
      + ⟪(0 : ℝ³), (contactRespondBody (twoWallRows p offset compliance) body factor
        (fun _ => F) ()).rotation⟫
      - 1 / 2 * (contactRespondBody (twoWallRows p offset compliance) body factor
        (fun _ => F) ()).lengthRate) + 0) + offset) = _
  rw [still, rate, inner_zero_right, inner_zero_left]
  ring

variable {dt : ℝ}

/-- **A rod at its stall load between two walls neither translates nor changes length.** With
the linear law, a rod that
elongates, that nothing else moves, and whose compression holds the stall load, between walls it
overlaps by `c F_stall` each: the stall load on both rows solves the contact problem the engine
assembles. -/
theorem isSolution_twoWallRows (sensitivity_nonneg : 0 ≤ sensitivity)
    (free_nonneg : 0 ≤ freeLoad) (free_lt_stall : freeLoad < stallLoad)
    (system : IsContactSystem (twoWallRows p (-(compliance * stallLoad)) compliance)
      (fun _ => body) dt)
    (no_drift : body.driftLinear = 0) (elongates : 0 ≤ body.nominal)
    (holds : body.held = stallLoad) :
    (assembledProblem (twoWallRows p (-(compliance * stallLoad)) compliance) (fun _ => body)
      (contactGrowthResponse .linear sensitivity freeLoad stallLoad sensitivity_nonneg
        free_lt_stall) dt system).IsSolution (fun _ => stallLoad) := by
  have stalled : contactGrowthFactor .linear sensitivity freeLoad stallLoad stallLoad = 0 :=
    (contactGrowthFactor_linear_eq_zero_iff free_lt_stall).mpr le_rfl
  have still : contactLengthRate body.nominal
      (contactGrowthFactor .linear sensitivity freeLoad stallLoad) body.elastic body.held
      stallLoad = 0 := by
    unfold contactLengthRate
    rw [contactGrowthRate_of_stalled elongates stalled, holds, sub_self, mul_zero, sub_zero]
  have gap : ∀ j, (assembledProblem (twoWallRows p (-(compliance * stallLoad)) compliance)
      (fun _ => body)
      (contactGrowthResponse .linear sensitivity freeLoad stallLoad sensitivity_nonneg
        free_lt_stall) dt system).gap (fun _ => stallLoad) j = 0 := by
    intro j
    rw [gap_assembledProblem_contactGrowthFactor,
      contactRowGap_twoWallRows no_drift, still]
    ring
  rw [ContactProblem.isSolution_iff_classical fun _ => ⟨rfl, rfl⟩]
  refine ⟨fun _ => (free_nonneg.trans free_lt_stall.le), fun j => (gap j).ge, fun j => ?_⟩
  rw [gap, mul_zero]

/-- **The stall load is the only solution** for the rod between two walls, where the walls are
springs: the solve of every backend is after these multipliers. -/
theorem eq_of_isSolution_twoWallRows (sensitivity_nonneg : 0 ≤ sensitivity)
    (free_nonneg : 0 ≤ freeLoad) (free_lt_stall : freeLoad < stallLoad)
    (system : IsContactSystem (twoWallRows p (-(compliance * stallLoad)) compliance)
      (fun _ => body) dt)
    (no_drift : body.driftLinear = 0) (elongates : 0 ≤ body.nominal)
    (holds : body.held = stallLoad) (springs : 0 < compliance) {g : Fin 2 → ℝ}
    (solution : (assembledProblem (twoWallRows p (-(compliance * stallLoad)) compliance)
      (fun _ => body)
      (contactGrowthResponse .linear sensitivity freeLoad stallLoad sensitivity_nonneg
        free_lt_stall) dt system).IsSolution g) :
    g = fun _ => stallLoad :=
  ContactProblem.IsSolution.eq_of_springs (fun _ => springs) solution
    (isSolution_twoWallRows sensitivity_nonneg free_nonneg free_lt_stall system no_drift
      elongates holds)

/-- **The rod at rest between two walls keeps its state**, as the step holds it. A cell that
elongates under the linear law, whose compression is what the stall load presses out of its
length at rest, keeps its length and its compression through a substep at the stall load. By
`LoadedLength.held_eq_of_compression_eq` its compression holds the stall load, and by
`LoadedLength.l_of_compression_eq` its length is `R (1 - F_stall / K)`. -/
theorem LoadedLength.step_linear_of_compression_eq {s : LoadedLength} (dt_pos : 0 < dt)
    (yields : 0 < axialCompliance * s.rest) (free_nonneg : 0 ≤ freeLoad)
    (free_lt_stall : freeLoad < stallLoad) (nominal_nonneg : 0 ≤ nominal)
    (pressed : s.compression = axialCompliance * s.rest * stallLoad) :
    s.step axialCompliance dt nominal
      (contactGrowthFactor .linear sensitivity freeLoad stallLoad) stallLoad = s := by
  have stalled : contactGrowthFactor .linear sensitivity freeLoad stallLoad stallLoad = 0 :=
    (contactGrowthFactor_linear_eq_zero_iff free_lt_stall).mpr le_rfl
  exact (LoadedLength.step_eq_self_iff dt_pos yields (free_nonneg.trans free_lt_stall.le)).mpr
    ⟨contactGrowthRate_of_stalled nominal_nonneg stalled, pressed⟩

end TwoWalls

end MicroSimulator
