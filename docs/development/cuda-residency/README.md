# Proposal for CUDA state ownership between simulation stages

**Review question.** Can a backend keep a committed representation across calls if
reads, edits and failed steps still expose the same world as eager execution?
A second, independent question is whether the backend should own convergence
inside a contact solve. The first change is enabled for eligible CUDA workloads.
The second is experimental and disabled by default.

## Interface and responsibilities

The comparison point is [gvidal/cuda-solver-performance at 99780ca](https://github.com/DRAGGON-Lab/MicroSimulator/tree/99780ca6ecb6d292200b78aaa401a5b4970918ec).
It already reuses allocations and batches GPU work. Reusing an allocation does
not establish that its contents still represent the accepted world.

| Boundary | Target branch | Proposed CUDA path |
|---|---|---|
| Flow refresh to transport and mechanics | Hand off host velocity arrays | Install an immutable field on the grid. Compatible consumers use the device field. Download for host readers. |
| Growth and species | Separate stage calls | Let CUDA combine eligible updates and retain previous lengths for dilution. |
| Contact to downstream stages | Rebuild host columns and preserve rollback copies | Stage candidate columns, commit after downstream success and retain accepted data for rollback. |
| Next mechanics step | Start from materialized host geometry | Reuse eligible geometry. Keep lengths and compression current. Reconstruct position and direction on demand. |
| Multi-block convergence | CPU requests status and submits more work | Default still polls. Optional CUDA graph evaluates the continuation condition on device. |

The CPU still schedules the model, handles division and edits, decides on
refinement, capacity retries and substeps, and owns the public step outcome.
Packed results still cross the bus. This is partial residency.

### Lifetime and numerical contracts

1. [Backend hooks](../../../cpp/include/microsimulator/backend.hpp) let a backend
   decline a fused operation. The shared scheduler then uses the existing stages.
   The new virtual methods require rebuilding C++ clients. CPU adapters use the
   shared interfaces. No resident execution path is introduced for CPU or Metal.
2. [ResidentVelocity](../../../cpp/core/resident_velocity.hpp) separates the
   field lifetime from a reusable solver workspace. Grid copies can retain the
   field. Boundary velocities and a minimum diagonal support transport without
   requesting a full download. See [field installation](../../../cpp/cuda/cuda_flow.cu)
   and [CUDA consumers](../../../cpp/cuda/cuda_backend.cu).
3. [Simulation::advance](../../../cpp/core/simulation.cpp) and
   [ContactTransaction](../../../cpp/core/contact_transaction.hpp) preserve
   accepted data while a candidate is visible to downstream work. Failed steps
   restore the previous columns and invalidate speculative reuse. Separate pinned
   pools keep uploads, candidate readbacks and accepted readbacks from overwriting
   each other. Growing device buffers invalidates captured graph bindings.
4. Deferred geometry requires a positive mechanics step without signals, species,
   links, adhesion or exposed world references. Every axis must pass the exact
   unit-norm check. Otherwise the host normalizes as before. A model array read
   materializes the pose. A retained C++ world reference requires eager updates
   thereafter. The experiment keeps the existing precision and tolerances.

## Why these parallel patterns

Approximate elapsed time as CPU work plus GPU work on the critical path, transfer
bytes divided by effective bandwidth, and the latency of each serial decision.
These terms overlap. Measure wall time, since moving a wait to another API call
can make one counter look better without finishing a step sooner.

- **Producer and consumer reuse.** In [depth flow](../../../cpp/cuda/cuda_flow.cu)
  a compatible consumer reuses device storage instead of downloading a field and
  immediately uploading it. Occupancy checks bound cooperative grid launches.
  [Warp reductions](../../../cpp/cuda/kernels/flow_depth.cu) combine partials
  before wider synchronization. The target already used cooperative solves.
  The change here extends reuse across stage boundaries.
- **Parallel face updates with ordered accumulation.** The new depth kernels
  assign one writer to each horizontal face. Neighboring columns read the
  same rounded flux. A bit mask identifies occupied sites for the force sum,
  which keeps ascending site order and double additions. That short serial
  dependency avoids changing cancellation through unordered floating-point
  atomics. A changed active topology requires rebuilding the host plan.
- **Batching and exact snapshots.** [Transport](../../../cpp/cuda/cuda_backend.cu)
  reads starting norms with the first gated batch. Two scratch arrays alternate
  without overwriting the starting iterate. A successful readback can identify
  a reusable device array on the next call. Comparing bytes catches host edits
  even when the number of cells stays constant. A writer consumes the snapshot
  before launch so an exception cannot publish partial results.
- **Per-cell parallel work and packing.** [Cell kernels](../../../cpp/cuda/cuda_cell_kernels.cu)
  distribute independent cell operations across threads. Contact completion
  stores compression in the fourth force lane. The transaction patches the
  corresponding rate component, avoiding a separate float4 read per cell.
  Packing preserves the float representation.
- **Kernel ordering and convergence.** In the [contact solver](../../../cpp/cuda/cuda_contact_step.cu)
  a response kernel processes cells, a row kernel evaluates constraints and
  a recording block reduces the residual. Ordered kernels provide dependencies
  across blocks. A block-wide vote in the recording kernel makes the early exit
  uniform before threads participate in reductions.
- **Conditional graph replay.** Row hints up to 4,096 stay on the single-block
  path. Above that, the default checks the initial residual and polls after
  batches of 32 projected iterations, grouping batches on long solves.
  With the experimental option, the initial residual can skip the entire loop.
  A GPU WHILE node runs two guarded iterations per body so alternating buffers
  return to their starting roles. Each iteration still checks convergence.
  If the first finishes, the second leaves the solution unchanged. Probe and
  full solves have separate caches. Unsupported graph construction or an
  insufficient driver can select the polling fallback.

## Direct comparison

All 108 three-way trials matched on final cell count and sampled state.
Times are median microseconds per step. Savings compare medians with the target.
Wins count faster paired trials out of 12.

| Workload | Target | Default | Graph enabled | Default savings | Graph savings | Default wins | Graph wins |
|---|---:|---:|---:|---:|---:|---:|---:|
| aligned-4096 | 4646.3 | 1436.7 | 1284.8 | 69.08% | 72.35% | 12 | 12 |
| mixed-4096 | 4598.5 | 1623.8 | 1503.3 | 64.69% | 67.31% | 12 | 12 |
| mixed-16384 | 8325.9 | 3121.8 | 2878.0 | 62.51% | 65.43% | 12 | 12 |
| divide-1024 | 4011.9 | 2810.3 | 1732.6 | 29.95% | 56.81% | 12 | 12 |
| dense-64 | 1658.0 | 1480.8 | 1366.8 | 10.69% | 17.56% | 10 | 12 |
| dense-256 | 2454.4 | 2277.9 | 2213.5 | 7.19% | 9.81% | 9 | 11 |
| dense-1024 | 8589.4 | 5754.5 | 3869.8 | 33.01% | 54.95% | 12 | 12 |
| trap | 3745.0 | 2052.1 | 2107.8 | 45.20% | 43.72% | 12 | 12 |
| fine | 11582.9 | 4412.2 | 4386.0 | 61.91% | 62.13% | 12 | 12 |

The target comparison includes the entire series. Comparing ON directly with
OFF isolates the build option. Median step time fell 38.35% for divide-1024
and 32.75% for dense-1024, with 12 wins each. The default trap took 2.72%
longer and fine saved 0.59%, each with five wins. Even dense-64, which stays
on the small path, varied by 7.70%. Treat small effects cautiously.

[Raw paired measurements](trials.csv) compare 99780ca with c8197c3 in both
configurations on Windows x64 Release, CUDA 12.8.93,
SM 120, RTX PRO 500 Blackwell Laptop GPU. Each fresh model takes five warm-up
steps. Timed steps include a final read of IDs, positions, directions and
lengths. Hashing is outside the timer. Separated cases run 80 steps, dividing
cases 64 and dense cases 120. Counts in names are founder counts. Trap cases
run 60 steps and include the final signal levels in the timed read and digest.
The fine trap uses lattice spacing (1, 1, 0.375).
Seeds 42, 173 and 901 each run four times. All six orders occur twice per case.
B is the target, F the proposed default and G the graph-enabled build.
Order is balanced overall but correlated with seed. GPU clocks are unlocked.
These are workload observations on one device.

To reproduce, build the target and proposal in separate Release directories
with CUDA and Python enabled and identical architecture flags. For the proposal
build once each with `MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP` OFF and ON
(ON requires CUDA 12.4 or newer). Stage each matching Python package and compiled
extension under its own root. Run from the proposal checkout with NumPy installed.

```sh
python scripts/benchmark_cuda_contact.py /path/base /path/off /path/on > trials.csv
```

## Earlier experiments and controls

The following CSVs are historical measurements taken before integration with
99780ca. Their baselines differ. Do not add the percentages or treat the
pre-correction graph as the current build. Short timings are microseconds per
step unless the column names specify otherwise. Positive savings mean less time.

| Question | Observation | Evidence |
|---|---|---|
| Where did CPU time go after the first residency changes? | At 16,384 separated cells, validation and completion took 588 and 657 µs. Preparing snapshots took 57 µs. | [Profile of 517152c](stage8.csv) |
| Does staging a candidate help? | Relative to 517152c, transactions saved 16.51% at 16,384 cells and 18.76% on forced late rejection at 4,096. Trap savings were 0.88% with five wins in eleven. | [Transaction trials](transaction.csv) |
| Can host pose reconstruction wait? | Against transactions alone, moving 4,096 cells saved 11.99%. Only aligned cells deferred in the colony probe, 480/480 versus 0/3,504 mixed steps. | [Deferred trials](deferred.csv), [colony timings](col-times.csv), [eligibility](col-profile.csv) |
| Would pinned status reads suffice? | Dense 1,024 wall time rose from 4,787 to 4,865 µs as blocking moved to the explicit wait. | [Blocking breakdown](col-split.csv) |
| Does removing host decisions matter? | In 600 dense steps the prototype removed 3,190 polls while read volume fell only 153,120 bytes out of 159,194,176. The two-iteration loop alone saved 26.77% in separate timed trials. | [Instrumented groups](e8-polls.csv), [loop isolation](e8-timing.csv) |
| Did it scale to longer runs? | The earlier loop saved 36.57–46.42% over four 2,000-step dense runs. Small dish and trap controls stayed below 2%. Two larger dishes saved 5.55–10.34%. | [Long runs](longF.csv), [larger dishes](largeF.csv) |
| What changed after the block vote? | Against transactions alone, the corrected graph with deferred geometry saved 41.81% dividing and 32.85% dense at 1,024 founders. Dense 64 took 9.91% longer than deferred geometry alone despite staying on the small path. Two 3,200-step dishes took 0.39% and 0.15% longer than the prior graph. | [Four builds](matrix.csv), [dish pairs](dish.csv) |

In these files, base means the first residency prototype, tx or 8B adds
transactions, defer or 8C adds deferred geometry, e8 adds the original loop to
tx, loop adds it to defer, and sync-graph adds the recording-block correction to
loop. The poll profile uses group 0 for host control. Other groups give the
number of projected iterations per graph body. Instrumented times include probe
overhead. Historical intermediate builds are summarized here for context.

## Validation and next decision

Both rebased builds passed the native CUDA staging and contact dynamics
conformance tests. The CUDA workspace and microfluidics Python suites
yielded 45 passes per build and one Metal skip on Windows.

Before the rebase the corrected experiment matched 2,097 step reports, 129
state hashes and 46 accuracy outputs. The enlarged dish comparisons matched
6,400 step reports and 20 hashes. The direct benchmark samples only the final
arrays described above. Neither result rules out synchronization defects.

Earlier Windows Compute Sanitizer runs reported error 999 under memcheck and
divergent threads in the row kernel under synccheck. The recording-block
change addresses a separate potential race. The original reports remain open.
The [manual GPU workflow](../../../.github/workflows/cuda-conformance.yml)
compares both builds on a trusted Linux runner and retains logs. An ON build
can fall back, so verify actual loop use before accepting a clean run as graph
coverage. Linux results alone cannot close the Windows finding.

Keep the loop opt-in. Before enabling it, verify graph execution, investigate
both diagnostics on the affected configuration and repeat representative
small and large workloads on a second GPU. Review the state ownership contract
independently before considering any other backend.
