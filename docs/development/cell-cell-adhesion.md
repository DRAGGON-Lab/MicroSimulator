# Cell–cell adhesion in MicroSimulator

The [CPU implementation](conditional-adhesion.md) adds persistent bonds between cells that display the same protein. A group contains several independently binding links that share two moving anchors. The CPU solves one tension-only equation per protein and pair. The model supports cell–cell adhesion alongside unmodified wall behavior. GPU mechanics remain future work.

## 1. Why this technique

| Option | Strength | Limitation and decision |
|---|---|---|
| Finite-range attraction between current closest points | Small state cost. Direct comparison with [NUFEB-2 rods](https://github.com/nufeb/NUFEB-2/blob/e408dd01810aad117f232f16a98be0ab1ec58a5a/src/NUFEB/fix_adhesion_bacillus.cpp#L152-L218) and [iDynoMiCS 2 default pull](https://github.com/kreft/iDynoMiCS-2/blob/c88f5d7fe33d6bcd061682d90b3cf408f536e824/src/surface/collision/model/DefaultPullFunction.java#L54-L74). | Sliding changes the attachment point. No attachment history. Use their static force curves as references. Prefer this simpler law if measured sliding has negligible memory and only bulk cohesion matters. |
| **Persistent tensile spring** | One bounded scalar equation per group. Carries tension as the points separate and produces torque about each cell center. Permits swivel and stress-free binding. | Chosen first model. Requires state and explicit rules at division. Cannot impose bending stiffness, tangential static friction or a preferred relative orientation. |
| Three Cartesian spring components as for [wall links](decisions/0033-adhesive-links.md) | Resists transverse displacement immediately. | Direct reuse would try to bring two distinct centerline points together. A fixed world-space rest vector would resist common rigid rotation. A proper shear-bearing surface patch needs more orientation state. Defer until shear data justify it. |
| Explicit force kick after contact resolution | Easy to prototype. | Bypasses the solver's force balance, wall constraints and load response. Stiff pulls can require very short steps. Exclude from production. |

Each tether represents a group of links. Stiffness and rupture strength are per link. A rod has a center, an axis, a length and a radius. There is no persistent azimuthal marker for tracking a particular surface patch. Centerline anchors work with that representation. Parallel contact points yield one trial per free site in a shared group. Long sides do not yet gain extra strength from contact area. Strain-level `sticks_to` supplies a separate, contact-based force. Chains use their own daughter joints. Configuring multiple mechanisms adds their effects in the solve.

## 2. API

See the [surface-density response and protein declaration](conditional-adhesion.md). Each group in `model.cell_bonds()` exposes two stable cell IDs, the species, the centerline fractions, rest distance, live count and last solved tension. A group spanning a gap does not extend the contact margin for biological triggers.

## 3. Mechanical contract

For each endpoint store a stable cell ID and a signed centerline fraction s in [−½, ½]. Its position is p = x + s ℓ u, where ℓ is visible centerline length and u is the unit axis. Store rest distance d₀ and the rule identity. For endpoints A and B, use group stiffness k and total rupture force Fmax in the following equations.

```text
d = |pB − pA|                 n = (pB − pA) / d
e = d − d₀                    T = min(Fmax, k max(0, e))
FA = +T n                     FB = −T n
τA = (pA − xA) × FA           τB = (pB − xB) × FB
```

**Capture geometry.** Use the existing [contact graph](../../cpp/include/microsimulator/contact_graph.hpp) with the same expanded search margin as contact-triggered transitions. Filter by the minimum surface gap of the pair, which can be smaller than either mechanical witness separation. Accept touching and overlapping pairs, plus positive gaps strictly below reach. Zero reach permits contact only. Compute centerline witnesses from `point_on_first − rA n` and `point_on_first + (signed_separation + rB) n`. Project each onto its own axis, divide by its length and clamp. Use s = 0 for a zero-length centerline. For two parallel contacts, use the midpoint of the overlapping interval for exact parallelism. For near-parallel rods average the eligible witness coordinates weighted by proximity. When both witnesses fall outside reach, use the narrow phase’s closest centerline points. Canonicalize endpoints and orientation before comparing. Do not change the contact margin for repulsion or biological triggers.

Set d₀ to the larger of the capture distance and the sum of the radii. Thus capture is unloaded and recovery from a slight overlap does not glue cells into penetration. Reject obstructed capture across device solids. Break a tether if its segment becomes obstructed, with explicit tests for thin walls. For coincident anchors skip capture. An existing degenerate, slack bond must apply zero force without dividing by zero.

**Implicit solve.** Freeze n and the arms for a substep of duration h, rebuild them at the next substep. Add one row per live bond, even outside contact detection range. Use the existing solver with signed multiplier λ = −T. With the linearized endpoint velocity difference, the row is

```text
q = e + h n · (vB,anchor − vA,anchor) + λ/k
−Fmax ≤ λ ≤ 0
interior → q = 0      lower bound → q ≥ 0      upper bound → q ≤ 0
```

This matches [the solver's scalar projection and residual signs](../../cpp/cpu/kernels/contact_solve.hpp). The ordinary contact row remains unilateral and compressive. The two rows must have different keys. At rest an unloaded slack tether cannot push a cell into its neighbor.

| Row component | A | B |
|---|---|---|
| Translation | −n | +n |
| Angular | −(pA − xA) × n | +(pB − xB) × n |
| Length lever in `linear.w` | sA (uA · n) | −sB (uB · n) |

The rate calculation subtracts each lever times the cell's length rate. Use signed levers, including when elongation stretches the bond. The [contact solver](../../cpp/cpu/kernels/contact_solve.hpp) sums signed loads before clamping total compression to zero.

**Accuracy near rupture.** [The controller](../../cpp/core/contact_dynamics.cpp) limits solver tolerance to 0.00025 times the smallest breaking extension. The rounding floor is capped at 0.001 times that extension. The solve linearizes the anchor separation at each substep. Large transverse displacements can stretch a slack spring without a first-order response. Refine the time step when relative rotations or transverse motion are appreciable.

## 4. Lifetime and determinism

[Model stepping](../../cpp/core/model.cpp) processes switches, divisions and removals before sampling activity. [Bond maintenance](../../cpp/core/cell_bonds.cpp) maps the parent anchor onto its surviving daughter segment before jitter, drops anchors in the removed interval and resolves stable IDs after slot compaction. [The CPU device](../../cpp/cpu/cpu_contact_step.cpp) appends rows after wall and joint rows and records tension on accepted substeps only. A group at 99.9% of its limit is disabled for subsequent substeps. Kinetics run once after motion. Checkpoints and failed-step rollback include the groups.

## 5. Remaining work

Before creating GPU representations, test convergence of off-axis rotation, transient loads and rapidly changing activity against smaller steps. Decide whether to record peak loads and rupture events for removed groups. Keep the CPU as the reference for any device port. For model calibration, fit independent pair measurements and evaluate a held-out flow or aggregation experiment.

## 6. Verification

[CPU mechanics tests](../../tests/cpp/contact_dynamics_test.cpp) check slack, force saturation and free-pair relaxation. [Python tests](../../python/tests/test_cell_adhesion.py) cover binding statistics, load sharing, flow rupture, obstacles, lifecycle, rollback and restart.

### Reproducible comparison with prior simulators

From the repository root, using a CPU debug build and a trusted local NUFEB-2 checkout containing commit `e408dd01810aad117f232f16a98be0ab1ec58a5a`:

```sh
cmake --preset cpu-debug
cmake --build build/cpu-debug -j 6
ctest --test-dir build/cpu-debug --output-on-failure
scripts/check_cell_adhesion_reference.sh build/cpu-debug ../NUFEB-2
```

**NUFEB-2.** The [reference script](../../scripts/check_cell_adhesion_reference.sh) compiles two independent probes in a temporary directory. One measures MicroSimulator contact geometry and tension after displacing a prebound fixed pair. The other runs NUFEB's actual `rod_against_rod`, closest-point, force and torque methods with stub pole data and Newton pair enabled. It bypasses LAMMPS integration and neighbor selection. No peer source is vendored or linked into MicroSimulator.

Two perpendicular rods of radius ½ and centerline length 2 lie along x and y. Centers are (0,0,2) and (½,¼,3+g). In consistent numerical units, each mass is 1, the NUFEB coefficient is 4, and cutoff is 1/128. The peer's force magnitude is 8g for 0 < g < 1/128 and zero otherwise. Observe the lever arms as well as the magnitude.

| Gap g | Measured MicroSimulator gap | NUFEB force A, z | NUFEB torque A, y | NUFEB torque B, x |
|---:|---:|---:|---:|---:|
| −1/256 | −1/256 | 0 | 0 | 0 |
| 0 | 0 | 0 | 0 | 0 |
| 1/512 | 1/512 | 0.015625 | −0.0078125 | 0.00390625 |
| 1/256 | 1/256 | 0.03125 | −0.015625 | 0.0078125 |
| 3/512 | 3/512 | 0.046875 | −0.0234375 | 0.01171875 |
| 1/128 and 5/512 | Both matched | 0 | 0 | 0 |

**Observed CPU forces.** Four links bound at contact with sA = ¼, sB = −⅛, d₀ = 1, total stiffness 8 and total strength 0.1. The CPU produced the same three positive interior tensions as NUFEB within 10⁻⁵ in the shared numerical units. At 1/128 and 5/512 the existing group carried 0.0625 and 0.078125 while new capture was excluded. NUFEB’s force vanished at its cutoff. The comparison checks the MicroSimulator anchors and scalar tension. The torque columns are measurements from the isolated NUFEB methods. The two time integrators and complete trajectories were outside this comparison.

**iDynoMiCS 2.** Its [default pull](https://github.com/kreft/iDynoMiCS-2/blob/c88f5d7fe33d6bcd061682d90b3cf408f536e824/src/surface/collision/model/DefaultPullFunction.java) scales the interaction vector to |scalar × distance| only for 0.001 < distance < margin in its own units. Use scalar 8 and margin 1/128 in the same normalized distance sweep. All three interior samples lie in that interval. Include an extra 0.0005 sample to expose its dead band. Compare the scalar curve only. Its [point spring](https://github.com/kreft/iDynoMiCS-2/blob/c88f5d7fe33d6bcd061682d90b3cf408f536e824/src/surface/link/LinearSpring.java) is a separate reference for persistent rest length. This comparison is source-based.
