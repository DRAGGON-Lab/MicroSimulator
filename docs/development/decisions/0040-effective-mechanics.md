# ADR 0040: effective mechanics of growing rods on surfaces

- Status: accepted
- Date: 2026-12-13

## Context

A colony can have the right outline and get the motion of individual cells wrong. In the [recordings of isolated sisters](../sister-mechanics.md), 17 of 19 pairs lengthen while their centers approach. Free rods approach in none. Stronger attachment at the outer ends brings all 19 together, including both pairs that separated. It reduces mean distance error from 1.528 to 0.472 µm but increases opening error from 0.108 to 0.115 rad. These replays use the recorded final lengths and duration.

The [mechanical assessment](../mechanical-response.md) found a more basic problem. The engine at the start of the audit let a pole spring resist translation and rotation while the elongation that stretches the same spring feels no load. A stretched spring can carry more force when the experiment is rotated. Sliding friction resists lift. Reversible compression can return nutrient to the medium. CPU and Metal reproduce these effects and the CUDA source makes the same choices.

## Decision

**Keep the growing capsule. Change the mechanics of its moving surface.** Each interaction acts at a material point. Derive its translational force, torque and load on elongation from the work done at that point. A cell owns its material and lineage, a pair owns its interaction and the environment owns confinement, surface properties and external forcing. The measurement of a simulated image belongs in analysis. No force, length correction or random turn depends on the tutorial, archive or the way an equivalent device was declared.

This decision adopts the following design for CPU, CUDA and Metal. It revises the target mechanics in [ADR 0026](0026-contact-dynamics.md), [ADR 0033](0033-adhesive-links.md) and the definition of material volume in [ADR 0024](0024-biomass-accounting.md). The [engine chapter](../../engine/mechanics.md#surface-mechanics) describes the implementation. The numerical limits and [founder forecasts](../sister-mechanics.md#what-can-we-predict-from-a-founder) are separate checks. The forecasts do not justify a biological default.

### 1. Separate growth, deformation and observation

Use the rest centerline length $R=\ell+c$ from [ADR 0034](0034-yielding-length.md), with geometric length $\ell$ and compression $c$. Advance $R$ by realized growth. Use $\pi r^2(R+2r)$ for biomass, growth yield and concentrations expressed per unit biomass. Use the deformed capsule for contacts, displaced volume and imaging. Keep a separate geometric length increment. A zero-growth compression and release must exchange zero growth substrate at **each** step. Cancellation over a cycle is insufficient.

Preserve [the division fraction](0007-division.md) on the available centerline span. Split compression by the same fraction, so $R_1+R_2=R-2r$. Partition conserved amounts once at the split. Rollback restores both material and geometric state.

**Retain instantaneous division and rotation about each daughter's center.** This placement gives the smallest mean error of the three pivots tested. Keep exact inheritance when a model omits its orientation rule. For surface models that prescribe stochastic turns, retain independent draws in the declared plane. Fitting a second variance for correlated turns gave no improvement on held-out colonies. For the surface calibration use the existing zero-centered bounded normal law with one scale shared by the sisters. Keep the teaching preset separate. The spread visible after motion includes forces and measurement error.

Record the parent pose, daughter poses at placement and after motion, and the displacement and change in stored spring energy at each inherited pole. A prescribed turn can do work. Keep the attachment point on the substrate fixed through that turn. On the next positive-duration solve evaluate rupture at the changed extension before allowing recruitment. A zero-duration step advances no link kinetics.

**Use a forward observation model.** Project the simulated rods at the recorded frame times, apply the specified length and axis estimator and select the first frame that resolves two objects. Report the physical split time separately. A second-moment ellipse reduced the reconstructed mean absolute cap gap from 0.334 to 0.071 µm without changing any forces. Keep both measurement conventions in the benchmark and keep contact stiffness independent of this discrepancy. Reject a septal hinge, a permanent sister spring and an inferred overlap allowance for this model. The early opening discrepancy remains a calibration target.

### 2. Couple polar traction to elongation

For a point at offset $a$ from the center, let $\xi$ be its signed axial coordinate as a fraction of the straight length, with $\xi=\pm 1/2$ at the two ends. For axis $u$, translation $v$, rotation $\omega$ and force $f$ on the rod, use

$$
v_p=v+\omega\times a+(\xi\dot\ell)u,\qquad
\tau=a\times f,\qquad Q=-\xi(u\cdot f).
$$

Then $f\cdot v_p=f\cdot v+\tau\cdot\omega-Q\dot\ell$. Use this identity to assemble both the gap rate and the force response. Sum signed contributions before taking the positive part for the compressive growth and shortening laws. An outward pull relieves compression. This model has no tensile elongation beyond the rest length.

Use one three-component spring force per pole and supporting surface. Project the **vector** onto the ball of radius $nF_b$ for $n$ attached links of strength $F_b$. Apply that projection during the solve, including warm starts, extrapolation and residual evaluation. Clipping only the reported force would leave the wrong motion. A fixed tether must carry the same limiting force after an arbitrary rotation.

**New links bind without prestress.** For equal stiffness, move the effective anchor from $A$ to $(nA+mx)/(n+m)$ when $m$ links join at tip position $x$. Keep the surviving reference on uniform release. This preserves the net elastic force at recruitment and treats release as sharing the load equally. Store the count and centroid. At the force limit the group yields and releases, including when a prescribed turn has put it beyond that limit. Report only the energy of the effective spring. Individual rupture forces and the distribution of stored bond energies are outside this approximation.

Keep equal rates at both poles. Transfer surviving groups to the inherited ends and start new ends unbound. Key a group by stable cell, pole and surface identity. Never pool attachments to the floor and roof. Use accumulated hazard over accepted mechanical substeps for binding and load-dependent release. For a group of $n$ out of $S$ sites use total binding rate $(S-n)k_{\mathrm{on}}$ within reach and total release rate $n k_{\mathrm{off}}$ at the mean force per link, retaining the force dependence in ADR 0033. Integrate each rate up to a unit exponential threshold. Store accumulated hazards, thresholds, event counters and anchors in checkpoints. A rejected trial consumes no randomness. Localize threshold crossings, update the group, then solve the remaining interval. This replaces the once-per-external-step approximation for the new law.

### 3. Give the confining surface its own mechanics

Keep the default one-sided substrate at $z=0$ and explicit free 3D. Model glass and gel as distinct surfaces when a model declares a confined colony. Use a rigid lower plane and an optional, initially nonadhesive, linearly elastic upper surface. Resolve the normal reaction through contact. Apply surface drag only to motion tangent to each surface and relative to it, including the velocity from elongation. The present scalar drag resists lift as well as slip.

For a thick, small-strain gel adopt the [elastic half-space response, equation 5](https://www.unipa.it/dipartimenti/ingegneria/.content/documenti/documenti-dicam/15.pdf#page=3). A normal pressure at in-plane distance $d$ contributes displacement through $G(d)=(1-\nu^2)/(\pi E d)$, with Young's modulus $E$ and Poisson ratio $\nu$. Spread force over a finite contact footprint, integrate the self term and average displacement back with the same weights. Add the resulting symmetric compliance to the normal gap equations. Keep the physical footprint fixed during grid refinement. The existing local compliance represents indentation of the cell. Counting gel compliance there too would double the displacement.

One load must displace the roof at a second site, with reciprocal response on exchanging sites. Infinite modulus recovers a rigid roof. Check the displacement profile, lateral slip and onset of out-of-plane motion. [Grant et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC4208374/) motivate these observables. Thin bonded layers, large strains and a moving fluid boundary are outside this approximation. Reject coupling a deforming roof to a flow solve that assumes a fixed gap.

### 4. Give neighboring cells a dissipative slip law

Keep unilateral normal contact and straight rods. Implement one tangential velocity law shared by wall and pair contacts. At a contact with unit normal $n$, project relative material velocity into the tangent plane, $v_t=(I-nn^T)(v_{p,1}-v_{p,2})$. The force on the first body is $-\zeta v_t$ and the other receives its opposite at the same point. Dissipation is $\zeta\lVert v_t\rVert^2$. For a wall retain the existing pressure scaling $\zeta=f_s L N/2$ per loaded end, with surface friction $f_s$, full length $L$ and resolved normal force $N$. For a pair use a separately declared nonnegative resistance shared equally over its loaded contact points, active only under compression and zero by default. Wall friction cannot stand in for pair friction.

For step length $h$ and positive resistance, represent each tangent direction by a bilateral row with compliance $h/\zeta$ in the displacement equation. Omit zero-resistance rows. For a fixed set of resistances, eliminate the wall tangents and initially compressed rigid wall contacts by a local QR factorization on each body. Retain pair rows in the global problem. Recover the normal reactions, update resistances and repeat to convergence. Subdivide on failure. Test zero tangential force under common rigid motion and no tensile force on separation. Compare axial slip, aspect ratio and local order at matched colony sizes before fitting resistance. Do not introduce bending degrees of freedom or a generic cell attraction. Two straight axes and two centers cannot identify a bending modulus or an attractive force across a gap.

### 5. Make the environment select the forces

Use the existing [fluid momentum exchange](0036-momentum-exchange.md) in flooded devices. Never infer a meniscus from the presence of a substrate. Reserve capillarity for a declared thin liquid film with wetting and film geometry. Its interaction must come from the change of interfacial energy with separation and orientation, so it can exert torque and pull across a positive gap while permitting sliding ([Black et al.](https://pubmed.ncbi.nlm.nih.gov/40881805/)). Exclude it from the glass–gel model. No universal attraction coefficient or automatic change to flowing devices is adopted.

## Implementation order on CPU, CUDA and Metal

Implement each change in the CPU reference and both native GPU kernels before enabling it in a released model. The [source audit](../mechanical-response.md#where-the-behavior-originates) names the three implementations of each operation.

1. **Material balance and measurement.** Carry the accepted rest-length increment through the host step, species and coupled-rate kernels. Add the division event fields, forward estimators and zero-growth balance tests. Repeat under unequal division, elastic recoil, a rejected step and checkpoint continuation.
2. **Point kinematics and link groups.** Extend the [shared layout](../../../cpp/shared/contact_step_layout.h) with row kind and block identity. Replace the prohibition on signed levers for bilateral forces in [row validation](../../../cpp/core/contact_dynamics.cpp). Implement the point Jacobian, its transpose and vector projection in each native row builder and solver. Use the projected vector residual in both small and multi-group solves. Keep event detection and row updates on the backend. Return accepted state and diagnostics at the step boundary. Compare virtual work by finite differences, rotated rupture, recruitment, two-ended compression and force balance after stopping growth.
3. **Surface and pair slip, then roof compliance.** Add tangential rows with the same kinematics. Keep the normal-load iteration and roof operator resident under [ADR 0031](0031-resident-contact-steps.md). Verify a direct pairwise footprint calculation on small systems before accelerating the same operator. Check normal recoil, reciprocal displacement, rigid and frictionless limits, dissipation, force and torque balance, refinement and cost per accepted step.
4. **Inference and transfer.** Use the corrected solver for the [sister benchmark](../sister-mechanics.md), fitting attachment history before any extra resistance. Fit the turn scale by comparing the joint distribution of common rotation and opening at first visibility and at later frames, averaging over seed and the unknown split time within the imaging interval. Use an independently characterized measurement error. If the turn scale and observation error cannot be separated, publish the admissible range and leave the model parameter explicit. Report per-colony distance, opening, alignment and the fraction that separate, including the two reverse outcomes. Freeze parameters, then predict independent colonies from founder state without supplying future lengths or duration. Evaluate collective order and vertical escape separately. Keep the teaching preset explicit. The 19 replays cannot certify a biological default.

The [native model](0032-native-model.md) owns the definitions and event order. Use a single mechanical law on all backends. A model specifies the physical inputs. Correcting an error in a balance law applies to existing models too. Reject any checkpoint that lacks the state needed to resume that law. Never invent a surface identity or hazard history on resume. Expose the same data through the model schema, bindings and recorded runs. Keep random draws tied to stable identities and event counters. Keep trial state private until acceptance.

## Consequences

Correct the balance laws before fitting new coefficients. The cost is three-component projections, additional iteration for friction, and a nonlocal operator only for models that declare an elastic roof. Allocate the additional rows and roof storage only for models that use them.

[Backend conformance](../validation.md#backend-contract) requires analytical limits on each device, agreement in discrete events and tolerance-bounded continuous values over short runs, then distributions over seeds for colonies. Exercise restart and refinement on real CPU, CUDA and Metal devices. A compile check establishes buildability alone. Report missing hardware separately from results. A shared numerical error can pass every pairwise comparison.
