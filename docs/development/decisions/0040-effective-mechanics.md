# ADR 0040: effective mechanics of growing rods on surfaces

- Status: accepted
- Date: 2026-12-13

## Context

A simulation can reproduce a colony's outline while missing the motion of individual cells. In the [recordings of isolated sisters](../sister-mechanics.md#can-the-engine-reproduce-sliding), 17 of 19 pairs lengthen while their centers approach. Free rods approach in none. For each omitted colony, the replay selects outer-end attachment parameters on the other 18. It predicts approach for all 19 pairs, including both pairs that separated. This reduces the mean absolute error in center distance from 1.528 to 0.473 µm but increases the opening error from 0.108 to 0.111 rad. The replay supplies the recorded final lengths and duration.

The [mechanical assessment](../mechanical-response.md) found a more basic problem. The engine at the start of the audit let a pole spring resist translation and rotation while the elongation that stretches the same spring feels no load. A stretched spring can carry more force when the experiment is rotated. Sliding friction resists lift. Reversible compression can return nutrient to the medium. CPU and Metal reproduce these effects and the CUDA source makes the same choices.

## Decision

**Keep the growing capsule. Change the mechanics of its moving surface.** Each interaction acts at a material point. Derive its translational force, torque and load on elongation from the work done at that point. A cell owns its material and lineage, a pair owns its interaction and the environment owns confinement, surface properties and external forcing. The measurement of a simulated image belongs in analysis. No force, length correction or random turn depends on the tutorial, archive or the way an equivalent device was declared.

The CPU, CUDA and Metal backends use a single contact law. Models supply physical inputs, and corrections to the balance equations apply to existing models as well. This decision revises the mechanics in [ADR 0026](0026-contact-dynamics.md), [ADR 0033](0033-adhesive-links.md) and the definition of material volume in [ADR 0024](0024-biomass-accounting.md). The [engine chapter](../../engine/mechanics.md#surface-mechanics) describes the implementation. The numerical limits and [founder forecasts](../sister-mechanics.md#what-can-we-predict-from-a-founder) are separate checks. The forecasts do not justify a biological default.

### 1. Separate growth, deformation and observation

Use the rest centerline length $R=\ell+c$ from [ADR 0034](0034-yielding-length.md), with geometric length $\ell$ and compression $c$. Advance $R$ by realized growth. Use $\pi r^2(R+2r)$ for biomass, growth yield and concentrations expressed per unit biomass. Use the deformed capsule for contacts, displaced volume and imaging. Keep a separate geometric length increment. A zero-growth compression and release must exchange zero growth substrate at **each** step. Cancellation over a cycle is insufficient.

Preserve [the division fraction](0007-division.md) on the available centerline span. Split compression by the same fraction, so $R_1+R_2=R-2r$. Partition conserved amounts once at the split. Rollback restores both material and geometric state.

**Retain instantaneous division and rotation about each daughter's center.** This placement gives the smallest mean error of the three pivots tested. When a model omits its orientation rule, turn each daughter about the vertical by an angle drawn uniformly within 0.001 rad. Exact inheritance preserves an unstable straight chain only for founders along a coordinate axis and lets rounding error seed the buckling at any other heading, so it is an explicit choice for controlled comparisons. [The measurements](../division-orientation.md#why-a-turn-is-the-default) show that the spread is insensitive to the bound. For surface models that prescribe stochastic turns, retain independent draws in the declared plane. Fitting a second variance for correlated turns gave no improvement on held-out colonies. The [founder benchmark](../sister-mechanics.md#what-can-we-predict-from-a-founder) tests a zero-centered bounded normal distribution with one scale shared by the sisters. Keep the default turn separate from that benchmark. It is a numerical convention, and the spread visible after motion includes forces and measurement error.

After a prescribed turn, use the [shortest translation](../../engine/mechanics.md#daughter-orientation) that prevents additional penetration of flat enclosing surfaces. Solve the bounds together so redundant surfaces leave placement unchanged. Limit this correction to the displacement of a tip about the center. When the bounds conflict or require a larger displacement, leave the center in place and let contact mechanics resolve the load. This is a local placement convention. It supplies no extra force law.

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

Keep equal rates at both poles. Transfer surviving groups to the inherited ends and start new ends unbound. Key each group by stable cell ID, pole, constraint ID and supporting face. Count every interior box face, cylinder cap and barrel within reach separately, just as the normal contact solver does. A solid obstacle presents one finite exterior. Use accumulated hazard over accepted mechanical substeps for binding and load-dependent release. For a group of $n$ out of $S$ sites use total binding rate $(S-n)k_{\mathrm{on}}$ within reach and total release rate $n k_{\mathrm{off}}$ at the mean force per link, retaining the force dependence in ADR 0033. Integrate each rate up to a unit exponential threshold. Store accumulated hazards, thresholds, event counters and anchors in checkpoints. A rejected trial consumes no randomness. Localize threshold crossings, update the group, then solve the remaining interval. Several events can occur during one external step.

### 3. Give the confining surface its own mechanics

Keep the default one-sided substrate at $z=0$ and explicit free 3D. Model glass and gel as distinct surfaces when a model declares a confined colony. Use a rigid lower plane and an optional nonadhesive elastic upper surface. Resolve the normal reaction through contact. Apply surface drag only to motion tangent to each surface and relative to it, including the velocity from elongation. A purely normal recoil must do zero work against wall friction.

For a thick, small-strain gel adopt the [elastic half-space response, equation 5](https://www.unipa.it/dipartimenti/ingegneria/.content/documenti/documenti-dicam/15.pdf#page=3). A normal pressure at in-plane distance $d$ contributes displacement through $G(d)=(1-\nu^2)/(\pi E d)$, with Young's modulus $E$ and Poisson ratio $\nu$. Spread force over a finite contact footprint, integrate the self term and average displacement back with the same weights. Add the resulting symmetric compliance to the normal gap equations. Keep the physical footprint fixed during grid refinement. The existing local compliance represents indentation of the cell. Counting gel compliance there too would double the displacement.

One load must displace the roof at a second site, with reciprocal response on exchanging sites. As the modulus tends to infinity, normal compliance tends to zero. In a model document, `roofModulus: 0` selects rigid walls. [Grant et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC4208374/) motivate these observables. Thin bonded layers, large strains and a moving fluid boundary are outside this approximation. Reject coupling a deforming roof to a flow solve that assumes a fixed gap.

### 4. Give neighboring cells a dissipative slip law

Keep unilateral normal contact and straight rods. Wall and pair contacts share a tangential velocity law. At a contact with unit normal $n$, project relative material velocity into the tangent plane, $v_t=(I-nn^T)(v_{p,1}-v_{p,2})$. The force on the first body is $-\zeta v_t$ and the other receives its opposite at the same point. Dissipation is $\zeta\lVert v_t\rVert^2$. For a wall retain the existing pressure scaling $\zeta=f_s L N/2$ per loaded end, with surface friction $f_s$, full length $L$ and resolved normal force $N$. For a pair use a separately declared nonnegative resistance shared equally over its loaded contact points, active only under compression and zero by default. Wall friction cannot stand in for pair friction.

For step length $h$ and positive resistance, represent each tangent direction by a bilateral row with compliance $h/\zeta$ in the displacement equation. Omit zero-resistance rows. For a fixed set of resistances, eliminate the wall tangents and initially compressed rigid wall contacts by a local QR factorization on each body. Retain pair rows in the global problem. Recover the normal reactions, update resistances and repeat to convergence. Subdivide on failure. Test zero tangential force under common rigid motion and no tensile force on separation. Compare axial slip, aspect ratio and local order at matched colony sizes before fitting resistance. Do not introduce bending degrees of freedom or a generic cell attraction. Two straight axes and two centers cannot identify a bending modulus or an attractive force across a gap.

### 5. Make the environment select the forces

Use the existing [fluid momentum exchange](0036-momentum-exchange.md) in flooded devices. Never infer a meniscus from the presence of a substrate. Reserve capillarity for a declared thin liquid film with wetting and film geometry. Its interaction must come from the change of interfacial energy with separation and orientation, so it can exert torque and pull across a positive gap while permitting sliding ([Black et al.](https://pubmed.ncbi.nlm.nih.gov/40881805/)). Exclude it from the glass–gel model. No universal attraction coefficient or automatic change to flowing devices is adopted.

## Implementation and verification

The [native model](0032-native-model.md) sets the order of division, mechanics and chemistry. The [backend implementations](../mechanical-response.md#where-the-behavior-originates) share the following operations.

| Implemented behavior | Where to check it |
| --- | --- |
| The solver records accepted rest-length increments separately from geometric changes. The simulation passes them to dilution and exchange. | [Host step](../../../cpp/core/simulation.cpp) and [material balance tests](../../../python/tests/test_mechanical_response.py) |
| The solver applies signed axial work and bounds each group force during iteration. The wall calculation couples translation, rotation and elongation. The roof operator evaluates compliance between Gaussian contact footprints. | [Force projection and body response](../../../cpp/shared/contact_blocks.h), [wall and pair contacts](../../../cpp/shared/contact_surface.h) and [virtual work tests](../../../tests/conformance/contact_dynamics_conformance_test.cpp) |
| The device identifies the earliest event in a trial. The host retries with a shorter interval when required. Only accepted intervals advance clocks and event counts. | [Event kernels](../../../cpp/shared/contact_events.h), [host step control](../../../cpp/core/contact_dynamics.cpp) and [restart tests](../../../python/tests/test_checkpoint.py) |
| A division records the physical split, placement, inherited spring work and subsequent motion. Analysis samples the projected rods at image times. | [Placement tests](../../../python/tests/test_division_orientation.py) and [observation model](../../../scripts/compare_sister_mechanics.py) |

[Checkpoint format 14](0004-checkpoints.md) preserves surface identities, the low part of each anchor coordinate and pending event clocks. Restoring a checkpoint with missing history would require guessing the next event. The reader rejects it.

[Backend conformance](../validation.md#backend-contract) requires analytical limits on each device, agreement in discrete events and tolerance-bounded continuous values over short runs, then distributions over seeds for colonies. The [verification record](../validation.md#mechanics-verification) distinguishes device execution from compilation.

## What the observations leave open

The [conditional replay](../sister-mechanics.md#can-the-engine-reproduce-sliding) shows how inherited attachment can produce sliding. The [founder forecasts](../sister-mechanics.md#what-can-we-predict-from-a-founder) miss both colonies whose sisters separated at both nonzero turn scales and overestimate the visible two-cell duration. The archive lacks an independent estimate of axis error. The turn scale remains an explicit input.

Selecting a biological default would require independent measurement error estimates and predictions on new colonies with parameters fixed before scoring. Compare joint rotation and opening at first visibility and later frames, averaging over the unknown split time and seed. Score distance, duration and separation by colony. Collective order and vertical escape under a roof require separate observations. The [channel benchmark](../validation.md#channel-calibration) constrains one growth ratio for one preparation.

## Consequences

A confined model can have more attachment sites per pole than a fit that pooled walls. Reassess those fits. Recruitment requires candidate groups for each eligible pole and surface. Friction adds iterations to resolve pressure, and the elastic roof requires quadratic work in the number of roof contact points per iteration. A rigid roof avoids the nonlocal calculation.
