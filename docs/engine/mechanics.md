# Cell mechanics

Cells in MicroSimulator are rods that grow, push on each other and on the walls of a device, divide, and sometimes leave. This page explains how one step keeps growing rods apart, how a full space stops growth, and what division, attachment, and removal do to a cell. It matters to anyone who reads a packing density, a growth stall, or a monolayer out of a run, because each of those is a product of the choices described here.

## Surface mechanics

[ADR 0040](../development/decisions/0040-effective-mechanics.md) defines one contact law for all models. A force on a moving material point can translate a cell, turn it and oppose or assist elongation. [Material growth](growth.md#biomass) drives exchange. A [checkpoint](../reference/checkpoints.md) preserves compression and attachment history. A model chooses physical coefficients and a division rule. Pair resistance and roof elasticity are zero by default.

The following example gives a confined colony a rigid floor and an elastic upper plane. The coefficients illustrate units and are uncalibrated.

```python
import microsimulator as ms

chamber = ms.Chamber(planes=[
    ms.PlaneConstraintInit(inward_normal=(0, 0, 1)),
    ms.PlaneConstraintInit(point=(0, 0, 1), inward_normal=(0, 0, -1)),
])
model = (
    ms.Model.builder("confined")
    .inside(chamber)
    .mechanics(ms.Mechanics(
        pair_resistance=0.01,
        roof_modulus=100, roof_poisson_ratio=0.5, roof_footprint=0.25,
    ))
    .inoculate(ms.Strain("rod").with_radius(0.5), [ms.Founder(position=(0, 0, 0.5))])
    .build()
)
model.step(0.01)
```

## A cell is a rod with an identity

A capsule has a cylindrical segment of length $\ell$ and radius $r$ between two hemispherical caps. Its full length is $L=\ell+2r$. A center and a unit direction locate it in three dimensions. Growth increases its rest length $R$ at constant radius. Compression $c$ reduces the visible centerline length to $\ell=R-c$.

Each cell also has a stable identifier that never changes and is never given to another cell. Kernels work on dense arrays, so a cell's position in those arrays, its slot, moves when other cells divide or leave. The identifier is the only handle that persists, and lineage, contacts, and checkpoints all name cells by it.

## Finding contacts

Every backend finds contacts natively in two phases. The broad phase pads each capsule's bounding box, places the boxes in a hashed uniform grid, and has each cell collect candidate partners from the 27 grid boxes around its own. The narrow phase then computes, for each candidate pair, the closest points of the two centerlines, a unit normal, and a signed separation that is negative when the capsules overlap. Two nearly parallel rods lying side by side produce two contacts, one toward each end, so that the pair resists turning as well as approach.

Storage grows to hold whatever a detection finds, so the engine places no cap on the number of contacts a cell can have. Contacts are ordered by the identifiers of their cells, which makes the list the same from run to run.

When two centerlines touch or cross, the closest points coincide and give no normal. The engine then tries the cross product of the two axes, then the center separation perpendicular to the axis, then a fixed perpendicular direction, so every normal is deterministic and of unit length.

## Contact with growth

Growing rods in contact are a hard problem because two requirements pull against each other. Cells must stay apart, and a space that is full must be able to stop the growth that fills it. A scheme that commits growth first and relaxes overlaps afterwards meets neither: a colony in a closed chamber keeps elongating into itself. MicroSimulator therefore solves growth and contact as one problem, following the complementarity formulation of [Yan, Zhang, and Shelley](https://arxiv.org/abs/1811.04736) with growth that responds to load as in [Weady et al.](https://arxiv.org/abs/2405.10158).

### The problem of one substep

Consider first the normal contacts alone, with no imposed flow or elastic shortening. Each candidate contact is a row with a multiplier $g_i \ge 0$, the magnitude of its contact force along the normal. Collect the multipliers in a vector $g$. Let $\phi$ be the current signed gaps, $J$ the matrix that turns multipliers into forces and torques on cells, $M$ the drag of each cell, and $h$ the length of the substep. The gap predicted at the end of the substep is

$$
\mathrm{gap}(g) = \phi + h\,J^{\mathsf T} M^{-1} J\,g \;-\; h\,\Lambda^{\mathsf T}\bigl(\rho \circ f(\Lambda g)\bigr) + c \circ g .
$$

The second term is the separation the contact forces produce: cells move at their force divided by what resists them, which the next section describes.

The third term is the gap that growth closes. $\Lambda g$ is the axial load on each cell; a row contributes its multiplier times a lever, which is one half for a contact on a cap along the axis and zero for a contact on the side. $\rho$ is the nominal elongation rate of each cell, its growth rate times its rest length at the start of the step, and $f$ is the growth load response, a factor between zero and one. The last term is the compliance $c$ of each row, described below.

Every normal contact satisfies

$$
g_i \ge 0, \qquad \mathrm{gap}_i \ge 0, \qquad g_i\,\mathrm{gap}_i = 0 .
$$

A force acts only where a gap is closed, and forces only push. Because $f$ never increases with load, these are the optimality conditions of a convex energy, so the problem has a well-defined minimum. In a full space the multipliers rise until the loads stop growth.

The growth load response is chosen in `Mechanics` as `load`. With none, elongation ignores load. The exponential response is $f = e^{-s\,\text{load}}$ for a sensitivity $s$. The linear response is one up to a free load and falls linearly to zero at a stall load. Loads are forces in piconewtons. Shrinkage is never scaled.


### What resists a cell

Two things resist the motion of a cell, and they add.

The device's fluid drags on a cell as it does on a prolate spheroid of the cell's full length and width, by the resistance functions of [Kim and Karrila](https://doi.org/10.1016/C2013-0-04644-0). For a fluid of viscosity $\mu$ and a spheroid of half-length $a$, the drag is $6\pi\mu a\,X$ along the axis and $6\pi\mu a\,Y$ across it, with $X < Y$ for a rod, so a rod moves more easily along its axis. The torques about and across the axis have the matching forms in $8\pi\mu a^3$. A sphere recovers Stokes's $6\pi\mu r$. This is the same equivalent spheroid whose rotation in shear [flow](flow.md) uses. The drag is that of open fluid. What a nearby wall adds to it is left out: for a rod 10 to 200 nm from one wall that is between about one and ten times the open drag ([Koens and Montenegro-Johnson](https://arxiv.org/abs/2106.13352)), which stays far below the friction of a wall that presses on a cell.

At a point with center offset $a$ and signed fractional coordinate $x$ along the straight segment, the velocity is $v + \omega \times a + x \dot{\ell} u$. The load opposing elongation from force $F$ is $-x(u \cdot F)$. Sum these signed contributions before taking the positive part. The torque is $a \times F$. A pole uses $x=\pm 1/2$.

Project the relative velocity at the common contact point onto the tangent plane. Two bilateral rows with compliance $h/\zeta$ resist that slip in a substep of duration $h$. A wall uses $\zeta=f L N / 2$ for normal reaction $N$, full length $L$ and friction $f$. A pair shares its declared resistance equally among its loaded contacts. Forces on a pair are equal and opposite and the dissipated power is $\zeta \lVert v_t \rVert^2$. Zero resistance or zero pressure adds no rows. The solver holds resistance fixed during each solve, updates it from the reactions and repeats. Failure to settle triggers subdivision.

A wall force acts at the same point as the normal contact. Its resistance couples translation, rotation and elongation. The unit of $f$ is T/µm² for model time T. A resting wall with no reaction contributes no friction. The step reports the force of the fluid on the cell as `hydrodynamic_forces`. This is $Z(\mathbf u - \mathbf v)$ with fluid velocity $\mathbf u$, cell velocity $\mathbf v$ and the spheroid's translational resistance tensor $Z$.

### Balancing large wall forces

Water exerts roughly $10^{-4}$ pN per µm/min on a bacterium. Opposing walls can each exert hundreds of pN. Resolving all the wall forces independently in binary32 and subtracting them can obscure the force that drives motion. For a fixed pressure estimate, the solver eliminates the wall slip equations locally on each cell. It includes the normal equations for rigid walls that already press on the cell. Closing contacts, contacts with other cells and the nonlocal elastic response remain in the global solve.

Write $v$ for the six rigid velocities and $e$ for the rate of change of geometric length. A tangential direction contributes a row $\sqrt{\zeta}\,(t^\mathsf{T}v-qe)$, where $t$ includes the moment arm and $q$ is the signed length lever. The [local QR factorization](../../cpp/shared/contact_surface.h) combines these rows with fluid drag and the active wall springs. The quadratic part becomes $(\lVert Rv-y e\rVert^2+b e^2)/2$. For generalized force $F$ including the fluid drive and the initial wall forces, solve $R^\mathsf{T}w=F$ and $Rv=w+y e$. The contribution to axial load is $b e-y^\mathsf{T}w$ in addition to the initial wall load. The [cell response](../../cpp/shared/contact_blocks.h) solves this scalar equation together with the growth and compression laws. For a fixed cell only the axial term remains.

The solver recovers the normal reactions from the resulting motion, drops unloaded contacts, and repeats if a contact opens, a new contact loads, or resistance changes beyond tolerance. This keeps lift free of tangential resistance. The pair rows remain explicit because they couple two cells.

### Compliance

A contact is a one-sided linear spring solved implicitly. A resting contact under force $g$ overlaps by $g / k$, where $k$ is `contact_stiffness` (default $10^4$ pN/µm) between cells and `wall_stiffness` (default $2 \times 10^4$ pN/µm) against a wall, and the row's compliance is $c = 1/k$. The defaults are the stiffness of *E. coli* pressed across its width, which [Deng, Sun and Shaevitz](https://arxiv.org/abs/1104.1421) measured as 17,000 pN/µm: a cell against a rigid wall yields with its own stiffness, and two cells against each other with half of it.

Compliance keeps the problem solvable when a space holds more than it can: rigid constraints have no solution in an over-full region, whereas springs give finite forces. The price is that an overlap a jammed pair cannot recover persists as a force. The overlap accepted at the end of a substep is therefore `overlap_tolerance` (default $10^{-3}$) or, where growth responds to load, the smaller overlap that a tenth of the response's load scale presses into a contact.

A contact that starts a substep deeper than `max_overlap_recovery` (default 0.05) asks for only that much separation and is stiffened in proportion. A pair that is free to move then separates at a bounded rate, while a pair that cannot move still feels the full spring force of its overlap.

### A cell's length yields to its load

Under a steady axial load, a cell's geometric centerline length satisfies

$$
\ell = R\left(1 - \frac{F}{K}\right),
$$

for length at rest $R$, axial load $F$, and `axial_stiffness` $K$, the stiffness of the cell's wall times its cross-section. This is the elastic rod of [Tuson and colleagues](https://doi.org/10.1111/j.1365-2958.2012.08063.x), whose fit to *E. coli* growing in gels gives $K$ near 1 µN, the default. The length at rest elongates at the cell's rate times the factor of its load response, so a cell held by a wall keeps a load that its compression carries, and a cell whose load is taken away recovers its length at rest in the step that frees it.

The solve takes the yield as part of each cell's response: the rate at which its length changes falls with its load by $R / (K\,\Delta t)$ per unit of load over a substep $\Delta t$, from the load its compression holds as the substep begins. That is a spring in series with the cell's contacts, so the problem stays convex. It is exact for a load that is steady and accurate to first order in how much a cell grows in one step. A cell's `compression`, $R - \ell$, is part of its state. Daughters share their parent's in proportion to their lengths.

With yield, loads of the size bacteria exert can be stated. A cell wall stalls growth near 0.1 to 0.4 µN ([Yang and colleagues](https://doi.org/10.3389/fmicb.2018.00871)), which presses a tenth to four tenths of the length out of a cell of the default stiffness. No measurement gives the law by which the elongation of *E. coli* falls with load, so a linear response with a stall load in that range is an assumption that a model states.

### Solve and substeps

The energy is minimized by projected gradient descent with Barzilai–Borwein step lengths. Most solves end within a few hundred iterations. One that has not ended by 512 goes on with steps of the length the energy's measured curvature allows and Nesterov's extrapolation, restarted whenever a step disagrees with the change it follows. Cells that have little drag and carry large loads need this.

The iteration stops when the largest violation of the complementarity conditions, which is a length, falls below a quarter of the accepted overlap. Binary32 puts a floor under that violation: multipliers of root-mean-square size $g$ leave a gap of about $4\epsilon g$ times the largest diagonal entry of the system, for machine epsilon $\epsilon$. Every eighth iteration past the 256th measures it. A solve that has reached its floor is done if the floor is within four times the solve's tolerance, which is the accepted overlap and so the resolution of loads. The overlap that a substep accepts then includes the floor. A solve with a higher floor that does not converge fails, and its substep is tried again at half its length.

A step is divided into substeps so that no cell end elongates by more than `max_growth_fraction` radii (default 0.25) in one of them. Each substep runs the following rounds.

1. Find the cell pairs and walls within `candidate_margin` (default 0.1) and build their rows at the current geometry.
2. Solve for the multipliers and move the cells: centers by velocity, directions by rotation, lengths by the loaded elongation.
3. Find contacts that overlap at the moved geometry by more than the accepted overlap plus what their force accounts for.
4. Append a row for each and solve again from the current multipliers, until no such contact remains.

Rows are linearized at the start of a substep, so no cell may turn through more than half a radian within one. A substep that fails to converge, needs more than `max_refinements` rounds, or turns a cell too far is retried at a shorter length. Because a cell's turn is close to proportional to the substep length, the engine plans the retry from the measured turn and aims for 0.4 radians, which can shorten a substep several times at once. A substep that settles in few rounds doubles the next one. After `max_step_halvings` the step throws, and a step that throws leaves the simulation unchanged.

CPU, Metal and CUDA execute the same stages in [backend storage](architecture.md). The host reads status after pressure updates and contact refinement. A rejected trial discards its tentative motion and event clocks. Accepted compression and attachment history carry over to the next step.

### Order within a step

A model step first updates scheduled ports, fluid motion and inlet conditions. It then advances the population and its environment together.

1. Rules are evaluated for every cell from the state at the start of the step.
2. Strain changes take effect. Divisions and then removals run in ascending cell ID order.
3. Growth and contact are solved together.
4. Species, coupled rates and signals update using the accepted rest-length increments for growth-linked exchange and dilution.
5. The controller updates reservoirs and reported quantities and solves the flow again when due.

A failed `Model.step` leaves the model at the last accepted step. The [rollback record](../../cpp/core/step_rollback.hpp) covers the parent cells, next cell ID, lineage, attachments and their clocks, grid, simulation time and solver report. The controller restores its schedules, flow, reservoir levels, step count and `last_step`. Retrying with a smaller step starts from that same state. In `Model.run`, previously completed steps remain accepted.

Uptake tied to volume change is therefore charged for the growth that contact allowed, which [growth and chemistry](growth.md) builds on. The fluid's share of each cell's motion enters the solve as a known velocity, so contacts resist a flow that presses cells together or into a wall. A model built `without_mechanics()` grows its cells without contact.

## Walls and obstacles

A device confines cells with constraints: planes, spheres, axis-aligned boxes, and cylinders whose axis is along $z$. A plane permits the half-space on its inward side. Each finite constraint states whether cells live inside or outside it, so a closed chamber is one inside box, a dish is one inside cylinder, and a wall or pillar is an outside box or cylinder. Oriented boxes and tilted cylinders are not provided.

Constraints become rows in the same solve as cell contacts, with the wall stiffness. For a region cells live inside, both ends of the capsule are tested, and each face an end is near contributes its own row, which keeps an end in a corner from crossing the second wall. For an obstacle cells live outside, the engine minimizes the signed distance to the obstacle over the whole centerline, so a rod that straddles a thin wall or pillar at mid-span is caught even when both ends are clear. A rod lying against a flat face at a slight angle gets a row at each end, which stops the solve from turning its shallow end further in.

### Elastic upper plane

A positive `roof_modulus` selects the unique downward horizontal plane. This plane accepts no adhesive links. Set `roof_friction` independently of the other walls. The engine rejects fixed-gap flow with this roof. The local `wall_stiffness` represents indentation of the cell. The roof adds the compliance of a small-strain elastic half-space to the normal gap during the solve.

Both load and displacement use a Gaussian footprint of standard deviation $\sigma$. At horizontal separation $d$, with modulus $E$ and Poisson ratio $\nu$, the displacement per unit force is

$$
C(d) = \frac{1-\nu^2}{2\sqrt{\pi}\sigma E}\exp(-q) I_0(q), \qquad q=\frac{d^2}{8\sigma^2}.
$$

Here $I_0$ is the modified Bessel function. The self term is finite. The reciprocal kernel is evaluated directly for each pair of roof contacts, so a dense roof costs quadratic work per iteration. Keep the footprint fixed in physical units during refinement. `model.last_step.roof_forces` gives normal force per cell and `roof_displacements` samples the displacement above each cell center in slot order. A finite bonded layer and deformation of a moving fluid boundary are outside this model.

## Adhesion

Each cell has a distinct group for each pole and supporting surface. A manually supplied `Link.surface` of zero is an isolated tether. To recruit at an existing wall, supply its constraint ID in `surface` and the supporting face in `face`. Inside a box, faces 0 through 5 are the lower and upper bounds along x, then y, then z. Inside a cylinder, faces 0 through 2 are the barrel, bottom and top. Each face within reach can recruit independently, even when a different face is closer. Planes, spheres, the finite exterior of an obstacle and isolated tethers use face 0. A solid obstacle has one nearest exterior, so the extension of a face past its edge cannot recruit.

The group acts through the centerline end. For $n$ equal links of strength $F_b$, the solver projects their three-component force onto the ball of radius $n F_b$ during iteration. With $n$ links at centroid $A$, a new link at tip $x$ moves the centroid to $(n A+x)/(n+1)$. Recruitment at rest leaves total force unchanged. Uniform release leaves the surviving centroid unchanged.

A pole can stretch a spring by less than the spacing of floating-point coordinates far from the origin. The engine stores the anchor as the sum of `Link.point` and `Link.point_residual`. It subtracts the nearby anchor from the center before adding the pole arm and subtracting the residual. The force solve, rupture test and recruitment use the same displacement. A newly bound spring therefore starts unloaded even when the tip coordinate rounds. Checkpoints preserve both parts.

With $S$ sites per pole on each supporting surface, total binding rate is $(S-n)k_{\rm on}$ within reach. Total release rate is $n$ times the Bell rate below at the mean force per link. The device integrates hazards against separate exponential thresholds, interpolates the portion of a move within reach and evaluates the force-dependent rate at the mean of the initial and final forces. These are substep approximations. A crossing shortens the trial and the engine solves the remaining interval with the new group. Only accepted motion commits clocks and event counts. The random key uses the seed, stable cell ID, supporting face, pole, event type and counter. The engine numbers faces in constraint ID order. Declaring a box as six inward planes in the same order preserves the draws.

A group releases at its strength. A prescribed turn can already exceed that strength when the next positive substep starts. In that case the pole releases before motion. Zero duration leaves kinetics unchanged. Division transfers the inherited end's centroid and clocks. The new ends start bare. `Simulation.links()` reports occupied groups, while checkpoints also retain waiting times at empty sites.

Each link lets go at a rate that rises with the force $f$ it carries, the group's force shared among its links, by Bell's law:

$$
k_{\text{off}}(f) = k_0\, e^{f / f^\circ} ,
$$

where $k_0$ is `unbinding_rate` and $f^\circ$ is `force_scale`. A force scale of zero leaves the rate independent of force. These coefficients require calibration for the surface and preparation being modeled.

### What a dead-end channel establishes

[Yang and colleagues](https://doi.org/10.3389/fmicb.2018.00871) measured a 44% increase in the doubling time of the cell at the closed end as channel length increased from 15 to 50 µm. In channels of 100 µm or longer they observed periods of growth arrest and recovery following pressure release.

[The channel benchmark](../../python/tests/test_mother_machine.py) uses a stall load of 0.25 µN, the default axial stiffness and contact stiffnesses of $10^6$ pN/µm. The friction-only control tests for load proportional to the square of channel length. Under roughly uniform growth, speed increases with distance from the closed end. Adding up drag proportional to speed then gives a quadratic dependence on length.

For each half-minute step the benchmark divides the accepted increase in rest length by the unloaded increase. It averages this fraction over minutes 150–300 to obtain $G$. This includes every interval between attachment events. The load at the end of the step alone would miss part of the growth history.

With ten sites per pole **on each wall**, fitting the 15–50 µm ratio gives an effective strength of 215 pN per link. The number of sites depends on the number of supporting walls, so a strength fitted with one pool of sites per pole cannot be carried over. For seed 1 the fractions at 15, 30 and 50 µm are 0.879, 0.771 and 0.605. The doubling-time proxy $G(15)/G(50)$ is 1.453. This ratio is the calibration target. The strength is specific to the benchmark. The [six-channel results](../development/validation.md#channel-calibration) include the longer channels and the reason for refitting.

The longer channels test how the simulated growth fraction falls with length. The paper reports a short-channel trend in doubling time, a different observable. A time average for a single seed cannot establish the timing of growth arrest and recovery or identify a unique mechanism.

## Division

Division replaces a parent with two daughters end to end along its axis. The daughters' outer ends sit where the parent's were and their inner caps touch, so the centerline available to them is $\ell - 2r$. For a fraction $\alpha$ strictly between zero and one, the daughters receive

$$
\ell_1 = \alpha\,(\ell - 2r), \qquad \ell_2 = (1 - \alpha)\,(\ell - 2r).
$$

A parent shorter than $2r$ is rejected. Both daughters copy the parent's radius, direction, growth rate, strain, fixedness, and species concentrations, each receives a new identifier, and the lineage records the parent. The fraction is geometric; how species and plasmids are partitioned is a separate rule covered in [plasmids and contacts](../guides/plasmids-and-contacts.md).

In a model, a strain's `divides_at(length)` rule draws a division length for each cell from the given distribution and divides the cell equally when it reaches that length. A founder longer than its drawn length starts at that length, so no founder divides on its first step. The draw comes from the model's seed and the cell's identifier, which makes it repeatable.

### Daughter orientation

A daughter starts with its parent's axis $u$. Rods aligned exactly along one axis exert forces with no transverse component, so a chain of them is an equilibrium that persists indefinitely. The equilibrium is unstable: contact forces amplify any transverse offset until the chain buckles. Whether a simulated chain stays straight then depends on whether its coordinates happen to be exact. Founders along $x$ have transverse components of exactly zero and stay collinear. Founders at a heading of 0.3 rad accumulate rounding error in every placement, and the Conjugation tutorial run that way spreads about 4 µm sideways by the time it holds 35 cells.

The engine therefore turns each daughter at division. A model that states no rule uses a planar turn about $z$ drawn uniformly from $[-0.001, 0.001]$ rad. Its magnitude is a numerical convention with no experimental calibration, and the outcome is insensitive to it: in the same tutorial a bound of $10^{-6}$ rad gives a sideways spread of 4.8 µm against 5.3 µm at $10^{-3}$. A model can state another rule, and any strain can override the model's. The same rule applies with any device and with mechanics disabled.

A planar turn draws an angle $\theta$ in radians and rotates the axis about the supplied unit normal $n$ by Rodrigues' formula,

$$
u' = u \cos\theta + (n \times u)\sin\theta + n(n \cdot u)(1-\cos\theta).
$$

This preserves $n \cdot u$, so a turn about the vertical never changes how far an axis tilts out of the plane and a flat colony stays flat. The default rule in this way encodes a monolayer. Rotating both the colony and the normal rotates the result by the same amount. With an isotropic turn, the engine chooses a uniform azimuth around $u$ and uses the drawn angle as the deviation from $u$. The distribution of deviations remains a model choice. A uniform deviation with a uniform azimuth concentrates directions near the parent axis and is not uniform per unit solid angle. An exact rule keeps $u$ and draws nothing. The planar and isotropic rules use independent draws keyed by the run seed and the daughter's identifier. A normal draw and the azimuth use separate random numbers.

The initial split along the parent axis conserves the total end-to-end length. Rotation about a daughter's center can then move its tips. For each inward plane, enclosing box face or enclosing cylinder cap, let $c$ be the inward distance from the center to the face minus the radius. A rod of straight length $\ell_i$ reaches $h(u)=\ell_i |n\cdot u|/2$ along the unit normal $n$. For a turn from $u$ to $u'$, the engine chooses the shortest center translation $d$ satisfying every bound

$$
n\cdot d \ge h(u')-\max\{h(u),c\}.
$$

This prevents extra penetration while allowing existing compression. A floor alone gives the minimum lift. Adding a distant ceiling leaves it unchanged. In a corner the translation can have several components. If no translation fits or the shortest one exceeds the displacement $\ell_i\lVert u'-u\rVert/2$ of a tip under the rotation, the center stays at the split position. This keeps a turn in a narrow wedge from moving a daughter arbitrarily far along the channel. The next mechanical step handles conflicting walls, curved surfaces, finite obstacles and other cells.

In Python, `model.last_step.division_events` records the physical split time, parent pose and length, daughter IDs, and the positions, lengths and directions at placement and after motion. Each `inherited_springs` entry identifies the daughter, pole, surface and face. It gives the anchor, count, placement displacement of the inherited tip and change in the effective spring energy in pN·µm. An exposure can resolve two rods later than the split.

## Fixed cells

Fixedness is a persistent attribute of a cell that models an attached population. A fixed cell has no mobility in the contact solve: forces do not move or turn it, and flow does not carry it. Movable cells react to it as they do to a wall. It remains a living rod in every other respect. It grows at its load-scaled rate, its elongation closes the gaps of its contacts, and its chemistry and division proceed as usual.

Daughters inherit fixedness, which would make an attached colony grow without bound. A strain's `anchoring()` rule changes that: at each division the daughter nearer the founder's attachment point stays fixed and the other is released into the flow.

## Removal and washout

Cells leave a model by rule. A strain's `dies_when(condition)` removes a kind of cell, and a device's `washing_out_beyond(distance)` and `removing_cells_where(condition)` remove cells that reach an outlet or a region. The conditions are evaluated with the step's other rules, and a cell flagged to leave does not divide in that step.

Removal moves the last cell's arrays into the vacated slot, so storage stays dense and no kernel needs to know that anything happened. The moved cell keeps its identifier. Identifiers are never reused and the lineage keeps every parent record, so the ancestry of a surviving cell still resolves through ancestors that washed out.

## Mechanics is always three-dimensional

A model with no stated device has a substrate at $z = 0$. At inoculation the engine raises a founder if needed so the lower cap clears the floor, using its actual radius, length after the division draw and normalized direction. The contact solver then treats the substrate as a single plane with inward normal $(0,0,1)$. Cells can stack or tilt, and the usual wall compliance applies under load. Disabling mechanics disables wall forces too.

Use an explicit empty `Chamber` for unbounded motion. Existing documents with that device keep their original geometry. Restoring a checkpoint uses the saved positions. The low-level `Simulation` still has only the constraints its caller adds.

No setting makes the mechanics planar. A colony that starts in a plane under the default planar turn often stays there, but the turn is a rotation of an inherited direction, and it constrains nothing. A parent with a small $z$ component passes it to its daughters, and the contact solve and flow drift act in all three dimensions regardless.

Thin devices hold a monolayer through wall contact. A cavity little taller than a cell diameter leaves no room for a second layer, yet cells inside it can still sit at slightly different heights and tilt within the clearance. Walls bound the cells; they do not pin them to a plane.

Some departures from a plane are the intended response. Two rods that cross at the same center, or coincide, have a contact normal along $z$ and separate vertically until they rest a diameter apart; a model meant to be planar should not start from such overlaps. A flow with a vertical component also carries cells vertically.

Strict planar mechanics, with every center at one height and every axis in the plane, is not provided. [`scripts/diagnose_planarity.py`](../../scripts/diagnose_planarity.py) reports where and when a run first leaves a reference plane.

## Limits

By default contacts between cells are frictionless. A wall resists tangential slip in proportion to slip speed and normal reaction. There is no static friction threshold. Only surfaces can bind adhesive links. The dead-end channel benchmark combines links with wall friction. With fluid drag alone, the solver has difficulty resolving links that hold a tenth of a micronewton. A cell's length yields to its axial load and its width does not, so cells are rigid across their axis apart from the contact compliance. Bending and cell-scale hydrodynamic interactions are outside the model.

Contact stiffness trades overlap against cost. In an unconfined colony of 2,000 cells without load response, ten times the stiffness leaves a fifth of the overlap and takes about eight times the iterations. Loads grow with the size of a colony whose growth ignores them, so the stiffness needed to keep overlaps small grows with the colony.

The cost of a step is its number of solver iterations, which rises with the number of cells that push on one another through the colony. Dense colonies take on the order of a thousand iterations per step.

Two cases resolve load only coarsely. A cell squeezed directly between two walls, with no softer contact to yield, has its load known only to the accepted overlap times the wall stiffness, and the forces of a rigid jam above the stall load depend on the history of small overlaps. The exponential response never reaches zero, so a closed space keeps filling slowly.

The tests check that a cell between two walls stalls within 5% of its stall load, that a closed chamber fills to a steady single layer, and that the radial load in a free colony follows the continuum solution without fitted constants. [Testing and validation](../development/validation.md) describes how they run on each backend.
