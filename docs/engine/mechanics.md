# Cell mechanics

Cells in MicroSimulator are rigid rods that grow, push on each other and on the walls of a device, divide, and sometimes leave. This page explains how one step keeps growing rods apart, how a full space stops growth, and what division, attachment, and removal do to a cell. It matters to anyone who reads a packing density, a growth stall, or a monolayer out of a run, because each of those is a product of the choices described here.

## Selecting a mechanics version

Existing models and models that omit the version use the original laws, version 1. For the surface mechanics of [ADR 0040](../development/decisions/0040-effective-mechanics.md), set `spec.mechanics.version` to `2` or use `.mechanics(ms.Mechanics(mechanics_version=2))` on the Python builder. The low-level API uses `ContactDynamicsParameters.mechanics_version`. Choose the law before advancing the simulation. The version and the history it needs travel with the [checkpoint](../reference/checkpoints.md).

Version 2 changes how a rod transmits forces at a moving point, how surface attachments evolve and how [material growth](growth.md#biomass) enters exchange. It leaves the orientation rule explicit. Pair resistance and a deformable roof each default to zero. The following example gives a confined colony a rigid floor and an elastic upper plane. The coefficients illustrate units and are uncalibrated.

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
        mechanics_version=2, pair_resistance=0.01,
        roof_modulus=100, roof_poisson_ratio=0.5, roof_footprint=0.25,
    ))
    .inoculate(ms.Strain("rod").with_radius(0.5), [ms.Founder(position=(0, 0, 0.5))])
    .build()
)
model.step(0.01)
```

## A cell is a rod with an identity

A cell is a capsule: a cylinder of centerline length $l$ and radius $r$, closed by a hemisphere at each end, with a center and a unit direction in three dimensions. Its full length is $L = l + 2r$. Growth lengthens the cylinder and leaves the radius alone.

Each cell also has a stable identifier that never changes and is never given to another cell. Kernels work on dense arrays, so a cell's position in those arrays, its slot, moves when other cells divide or leave. The identifier is the only handle that persists, and lineage, contacts, and checkpoints all name cells by it.

## Finding contacts

Every backend finds contacts natively in two phases. The broad phase pads each capsule's bounding box, places the boxes in a hashed uniform grid, and has each cell collect candidate partners from the 27 grid boxes around its own. The narrow phase then computes, for each candidate pair, the closest points of the two centerlines, a unit normal, and a signed separation that is negative when the capsules overlap. Two nearly parallel rods lying side by side produce two contacts, one toward each end, so that the pair resists turning as well as approach.

Storage grows to hold whatever a detection finds, so the engine places no cap on the number of contacts a cell can have. Contacts are ordered by the identifiers of their cells, which makes the list the same from run to run.

When two centerlines touch or cross, the closest points coincide and give no normal. The engine then tries the cross product of the two axes, then the center separation perpendicular to the axis, then a fixed perpendicular direction, so every normal is deterministic and of unit length.

## Contact with growth

Growing rods in contact are a hard problem because two requirements pull against each other. Cells must stay apart, and a space that is full must be able to stop the growth that fills it. A scheme that commits growth first and relaxes overlaps afterwards meets neither: a colony in a closed chamber keeps elongating into itself. MicroSimulator therefore solves growth and contact as one problem, following the complementarity formulation of [Yan, Zhang, and Shelley](https://arxiv.org/abs/1811.04736) with growth that responds to load as in [Weady et al.](https://arxiv.org/abs/2405.10158).

### The problem of one substep

Each candidate contact is a row with a multiplier $g_i \ge 0$, the magnitude of its contact force along the normal. Collect the multipliers in a vector $g$. Let $\phi$ be the current signed gaps, $J$ the matrix that turns multipliers into forces and torques on cells, $M$ the drag of each cell, and $h$ the length of the substep. The gap predicted at the end of the substep is

$$
\mathrm{gap}(g) = \phi + h\,J^{\mathsf T} M^{-1} J\,g \;-\; h\,\Lambda^{\mathsf T}\bigl(\rho \circ f(\Lambda g)\bigr) + c \circ g .
$$

The second term is the separation the contact forces produce: cells move at their force divided by what resists them, which the next section describes.

The third term is the gap that growth closes. $\Lambda g$ is the axial load on each cell; a row contributes its multiplier times a lever, which is one half for a contact on a cap along the axis and zero for a contact on the side. $\rho$ is the nominal elongation rate of each cell, its growth rate times its length at the start of the step, and $f$ is the growth load response, a factor between zero and one. The last term is the compliance $c$ of each row, described below.

The solution satisfies, for every row,

$$
g_i \ge 0, \qquad \mathrm{gap}_i \ge 0, \qquad g_i\,\mathrm{gap}_i = 0 .
$$

A force acts only where a gap is closed, and forces only push. Because $f$ never increases with load, these are the optimality conditions of a convex energy, so the problem has a well-defined minimum. In a full space the multipliers rise until the loads stop growth.

The growth load response is chosen in `Mechanics` as `load`. With none, elongation ignores load. The exponential response is $f = e^{-s\,\text{load}}$ for a sensitivity $s$. The linear response is one up to a free load and falls linearly to zero at a stall load. Loads are forces in piconewtons. Shrinkage is never scaled.


### What resists a cell

Two things resist the motion of a cell, and they add.

The device's fluid drags on a cell as it does on a prolate spheroid of the cell's full length and width, by the resistance functions of [Kim and Karrila](https://doi.org/10.1016/C2013-0-04644-0). For a fluid of viscosity $\mu$ and a spheroid of half-length $a$, the drag is $6\pi\mu a\,X$ along the axis and $6\pi\mu a\,Y$ across it, with $X < Y$ for a rod, so a rod moves more easily along its axis. The torques about and across the axis have the matching forms in $8\pi\mu a^3$. A sphere recovers Stokes's $6\pi\mu r$. This is the same equivalent spheroid whose rotation in shear [flow](flow.md) uses. The drag is that of open fluid. What a nearby wall adds to it is left out: for a rod 10 to 200 nm from one wall that is between about one and ten times the open drag ([Koens and Montenegro-Johnson](https://arxiv.org/abs/2106.13352)), which stays far below the friction of a wall that presses on a cell.

**Version 2.** At a point with center offset $a$ and signed fractional coordinate $x$ along the straight segment, the velocity is $v + \omega \times a + x \dot l u$. The load opposing elongation from force $F$ is $-x(u \cdot F)$. Sum these signed contributions before taking the positive part. The torque is $a \times F$. A pole uses $x=\pm 1/2$.

Project the relative velocity at the common contact point onto the tangent plane. Two bilateral rows with compliance $h/\zeta$ resist that slip in a substep of duration $h$. A wall uses $\zeta=f L N / 2$ for normal reaction $N$, full length $L$ and friction $f$. A pair shares its declared resistance equally among its loaded contacts. Forces on a pair are equal and opposite and the dissipated power is $\zeta \lVert v_t \rVert^2$. Zero resistance or zero pressure adds no rows. The solver holds resistance fixed during each solve, updates it from the reactions and repeats. Failure to settle triggers subdivision.

**Version 1.** The surfaces that press on a cell rub it. A wall presses on a cell that overlaps it, with the wall stiffness times the overlap, so a floor and a roof closer together than a cell is wide press on every cell between them. Each place a wall presses on a cell rubs half the cell's length. With the environment's surface `friction` $f$, a cell of full length $L$ that walls press on with forces $N_i$ resists translation with

$$
s = f\,\frac{L}{2}\sum_i N_i ,
$$

rotation about its axis with $s r^2/2$, and rotation across its axis with $s (L^2 + 3r^2)/12$. The friction is a force per unit speed, per unit of the cell's length, and per unit of pressing force, so its unit is T/µm² for model time T. A cell that rests against a wall without overlapping it is not rubbed, and neither is a cell in open fluid: a cell that leaves a shallow trap for a deeper channel is carried by the flow. The friction is zero unless a model states it, and no measurement of it for a single cell is known, so a model that states it calibrates it against the system it describes.

The pressing forces are those of the overlaps a substep begins with, and of the overlaps predicted for the rows a later round of its solve adds.

With fluid drag $Z$, a tensor with the two translational coefficients, friction $s$, fluid velocity $\mathbf u$ at the cell, and the force $\mathbf F$ of its contacts, a cell moves at the velocity $\mathbf v$ that balances

$$
s\,\mathbf v + Z\,(\mathbf v - \mathbf u) = \mathbf F .
$$

Without contact it moves at $(s + Z)^{-1} Z\,\mathbf u$: with the fluid when only the fluid resists it, and at a share of the fluid's speed when a surface holds it back. Where the device has no flow the fluid is at rest. Each step reports the force $Z(\mathbf u - \mathbf v)$ that the fluid exerted on every cell, as `hydrodynamic_forces`. A cell that moves with the fluid feels none, and a cell held against a flow by a wall or a neighbor feels the drag of the whole flow, which its contacts carry.

Forces are in piconewtons when the viscosity is in pN·T/µm² for model time T, which is how a model passes its fluid's viscosity. Water's drag on a bacterium is small on that scale, about $10^{-4}$ pN for each µm per minute. A colony that fills a closed space with nothing but that drag to resist it is a stiff problem, because its loads rise to the stall load of its growth response while almost nothing resists its motion. The rounding of binary32 then sets the cost: loads are resolved to little better than the drag that has to balance them. The force that plates press with enters the same sums as the loads, so a hard squeeze with little friction costs the most. On the CPU, 170 steps of eight cells filling a chamber whose plates rub them with 0.01 per unit length take about 370,000 solver iterations when the plates press on each end of a cell with 4 pN, twice the stall load, and 6.5 million when they press with 100 pN.

### Compliance

A contact is a one-sided linear spring solved implicitly. A resting contact under force $g$ overlaps by $g / k$, where $k$ is `contact_stiffness` (default $10^4$ pN/µm) between cells and `wall_stiffness` (default $2 \times 10^4$ pN/µm) against a wall, and the row's compliance is $c = 1/k$. The defaults are the stiffness of *E. coli* pressed across its width, which [Deng, Sun and Shaevitz](https://arxiv.org/abs/1104.1421) measured as 17,000 pN/µm: a cell against a rigid wall yields with its own stiffness, and two cells against each other with half of it.

Compliance keeps the problem solvable when a space holds more than it can: rigid constraints have no solution in an over-full region, whereas springs give finite forces. The price is that an overlap a jammed pair cannot recover persists as a force. The overlap accepted at the end of a substep is therefore `overlap_tolerance` (default $10^{-3}$) or, where growth responds to load, the smaller overlap that a tenth of the response's load scale presses into a contact.

A contact that starts a substep deeper than `max_overlap_recovery` (default 0.05) asks for only that much separation and is stiffened in proportion. A pair that is free to move then separates at a bounded rate, while a pair that cannot move still feels the full spring force of its overlap.

### A cell's length yields to its load

What grows is a cell's length at rest. Its length is shorter than that by what the load along its axis presses out of it:

$$
L = R\left(1 - \frac{F}{K}\right),
$$

for length at rest $R$, axial load $F$, and `axial_stiffness` $K$, the stiffness of the cell's wall times its cross-section. This is the elastic rod of [Tuson and colleagues](https://doi.org/10.1111/j.1365-2958.2012.08063.x), whose fit to *E. coli* growing in gels gives $K$ near 1 µN, the default. The length at rest elongates at the cell's rate times the factor of its load response, so a cell held by a wall keeps a load that its compression carries, and a cell whose load is taken away recovers its length at rest in the step that frees it.

The solve takes the yield as part of each cell's response: the rate at which its length changes falls with its load by $R / (K\,\Delta t)$ per unit of load over a substep $\Delta t$, from the load its compression holds as the substep begins. That is a spring in series with the cell's contacts, so the problem stays convex. It is exact for a load that is steady and accurate to first order in how much a cell grows in one step. A cell's `compression`, $R - L$, is part of its state. Daughters share their parent's in proportion to their lengths.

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

The whole substep runs in the backend's own storage as native kernels on CPU, Metal, and CUDA, and the host reads one status record per round, as [the engine and its backends](architecture.md) describes. The stepping carries no state from one step to the next, so a resumed run repeats an uninterrupted one.

### Order within a step

A model step applies its rules and then advances the physics, in this order.

1. Rules are evaluated for every cell from the state at the start of the step.
2. Strain changes, divisions, and then removals are applied, in ascending identifier.
3. Growth and contact are solved together.
4. Species, coupled, and signal updates run, and see the elongation that happened.

Uptake tied to volume change is therefore charged for the growth that contact allowed, which [growth and chemistry](growth.md) builds on. The fluid's share of each cell's motion enters the solve as a known velocity, so contacts resist a flow that presses cells together or into a wall. A model built `without_mechanics()` grows its cells without contact.

## Walls and obstacles

A device confines cells with constraints: planes, spheres, axis-aligned boxes, and cylinders whose axis is along $z$. A plane permits the half-space on its inward side. Each finite constraint states whether cells live inside or outside it, so a closed chamber is one inside box, a dish is one inside cylinder, and a wall or pillar is an outside box or cylinder. Oriented boxes and tilted cylinders are not provided.

Constraints become rows in the same solve as cell contacts, with the wall stiffness. For a region cells live inside, both ends of the capsule are tested, and each face an end is near contributes its own row, which keeps an end in a corner from crossing the second wall. For an obstacle cells live outside, the engine minimizes the signed distance to the obstacle over the whole centerline, so a rod that straddles a thin wall or pillar at mid-span is caught even when both ends are clear. A rod lying against a flat face at a slight angle gets a row at each end, which stops the solve from turning its shallow end further in.

### Elastic upper plane in version 2

A positive `roof_modulus` selects the unique downward horizontal plane. This plane accepts no adhesive links. Set `roof_friction` independently of the other walls. The engine rejects fixed-gap flow with this roof. The local `wall_stiffness` represents indentation of the cell. The roof adds the compliance of a small-strain elastic half-space to the normal gap during the solve.

Both load and displacement use a Gaussian footprint of standard deviation $\sigma$. At horizontal separation $d$, with modulus $E$ and Poisson ratio $\nu$, the displacement per unit force is

$$
C(d) = \frac{1-\nu^2}{2\sqrt{\pi}\sigma E}\exp(-q) I_0(q), \qquad q=\frac{d^2}{8\sigma^2}.
$$

Here $I_0$ is the modified Bessel function. The self term is finite. The reciprocal kernel is evaluated directly for each pair of roof contacts, so a dense roof costs quadratic work per iteration. Keep the footprint fixed in physical units during refinement. `model.last_step.roof_forces` gives normal force per cell and `roof_displacements` samples the displacement above each cell center in slot order. A finite bonded layer and deformation of a moving fluid boundary are outside this model.

## Adhesion

### Version 2

Each cell has a distinct group for each pole and supporting surface. A manually supplied `Link.surface` of zero is an isolated tether. To recruit at an existing wall, supply its constraint ID. The group acts through the centerline end. For $n$ equal links of strength $F_b$, the solver projects their three-component force onto the ball of radius $n F_b$ during iteration. With $n$ links at centroid $A$, a new link at tip $x$ moves the centroid to $(n A+x)/(n+1)$. Recruitment at rest leaves total force unchanged. Uniform release leaves the surviving centroid unchanged.

With $S$ sites, total binding rate is $(S-n)k_{\rm on}$ within reach. Total release rate is $n$ times the Bell rate below at the mean force per link. The device integrates hazards against separate exponential thresholds, interpolates the portion of a move within reach and evaluates the force-dependent rate at the mean of the initial and final forces. These are substep approximations. A crossing shortens the trial and the engine solves the remaining interval with the new group. Only accepted motion commits clocks and event counts. The random key uses the seed, stable cell and surface IDs, pole, event type and counter.

A group releases at its strength. A prescribed turn can already exceed that strength when the next positive substep starts. In that case the pole releases before motion. Zero duration leaves kinetics unchanged. Division transfers the inherited end's centroid and clocks. The new ends start bare. `Simulation.links()` reports occupied groups, while checkpoints also retain waiting times at empty sites.

### Version 1

The poles of cells stick to a device's surfaces through links, which the environment's surface `adhesion` describes. A pole whose surface comes within `reach` of a wall binds links to it: over a step of length $\Delta t$, each of the pole's free `sites` binds with probability $1 - e^{-k_{\text{on}} \Delta t}$ for the `binding_rate` $k_{\text{on}}$. This is the adhesive dynamics of [Hammer and Apte](https://doi.org/10.1016/S0006-3495(92)81577-1), with links at the poles as [Duvernoy and colleagues](https://doi.org/10.1038/s41467-018-03446-y) found them for *E. coli*.

The links of a pole act together as one spring that holds the end of the cell's centerline where it was when the first of them bound. With $n$ links of `stiffness` $k$, the spring's stiffness is $n k$. It is three rows of the contact solve, one along each axis, so a step solves the force it carries together with the contacts and no step is too long for it. The links hold a point and carry no torque, so a cell held by one pole swings into line with a flow, and a cell held by both cannot turn.

Each link lets go at a rate that rises with the force $f$ it carries, the group's force shared among its links, by Bell's law:

$$
k_{\text{off}}(f) = k_0\, e^{f / f^\circ} ,
$$

with the `unbinding_rate` $k_0$ and the `force_scale` $f^\circ$. A force scale of zero leaves the rate independent of force. A link carries at most the `strength`: a group's rows are bounded at $n$ times that along each axis, and a group whose pull reaches that in magnitude lets go of them all at the end of the step. Links that let go one at a time leave the rest to carry more, which is how a pole peels off under a steady load.

Binding and letting go are drawn from the model's seed, the cell, and the time of the step, so a run repeats exactly and resumes exactly. At division each daughter keeps the links of the parent's pole that became its own, and the two poles the division made hold none until they bind. A removed cell's links go with it. `Simulation.links()` lists the groups with the force each carried as the last step ended.

Links form and let go once per step, at the geometry the step leaves. A step much longer than $1/k_0$ or $1/k_{\text{on}}$ therefore resolves neither the order of events within it nor the redistribution of load among links as they let go. The rates of bacterial links are not established by measurement and are fitted to the system being modeled.

### What a dead-end channel establishes

[Yang and colleagues](https://doi.org/10.3389/fmicb.2018.00871) grew *E. coli* in dead-end channels about as wide as a cell. The doubling time of the cell at the closed end rose in proportion to the channel's length, by 44% from 15 to 50 µm, and growth stopped in channels of 100 µm and more. [`test_mother_machine.py`](../../python/tests/test_mother_machine.py) runs that experiment with a stall load of 0.25 µN, the default axial stiffness, and contacts of $10^6$ pN/µm.

Walls that only rub the cells do not give that result. Each cell passes the walls at a speed in proportion to its distance from the closed end, so friction in proportion to speed adds up to a load on the first cell that goes as the square of the channel's length, which the test confirms. Links do give it: they hold each cell with a force that does not depend on its speed, the load on the first cell rises in proportion to the channel's length, and its growth falls in a straight line. With ten sites at a pole and one parameter fitted, a link strength of 520 pN, the doubling time is 44% longer at 50 µm than at 15 µm, a fifth of the growth is left at 100 µm, and a hundredth at 150 µm. The fitted strength holds a cell with a few nanonewtons, which is the size of the adhesion measured for single *E. coli* on glass.

The fit is to one number, and it rests on the assumption that elongation falls linearly with load. It shows that adhesion to the walls is enough to explain the measurement. It does not show that no other account would.

## Division

Division replaces a parent with two daughters end to end along its axis. The daughters' outer ends sit where the parent's were and their inner caps touch, so the centerline available to them is $l - 2r$. For a fraction $\alpha$ strictly between zero and one, the daughters receive

$$
l_1 = \alpha\,(l - 2r), \qquad l_2 = (1 - \alpha)\,(l - 2r).
$$

A parent shorter than $2r$ is rejected. Both daughters copy the parent's radius, direction, growth rate, strain, fixedness, and species concentrations, each receives a new identifier, and the lineage records the parent. The fraction is geometric; how species and plasmids are partitioned is a separate rule covered in [plasmids and contacts](../guides/plasmids-and-contacts.md).

In a model, a strain's `divides_at(length, jitter)` rule draws a division length for each cell from the given distribution and divides the cell equally when it reaches that length. A founder longer than its drawn length starts at that length, so no founder divides on its first step. The draw comes from the model's seed and the cell's identifier, which makes it repeatable.

### Daughter orientation

A daughter starts with its parent's axis $u$. Perfectly aligned rods can remain end to end indefinitely because the forces have no transverse component. By default the engine preserves this exact solution. A model can declare a turn at division, and any strain can override the model rule. The same rule applies with any device and with mechanics disabled.

A planar turn draws an angle $\theta$ in radians and rotates the axis about the supplied unit normal $n$ by Rodrigues' formula,

$$
u' = u \cos\theta + (n \times u)\sin\theta + n(n \cdot u)(1-\cos\theta).
$$

This preserves $n \cdot u$. Rotating both the colony and the normal rotates the result by the same amount. With an isotropic turn, the engine chooses a uniform azimuth around $u$ and uses the drawn angle as the deviation from $u$. The distribution of deviations remains a model choice. Both rules use independent draws keyed by the run seed and the daughter's identifier. A normal draw and the azimuth use separate random numbers.

The initial split along the parent axis conserves the total end-to-end length. Rotation about a daughter's center can then move its tips. For a single plane, the engine lifts the center along the inward normal just enough to prevent the turn from adding penetration. The required reach is $r + l_i |n \cdot u'| / 2$. A turn around the plane normal needs no lift. Competing walls and other cells are handled by the ordinary mechanical step.

In Python, `model.last_step.division_events` records the physical split time, parent pose and length, daughter IDs, and the positions, lengths and directions at placement and after motion. Each `inherited_springs` entry identifies the daughter, pole and surface. It gives the anchor, count, placement displacement of the inherited tip and change in the effective spring energy in pN·µm. An exposure can resolve two rods later than the split.

The optional legacy argument `Jitter.NONE` overrides the model with exact inheritance. `Jitter.XY` adds perturbations of at most one thousandth to the $x$ and $y$ components and `Jitter.XYZ` also perturbs $z$. The result is normalized. A strain can specify either legacy jitter or a division orientation.

## Fixed cells

Fixedness is a persistent attribute of a cell that models an attached population. A fixed cell has no mobility in the contact solve: forces do not move or turn it, and flow does not carry it. Movable cells react to it as they do to a wall. It remains a living rod in every other respect. It grows at its load-scaled rate, its elongation closes the gaps of its contacts, and its chemistry and division proceed as usual.

Daughters inherit fixedness, which would make an attached colony grow without bound. A strain's `anchoring()` rule changes that: at each division the daughter nearer the founder's attachment point stays fixed and the other is released into the flow.

## Removal and washout

Cells leave a model by rule. A strain's `dies_when(condition)` removes a kind of cell, and a device's `washing_out_beyond(distance)` and `removing_cells_where(condition)` remove cells that reach an outlet or a region. The conditions are evaluated with the step's other rules, and a cell flagged to leave does not divide in that step.

Removal moves the last cell's arrays into the vacated slot, so storage stays dense and no kernel needs to know that anything happened. The moved cell keeps its identifier. Identifiers are never reused and the lineage keeps every parent record, so the ancestry of a surviving cell still resolves through ancestors that washed out.

## Mechanics is always three-dimensional

A model with no stated device has a substrate at $z = 0$. At inoculation the engine raises a founder if needed so the lower cap clears the floor, using its actual radius, length after the division draw and normalized direction. The contact solver then treats the substrate as a single plane with inward normal $(0,0,1)$. Cells can stack or tilt, and the usual wall compliance applies under load. Disabling mechanics disables wall forces too.

Use an explicit empty `Chamber` for unbounded motion. Existing documents with that device keep their original geometry. Restoring a checkpoint uses the saved positions. The low-level `Simulation` still has only the constraints its caller adds.

No setting makes the mechanics planar. A colony that starts in a plane with `Jitter.XY` often stays there, but the jitter is a perturbation added to an inherited direction, and it constrains nothing. A parent with a small $z$ component passes it to its daughters, and the contact solve and flow drift act in all three dimensions regardless.

Thin devices hold a monolayer through wall contact. A cavity little taller than a cell diameter leaves no room for a second layer, yet cells inside it can still sit at slightly different heights and tilt within the clearance. Walls bound the cells; they do not pin them to a plane.

Some departures from a plane are the intended response. Two rods that cross at the same center, or coincide, have a contact normal along $z$ and separate vertically until they rest a diameter apart; a model meant to be planar should not start from such overlaps. A flow with a vertical component also carries cells vertically.

Strict planar mechanics, with every center at one height and every axis in the plane, is not provided. [`scripts/diagnose_planarity.py`](../../scripts/diagnose_planarity.py) reports where and when a run first leaves a reference plane.

## Limits

By default contacts between cells are frictionless, and a surface's friction on a cell rises with the cell's speed and has no threshold to overcome, so a cell that a surface rubs creeps under any force unless links hold it. Cells stick to surfaces and not to each other. Links at the loads of a dead-end channel are solved together with a surface's friction: where only the fluid resists the cells, the solve does not resolve links that hold a tenth of a micronewton. A cell's length yields to its axial load and its width does not, so cells are rigid across their axis apart from the contact compliance. Bending and cell-scale hydrodynamic interactions are outside the model.

Contact stiffness trades overlap against cost. In an unconfined colony of 2,000 cells without load response, ten times the stiffness leaves a fifth of the overlap and takes about eight times the iterations. Loads grow with the size of a colony whose growth ignores them, so the stiffness needed to keep overlaps small grows with the colony.

The cost of a step is its number of solver iterations, which rises with the number of cells that push on one another through the colony. Dense colonies take on the order of a thousand iterations per step.

Two cases resolve load only coarsely. A cell squeezed directly between two walls, with no softer contact to yield, has its load known only to the accepted overlap times the wall stiffness, and the forces of a rigid jam above the stall load depend on the history of small overlaps. The exponential response never reaches zero, so a closed space keeps filling slowly.

The tests check that a cell between two walls stalls within 5% of its stall load, that a closed chamber fills to a steady single layer, and that the radial load in a free colony follows the continuum solution without fitted constants. [Testing and validation](../development/validation.md) describes how they run on each backend.
