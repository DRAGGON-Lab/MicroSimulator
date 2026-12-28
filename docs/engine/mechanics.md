# Cell mechanics

Cells in MicroSimulator are rigid rods that grow, push on each other and on the walls of a device, divide, and sometimes leave. This page explains how one step keeps growing rods apart, how a full space stops growth, and what division, attachment, and removal do to a cell. It matters to anyone who reads a packing density, a growth stall, or a monolayer out of a run, because each of those is a product of the choices described here.

## A cell is a rod with an identity

A cell is a capsule: a cylinder of centerline length $l$ and radius $r$, closed by a hemisphere at each end, with a center and a unit direction in three dimensions. Its full length is $L = l + 2r$. Growth lengthens the cylinder and leaves the radius alone.

Each cell also has a stable identifier that never changes and is never given to another cell. Kernels work on dense arrays, so a cell's position in those arrays, its slot, moves when other cells divide or leave. The identifier is the only handle that persists, and lineage, contacts, and checkpoints all name cells by it.

## Finding contacts

Every backend finds contacts natively in two phases. The broad phase pads each capsule's bounding box, places the boxes in a hashed uniform grid, and has each cell collect candidate partners from the 27 grid boxes around its own. The narrow phase then computes, for each candidate pair, the closest points of the two centerlines, a unit normal, and a signed separation that is negative when the capsules overlap. Two nearly parallel rods lying side by side produce two contacts, one toward each end of the length they share, so that the pair resists turning as well as approach.

Storage grows to hold whatever a detection finds, so the engine places no cap on the number of contacts a cell can have. Contacts are ordered by the identifiers of their cells, which makes the list the same from run to run.

Each contact has a weight, the share of a full contact's force that it pushes with, and the weights make the force on a pair vary without a jump as the pair moves ([ADR 0043](../development/decisions/0043-contact-without-jumps.md)). Three things change continuously. As two rods turn apart, both contacts move to the closest points of the centerlines, which they reach when the sine of the angle between the axes is 0.1, and their weights fall from one each to one between them. As two rods side by side slide past each other's ends, the weights fall in the same way once the length they share is less than the sum of their radii. And where the closest points of two centerlines are less than half a radius apart, the weight falls in proportion to their distance, because centerlines that meet have no normal to push along.

Two rods whose centerlines meet exactly therefore do not push on each other. They rest there until growth, division, or another cell moves one of them, after which they part. Give founders separate places.

## Contact with growth

Growing rods in contact are a hard problem because two requirements pull against each other. Cells must stay apart, and a space that is full must be able to stop the growth that fills it. A scheme that commits growth first and relaxes overlaps afterwards meets neither: a colony in a closed chamber keeps elongating into itself. MicroSimulator therefore solves growth and contact as one problem, following the complementarity formulation of [Yan, Zhang, and Shelley](https://arxiv.org/abs/1811.04736) with growth that responds to load as in [Weady et al.](https://arxiv.org/abs/2405.10158).

### The problem of one substep

Each candidate contact is a row with a multiplier $g_i$, its contact force along the normal, which is positive where it pushes. Collect the multipliers in a vector $g$. Let $\phi$ be the current signed gaps, $J$ the matrix that turns multipliers into forces and torques on cells, $M$ the drag of each cell, and $h$ the length of the substep. The gap predicted at the end of the substep is

$$
\mathrm{gap}(g) = \phi + h\,J^{\mathsf T} M^{-1} J\,g \;-\; h\,\Lambda^{\mathsf T}\bigl(\rho \circ f(\Lambda g)\bigr) + c \circ g .
$$

The second term is the separation the contact forces produce: cells move at their force divided by what resists them, which the next section describes.

The third term is the gap that growth closes. $\Lambda g$ is the axial load on each cell; a row contributes its multiplier times a lever, which is one half for a contact on a cap along the axis and zero for a contact on the side. A cell shorter than a tenth of its radius has a lever between that of a rod and that of a sphere ([ADR 0043](../development/decisions/0043-contact-without-jumps.md)). $\rho$ is the nominal elongation rate of each cell, its growth rate times its full length, caps included, at the start of the step, and $f$ is the growth load response, a factor between zero and one. The last term is the compliance $c$ of each row, described below. A contact of weight $w$ has its row of $J$ and $\Lambda$ and its gap $\phi$ scaled by $\sqrt w$, which makes its force $w$ times that of a full contact.

The solution satisfies, for every row,

$$
g_i \ge -H_i, \qquad \mathrm{gap}_i \ge 0, \qquad (g_i + H_i)\,\mathrm{gap}_i = 0 ,
$$

where $H_i$ is the most the contact pulls. It is zero for a wall and for cells that do not [hold on to each other](#cells-that-hold-on-to-each-other). There a force acts only where a gap is closed, and it only pushes. Because $f$ never increases with load, these are the optimality conditions of a convex energy, so the problem has a well-defined minimum. In a full space the multipliers rise until the loads stop growth.

The growth load response is chosen in `Mechanics` as `load`. With none, elongation ignores load. The exponential response is $f = e^{-s\,\text{load}}$ for a sensitivity $s$. The linear response is one up to a free load and falls linearly to zero at a stall load. Loads are forces in piconewtons. Shrinkage is never scaled.


### What resists a cell

Two things resist the motion of a cell, and they add.

The device's fluid drags on a cell as it does on a prolate spheroid of the cell's full length and width, by the resistance functions of [Kim and Karrila](https://doi.org/10.1016/C2013-0-04644-0). For a fluid of viscosity $\mu$ and a spheroid of half-length $a$, the drag is $6\pi\mu a\,X$ along the axis and $6\pi\mu a\,Y$ across it, with $X < Y$ for a rod, so a rod moves more easily along its axis. The torques about and across the axis have the matching forms in $8\pi\mu a^3$. A sphere recovers Stokes's $6\pi\mu r$. This is the same equivalent spheroid whose rotation in shear [flow](flow.md) uses. The drag is that of open fluid. What a nearby wall adds to it is left out: for a rod 10 to 200 nm from one wall that is between about one and ten times the open drag ([Koens and Montenegro-Johnson](https://arxiv.org/abs/2106.13352)), which stays far below the friction of a wall that presses on a cell.

The surfaces that press on a cell rub it. A wall presses on a cell that overlaps it, with the wall stiffness times the overlap, so a floor and a roof closer together than a cell is wide press on every cell between them. Each place a wall presses on a cell rubs half the cell's length. With the environment's surface `friction` $f$, a cell of full length $L$ that walls press on with forces $N_i$ resists translation with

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

### Cells that swim

A cell that swims pushes the fluid backward along its axis $\mathbf p$ and is pushed forward as hard. A strain's `swims` states the speed $w$ that this thrust gives the cell through fluid that nothing else disturbs, so the thrust is $\zeta_\parallel w$, with $\zeta_\parallel$ the fluid's drag along the axis. It joins the balance of forces:

$$
s\,\mathbf v + Z\,(\mathbf v - \mathbf u) = \mathbf F + \zeta_\parallel w\,\mathbf p .
$$

Since $Z\mathbf p = \zeta_\parallel\mathbf p$, this is the balance of a cell that does not swim in fluid of velocity $\mathbf u + w\mathbf p$, and that is how the solver takes it. Contacts, friction and links act on a swimmer as they do on any cell, and a wall that stops one bears its thrust.

The force reported for a cell that swims is the drag and the thrust together, $Z(\mathbf u + w\mathbf p - \mathbf v)$, because the fluid takes the opposite of both. A cell that nothing touches exerts no net force on the fluid at any speed. What it does stir, by pushing at one end and dragging at the other, falls off faster with distance than the flow a force makes, and the model leaves it out.

A strain's `tumbles` turns cells at the start of a step, each with the probability $1 - e^{-\alpha\,\Delta t}$ for its rate $\alpha$. Two steps then leave a run whole as often as the one step that covers them. The new direction is drawn from all directions alike, or in the x/y plane with `tumbles_in_plane`. The turn is immediate and does not look for room. It also takes no account of what holds the cell, so it can part two cells that [hold on to each other](#cells-that-hold-on-to-each-other).

### Compliance

A contact is a one-sided linear spring solved implicitly. A resting contact under force $g$ overlaps by $g / k$, where $k$ is `contact_stiffness` (default $10^4$ pN/µm) between cells and `wall_stiffness` (default $2 \times 10^4$ pN/µm) against a wall, and the row's compliance is $c = 1/k$. The defaults are the stiffness of *E. coli* pressed across its width, which [Deng, Sun and Shaevitz](https://arxiv.org/abs/1104.1421) measured as 17,000 pN/µm: a cell against a rigid wall yields with its own stiffness, and two cells against each other with half of it.

Compliance keeps the problem solvable when a space holds more than it can: rigid constraints have no solution in an over-full region, whereas springs give finite forces. The price is that an overlap a jammed pair cannot recover persists as a force. The overlap accepted at the end of a substep is therefore `overlap_tolerance` (default $10^{-3}$) or, where growth responds to load, the smaller overlap that a tenth of the response's load scale presses into a contact.

A contact that starts a substep deeper than 0.05 asks for only that much separation and is stiffened in proportion. A pair that is free to move then separates at a bounded rate, while a pair that cannot move still feels the full spring force of its overlap.

### A cell's length yields to its load

What grows is a cell's length at rest. A steady load along its axis presses it to a shorter one:

$$
L = \frac{R}{1 + F / K},
$$

for length at rest $R$, axial load $F$, and `axial_stiffness` $K$, the stiffness of the cell's wall times its cross-section. No load presses a cell to nothing, and a load of $K$ halves it. For loads well below $K$, where a cell shortens by the fraction $F/K$, this is the elastic rod of [Tuson and colleagues](https://doi.org/10.1111/j.1365-2958.2012.08063.x), whose fit to *E. coli* growing in gels gives $K$ near 1 µN, the default. The length at rest elongates at the cell's rate times its full length $R+2r$ and the factor of its load response, so a cell held by a wall keeps a load that its compression carries, and a cell whose load is taken away recovers its length at rest.

The compression $C = R - L$ follows the load with a short delay, because a cell that shortens moves its ends through the fluid:

$$
\frac{dC}{dt} = \frac{1}{\tau}\left(\frac{L F}{K} - C\right), \qquad \tau = \frac{\zeta\,(L + 2r)}{12 K}.
$$

Here $\zeta$ is the fluid's drag on the cell along its axis. Each part of the cell moves toward the middle at a speed in proportion to its distance from it, and the mean square of those speeds gives the twelfth. For a bacterium in water at the default stiffness the delay is a few billionths of a second, far below any step, and it shows only for soft cells in a thick fluid. It matters to the model itself, because a length that answered its load at once would not always be [one length](../development/decisions/0034-yielding-length.md).

The solve takes the yield as part of each cell's response: the rate at which its length changes falls with its load by $L / (K(\Delta t + \tau))$ per unit of load over a substep $\Delta t$, from the load its compression holds as the substep begins. That is a spring in series with the cell's contacts, so the problem stays convex. It is exact for a load that is steady and accurate to first order in how much a cell grows in one step. A cell's `compression`, $R - L$, is part of its state. Daughters share their parent's in proportion to their lengths.

[Yang and colleagues](https://doi.org/10.3389/fmicb.2018.00871) estimated a stall force of 0.1 to 0.4 µN (100,000 to 400,000 pN) from compressed *E. coli* in narrow channels. That estimate depends on cell dimensions and elastic assumptions. A linear law with a stall load in this range is one possible model for those conditions. The illustrative 200 pN in the trap example is on a different force scale.

### Reading growth under load

A positive growth rule gives the specific rate at zero load. For the final accepted substep, `model.last_step.axial_loads` gives each cell's axial load in pN and `model.last_step.loaded_growth_rates` gives its nominal rate times the configured load factor, both indexed by cell slot. The latter measures the rate at which rest length grows. Elastic compression and rebound can make the visible length change more slowly or more quickly. The two arrays are empty until a positive-duration step with mechanics completes, including after loading a checkpoint.

The default response (`None`) keeps the nominal rate under load. To model mechanical inhibition, state a response such as `linear_load(stall_load)` or `exponential_load(sensitivity)` and specify how motion is resisted. Test unloaded cells, confinement and release separately. A substrate with no pressing force can have little surface friction even at high density.

[Figure 2 of the oscillator study](https://doi.org/10.3389/fbioe.2020.00893) reports a radial average from simulations of a confined monolayer growing against viscous resistance. That profile is useful for comparison under similar conditions. An open colony can also relieve stress by growing upwards. The solver uses contact forces to determine load, so local conditions can give two equally crowded cells different rates.

### Solve and substeps

The energy is minimized by projected gradient descent with Barzilai–Borwein step lengths. Most solves end within a few hundred iterations. One that has not ended by 512 goes on with steps of the length the energy's measured curvature allows and Nesterov's extrapolation, restarted whenever a step disagrees with the change it follows. Cells that have little drag and carry large loads need this.

The iteration stops when the largest violation of the complementarity conditions, which is a length, falls below nine tenths of the accepted overlap. A tighter solve costs more than it returns: at a quarter of the accepted overlap, colonies in the open and in a dish take two to three times the iterations, and end with the same number of cells and the same size to within what the seed changes. A violation is also an error in a force, by the stiffness of the contact. Where growth responds to load, the solve therefore goes on until that error is within a twentieth of the response's load scale at the stiffer of the cells and the walls, so that a cell stalls at its stall load to within 5%. Binary32 puts a floor under that violation: multipliers of root-mean-square size $g$ leave a gap of about $4\epsilon g$ times the largest diagonal entry of the system, for machine epsilon $\epsilon$. Every eighth iteration past the 256th measures it. A solve that has reached its floor is done if the floor is within the accepted overlap, which is the resolution of loads. The overlap that a substep accepts then includes the floor. A solve with a higher floor that does not converge fails, and its substep is tried again at half its length.

A step is divided into substeps so that in none of them does a cell end elongate by more than a quarter of the cell's radius, or a cell swim farther than its radius. Each substep runs the following rounds.

1. Find the cell pairs and walls within 0.1 of each other and build their rows at the current geometry.
2. Solve for the multipliers and move the cells: centers by velocity, directions by rotation, lengths by the loaded elongation.
3. Find contacts that overlap at the moved geometry by more than the accepted overlap plus what their force accounts for.
4. Append a row for each and solve again from the current multipliers, until no such contact remains.

Rows are linearized at the start of a substep, so no cell may turn through more than half a radian within one. A substep that fails to converge, needs more than ten rounds, or turns a cell too far is retried at a shorter length. Because a cell's turn is close to proportional to the substep length, the engine plans the retry from the measured turn and aims for 0.4 radians, which can shorten a substep several times at once. A substep that settles in few rounds doubles the next one. After twelve halvings the step throws, and a step that throws leaves the simulation unchanged.

The whole substep runs in the backend's own storage as native kernels on CPU, Metal, and CUDA, and the host reads one status record per round, as [the engine and its backends](architecture.md) describes. The stepping carries no state from one step to the next, so a resumed run repeats an uninterrupted one.

### Order within a step

A model step first updates scheduled ports, fluid motion and inlet conditions. It then advances the population and its environment together.

1. Rules are evaluated for every cell from the state at the start of the step.
2. Strain changes take effect. Divisions and then removals run in ascending cell ID order.
3. Growth and contact are solved together.
4. Species and signal updates use the material growth from the step.
5. The model updates reservoirs and reported quantities and solves the flow again when due.

If any stage fails, [rollback](../../cpp/core/step_rollback.hpp) restores the last accepted state, including cell IDs, lineage, links, signal grid, flow, reservoirs, time, step count and reports. A smaller retry starts from that state. During `Model.run`, any earlier successful steps remain in effect.

Uptake tied to volume change is therefore charged for the growth that contact allowed, which [growth and chemistry](growth.md) builds on. The fluid's share of each cell's motion enters the solve as a known velocity, so contacts resist a flow that presses cells together or into a wall. A model built `without_mechanics()` grows its cells without contact.

## Walls and obstacles

A device confines cells with constraints: planes, spheres, axis-aligned boxes, and cylinders whose axis is along $z$. A plane permits the half-space on its inward side. Each finite constraint states whether cells live inside or outside it, so a closed chamber is one inside box, a dish is one inside cylinder, and a wall or pillar is an outside box or cylinder. Oriented boxes and tilted cylinders are not provided.

Constraints become rows in the same solve as cell contacts, with the wall stiffness. For a region cells live inside, both ends of the capsule are tested, and each face an end is near contributes its own row, which keeps an end in a corner from crossing the second wall. An obstacle that cells live outside is also tested where the centerline comes nearest to it, so a rod that straddles a thin wall or pillar at mid-span is caught even when both ends are clear.

The push of an obstacle varies continuously as a cell slides or tips over its edge. Edges are rounded by a twentieth of the cell's radius, so the direction of the push turns as the cell passes, and the contact between the ends gains its force as that point comes nearer than either end. An obstacle does not push a cell whose centerline lies deeper inside it than that rounding, so a founder has to be placed clear of obstacles.

### Cells that hold on to each other

Many bacteria stick to their neighbors, through proteins on their surfaces or through the polymers they shed. A strain's `sticks_to` states the most force $H$, in piconewtons, with which a cell and a touching cell of a strain pull at each other to stay together. It only lowers the bound of the contact between them from zero to $-H$, so what holds two cells is solved together with what pushes them apart, and no step is too long for it.

The same spring carries the pull. A contact pulled with a force $f < H$ is open by $f/k$, and one pulled harder than $H$ lets the cells part. Beyond the gap $s = H/k$ to which $H$ stretches the spring, the pull falls in a straight line to nothing at a gap of $d = 0.1$, so that at a gap $\varphi$ it is

$$
\min\left(k\varphi,\; H\,\frac{d - \varphi}{d - s}\right), \qquad 0 \le \varphi \le d .
$$

The pull has no jump. If it stopped at once at some gap, two cells just within it would stay together under a force that parts two cells just outside of it, and the least change of a cell's place would decide which. A cell that a steady force pulls off speeds up as it goes, because the pull it leaves behind grows weaker. The spring has to reach $H$ before the pull is gone, so $H$ has to stay below 0.1 of the contact stiffness, 1,000 pN at its default. Two cells that come within the reach of each other draw together, and hold on as hard each time. Two nearly parallel cells touch in two places and hold on at both.

A pull acts along the contact's normal. Cells that hold on to each other still slide over one another without friction, and only the drag of the fluid resists that. A pull does not stretch a cell: like the pull of a link it relieves compression, and the load on elongation is never below zero.

That makes the fluid matter. In water, a clump of growing cells that slide almost freely is a problem the solve does not resolve much beyond a hundred cells, and the step fails with an error that says so. Cells that stick live among polymers far more viscous than water, and the device's fluid states that. It still costs more to solve. With a pull of 5 pN, a doubling time of 30 minutes, a step of half a minute, and a clump that grows from 900 to 1,700 cocci, a step takes about a hundred times the iterations of cells that do not stick at 1 Pa·s, a thousand times the viscosity of water, and about twelve times at 10 Pa·s. Rods at 10 Pa·s take less than a third of what they take at 1 Pa·s.

### Cells that stay joined

A strain's `chains` states the strength, in piconewtons, of a joint between the two daughters of a division. A joint is a spring between the tip at the upper end of one cell's axis and the tip at the lower end of the next cell's, the points where the two caps touch when the cells lie in line. It is three rows of the contact solve, one along each axis, like a group of links, with the second cell where the links have a fixed point. The tips of two daughters coincide at division, so a joint starts at rest. The joints of the parent go to the daughters that inherit its tips, which keeps the cells of a chain in order however often they divide.

The spring is a tenth as stiff as a contact, 1,000 pN/µm at the default, so a joint that carries 100 pN is open by 0.1 µm. The solve sets no limit on what a joint carries. One that carried more than its strength over a step lets go as the step ends, and so does one where a cell has become one of a strain that forms no chains. A joint between two strains carries the less of their strengths.

A joint holds two points together and carries no torque. What resists a bend is the contact between the two caps beside it: with their tips together, caps of radius $r$ whose axes make an angle $\theta$ overlap by $2r(1 - \cos(\theta/2))$, about $r\theta^2/4$. Small bends are therefore almost free and large ones are not. The bending stiffness of a real filament's wall is not modeled.

The joint and the contact beside it work against each other, which takes the solver many iterations, and the more so the less the fluid resists. A growing chain of 1,024 cells at 1 Pa·s takes about 5,000 iterations a step, twice what as many free cells take. In water a chain of 128 cells takes about 20,000, where free cells take about 200.

## Adhesion

The poles of cells stick to a device's surfaces through links, which the environment's surface `adhesion` describes. A pole whose surface comes within `reach` of a wall binds links to it: over a step of length $\Delta t$, each of the pole's free `sites` binds with probability $1 - e^{-k_{\text{on}} h \Delta t}$ for the `binding_rate` $k_{\text{on}}$ and the nearness $h$ of the pole to the wall. The nearness is one for a pole that touches the wall and falls in a line to zero as the gap widens to the reach, so the least change of a cell's place cannot decide whether it binds at the full rate or not at all. This is the adhesive dynamics of [Hammer and Apte](https://doi.org/10.1016/S0006-3495(92)81577-1), with links at the poles as [Duvernoy and colleagues](https://doi.org/10.1038/s41467-018-03446-y) found them for *E. coli*.

The links of a pole act together as one spring. When $m$ new links bind at the current end $x$ of the centerline, the mean anchor of the $n$ existing links moves from $A$ to $(n A + m x)/(n+m)$. The force stays the same at attachment. Uniform release leaves the mean anchor unchanged. With $n$ links of `stiffness` $k$, the spring's stiffness is $n k$. It is three rows of the contact solve, one along each axis, so a step solves the force it carries together with the contacts and no step is too long for it. The links hold a point and carry no torque, so a cell held by one pole swings into line with a flow, and a cell held by both cannot turn.

Each link lets go at a rate that rises with the force $f$ it carries, the group's force shared among its links, by Bell's law:

$$
k_{\text{off}}(f) = k_0\, e^{f / f^\circ} ,
$$

with the `unbinding_rate` $k_0$ and the `force_scale` $f^\circ$. A force scale of zero leaves the rate independent of force. The solver limits the magnitude of the three-dimensional force to $n$ times the link `strength` in every direction. The pole moves by half the change in centerline length along its end of the axis. Each link therefore contributes half its inward axial force to the load on elongation. An outward pull relieves compression. Only the total load is clamped at zero. A group that reaches its strength lets go at the end of the step. Links that let go one at a time leave the rest to carry more, which is how a pole peels off under a steady load.

Binding and letting go are drawn from the model's seed, the cell, and the time of the step, so a run repeats exactly and resumes exactly. At division each daughter keeps the links of the parent's pole that became its own, and the two poles the division made hold none until they bind. A removed cell's links go with it. `Simulation.links()` lists the groups with the force each carried as the last step ended.

Links form and let go once per step, at the geometry the step leaves. A step much longer than $1/k_0$ or $1/k_{\text{on}}$ therefore resolves neither the order of events within it nor the redistribution of load among links as they let go. The rates of bacterial links are not established by measurement and are fitted to the system being modeled.

### What a dead-end channel establishes

[Yang and colleagues](https://doi.org/10.3389/fmicb.2018.00871) grew *E. coli* in dead-end channels about as wide as a cell. The doubling time of the cell at the closed end rose in proportion to the channel's length, by 44% from 15 to 50 µm, and growth stopped in channels of 100 µm and more. [`test_mother_machine.py`](../../python/tests/test_mother_machine.py) runs that experiment with a stall load of 0.25 µN, the default axial stiffness, and contacts of $10^6$ pN/µm.

Walls that only rub the cells do not give that result. Each cell passes the walls at a speed in proportion to its distance from the closed end, so friction in proportion to speed adds up to a load on the first cell that goes as the square of the channel's length, which the test confirms. Links do give it: they hold each cell with a force that does not depend on its speed, the load on the first cell rises in proportion to the channel's length, and its growth falls in a straight line. With ten sites at a pole and one parameter fitted, a link strength of 460 pN, the doubling time is 44% longer at 50 µm than at 15 µm, a fifth of the growth is left at 100 µm, and a hundredth at 150 µm. The fitted strength holds a cell with a few nanonewtons, which is the size of the adhesion measured for single *E. coli* on glass.

The fit is to one number, and it rests on the assumption that elongation falls linearly with load. It shows that adhesion to the walls is enough to explain the measurement. It does not show that no other account would.

### Protein-mediated cell adhesion on the CPU

A species declared with `with_cell_adhesion` gives its expressing strains a shared cell adhesion law. The smaller of the two cells’ surface activities controls the rate at which free sites bind. Each protein has one group of parallel links per cell pair. If a group has $n$ links, the tension-only spring between its centerline anchors has stiffness $nk$ and rupture force $nF_{\max}$. Each link experiences one $n$th of the tension for Bell release. The CPU solver includes the spring in the contact solve, so fluid drag, growth, neighbors and wall links all contribute to the load.

Use `model.cell_bonds()` to inspect the pair IDs, protein, anchors, count and last solved tension. Wall groups stay in `model.links()`. The [API and equations](../development/conditional-adhesion.md) give an executable example and explain the step order and limits.

## Division

Division replaces a parent with two daughters end to end along its axis. The daughters' outer ends sit where the parent's were and their inner caps touch, so the centerline available to them is $l - 2r$. For a fraction $\alpha$ strictly between zero and one, the daughters receive

$$
l_1 = \alpha\,(l - 2r), \qquad l_2 = (1 - \alpha)\,(l - 2r).
$$

A parent shorter than $2r$ is rejected. Both daughters copy the parent's radius, growth rate, strain, fixedness, and species concentrations, each receives a new identifier, and the lineage records the parent. The fraction is geometric; how species and plasmids are partitioned is a separate rule covered in [plasmids and contacts](../guides/plasmids-and-contacts.md).

In a model, a strain's `divides_at(length, jitter)` rule draws a division length for each cell from the given distribution and divides the cell when it reaches that length. The daughters are equal unless the strain states `splitting_at(fraction)`, which draws $\alpha$ afresh at every division from a distribution whose every draw lies strictly between zero and one. A founder longer than its drawn length starts at that length, so no founder divides on its first step. The draw comes from the model's seed and the cell's identifier, which makes it repeatable.

The daughters take their axes from `reorienting(axis)`. `DivisionAxis.SAME`, the default, keeps the parent's axis, which is how rods divide. `ACROSS` draws an axis perpendicular to the parent's, and `ANY` draws one from every direction. With a jitter in the plane, both draw from directions in the plane. A daughter keeps its birth center whichever axis it takes, so turning it is free of overlap only when it is born a sphere; longer daughters can be born overlapping, and the contact solve then moves them apart.

The second argument of `divides_at` is the orientation jitter. `Jitter.XY`, the default, adds a perturbation of at most one thousandth to the $x$ and $y$ components of each daughter's direction, and `Jitter.XYZ` perturbs $z$ as well; the direction is then normalized. `Jitter.NONE` gives both daughters the parent's direction. The purpose is to break symmetry, since a perfectly collinear line of cells is an equilibrium that never buckles. The size of the perturbation is a numerical convention and not a measured property of cells.

## Fixed cells

Fixedness is a persistent attribute of a cell that models an attached population. A fixed cell has no mobility in the contact solve: forces do not move or turn it, and flow does not carry it. Movable cells react to it as they do to a wall. It remains a living rod in every other respect. It grows at its load-scaled rate, its elongation closes the gaps of its contacts, and its chemistry and division proceed as usual.

Daughters inherit fixedness, which would make an attached colony grow without bound. A strain's `anchoring()` rule changes that. A fixed founder is attached at one place, drawn evenly from one of its tips to the other, and at each division the daughter on that place's side of the split stays fixed and the other is released into the flow. The lineage therefore stays within a cell's length of its place.

## Removal and washout

Cells leave a model by rule. A strain's `dies_when(condition)` removes a kind of cell, and a device's `removing_cells_where(condition)` removes cells that reach an outlet or a region. The conditions are evaluated with the step's other rules, and a cell flagged to leave does not divide in that step.

Removal moves the last cell's arrays into the vacated slot, so storage stays dense and no kernel needs to know that anything happened. The moved cell keeps its identifier. Identifiers are never reused and the lineage keeps every parent record, so the ancestry of a surviving cell still resolves through ancestors that washed out.

## Mechanics is always three-dimensional

A model with no stated device has a substrate at $z = 0$. At inoculation the engine raises a founder if needed so the lower cap clears the floor, using its actual radius, length after the division draw and normalized direction. The contact solver then treats the substrate as a single plane with inward normal $(0,0,1)$. Cells can stack or tilt, and the usual wall compliance applies under load. Disabling mechanics disables wall forces too.

Use an explicit empty `Chamber` for unbounded motion. Existing documents with that device keep their original geometry. Restoring a checkpoint uses the saved positions. The low-level `Simulation` still has only the constraints its caller adds.

No setting makes the mechanics planar. A colony that starts in a plane with `Jitter.XY` often stays there, but the jitter is a perturbation added to an inherited direction, and it constrains nothing. A parent with a small $z$ component passes it to its daughters, and the contact solve and flow drift act in all three dimensions regardless.

Thin devices hold a monolayer through wall contact. A cavity little taller than a cell diameter leaves no room for a second layer, yet cells inside it can still sit at slightly different heights and tilt within the clearance. Walls bound the cells; they do not pin them to a plane.

Some departures from a plane are the intended response. Two rods that cross at the same center, or coincide, have a contact normal along $z$ and separate vertically until they rest a diameter apart; a model meant to be planar should not start from such overlaps. A flow with a vertical component also carries cells vertically.

Strict planar mechanics, with every center at one height and every axis in the plane, is not provided. [`scripts/diagnose_planarity.py`](../../scripts/diagnose_planarity.py) reports where and when a run first leaves a reference plane.

## Limits

Contacts between cells are frictionless, and a surface's friction on a cell rises with the cell's speed and has no threshold to overcome, so a cell that a surface rubs creeps under any force unless links hold it. A strain-level hold acts along the contact normal with a fixed force limit. Protein-mediated bonds on the CPU persist beyond contact and share their load across a variable number of links. Links at the loads of a dead-end channel are solved together with a surface's friction: where only the fluid resists the cells, the solve does not resolve links that hold a tenth of a micronewton. A cell's length yields to its axial load and its width does not, so cells are rigid across their axis apart from the contact compliance. Bending and cell-scale hydrodynamic interactions are outside the model.

Contact stiffness trades overlap against cost. In an unconfined colony of 2,000 cells without load response, ten times the stiffness leaves a fifth of the overlap and takes about eight times the iterations. Loads grow with the size of a colony whose growth ignores them, so the stiffness needed to keep overlaps small grows with the colony.

The cost of a step is its number of solver iterations, which rises with the number of cells that push on one another through the colony. Dense colonies take on the order of a thousand iterations per step.

Two cases resolve load only coarsely. A cell squeezed directly between two walls, with no softer contact to yield, has its load known only to the accepted overlap times the wall stiffness, and the forces of a rigid jam above the stall load depend on the history of small overlaps. The exponential response never reaches zero, so a closed space keeps filling slowly.

The tests check that a cell between two walls stalls within 5% of its stall load, that a closed chamber fills to a steady single layer, and that the radial load in a free colony follows the continuum solution without fitted constants. [Testing and validation](../development/validation.md) describes how they run on each backend.
