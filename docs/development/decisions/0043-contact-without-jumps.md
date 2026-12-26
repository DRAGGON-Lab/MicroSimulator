# ADR 0043: a contact force without jumps

- Status: accepted
- Date: 2026-12-24

## Context

A model of cells that push on each other has one history only if the force between two cells varies continuously with where they are. A pair of rods makes that harder than it looks, because the natural description of their contact changes kind. Rods side by side touch along a stretch and need two contact points to resist turning, while rods that cross touch at one. A rule that switches between the two changes the force at the switch, by up to half for rods that slide past each other's ends, and changes the moment that turns them from tens of pN µm to nothing.

Centerlines that meet are worse. The force there is largest and has no direction, and any direction a rule picks gives the pair two motions: the rods can part along it or against it, since on either side the push points away from the other rod ([`Crossing`](../../../lean/MicroSimulator/Mechanics/Contact/Force/Crossing.lean)). A document can state this case by putting two founders at one place.

## Decision

A pair always has two contact points in principle, and their places and weights vary continuously with the pair. Let $\sigma$ be the sine of the angle between the axes, $r_1$ and $r_2$ the radii, and $o$ the length of the first rod that the projection of the second covers. Then

$$
\lambda = \min\bigl(1, (\sigma / 0.1)^2\bigr), \qquad
\beta = (1 - \lambda)\,\min\Bigl(1, \frac{o}{r_1 + r_2}\Bigr) .
$$

Each point starts at one end of the covered length, paired with the point of the second rod nearest to it, and moves the fraction $\lambda$ of the way to the closest points of the two centerlines. Each has the share $(1 + \beta) / 2$ of a full contact. Where $\beta = 0$ the two are the same point, and the pair has one contact.

A contact whose two points are a distance $d$ apart has the weight

$$
w = \frac{1 + \beta}{2}\,\min\Bigl(1, \frac{2 d}{\min(r_1, r_2)}\Bigr)
$$

and pushes with $w$ times the force of a full contact. The last factor is one until two cells of equal radius overlap by three quarters of their width.

The square in $\lambda$ is what makes the closest points usable. They move at a rate that grows as $1/\sigma^2$ when rods come close to parallel, and $\lambda$ falls as fast.

In the solve, a contact of weight $w$ has its row scaled by $\sqrt w$: its unit force, torques, levers, offset, and the most it pulls. Its compliance stays as it is. The force is then $w$ times the spring's, and the diagonal of the problem keeps the size it has for full contacts, where dividing the compliance by $w$ would let a contact of little weight set the solver's step length.

### Obstacles

An obstacle that cells live outside pushes as a smaller convex body $K$ with a skin of thickness $\rho = r/20$, or the obstacle's least half-extent if that is less. A point $p$ of the centerline is a distance $\delta(p) = |p - \pi_K(p)|$ from $K$, where $\pi_K$ takes the nearest point of $K$. The contact there has separation $\delta - \rho - r$, its normal lies along $p - \pi_K(p)$, and it has the weight $\min(1, \delta/\rho)$. Because $\pi_K$ moves no farther than $p$ does, the normal turns continuously around an edge. On a flat face the skin changes nothing, and at the seam between two flush blocks the surface dips by about $\rho^2 / 2(r + \rho)$, a thousandth of the radius. A thicker skin deepens that seam and rounds the mouths of narrow traps. [`WallForce`](../../../lean/MicroSimulator/Mechanics/Contact/Force/WallForce.lean) proves that this force and its moment change by at most a multiple of how far the cell moves.

Each end of the centerline is a contact. The third is at the point $s$ between them that minimizes $\delta(s)^2 + 10^{-3} s^2$, with $s$ measured from the middle of the cell. The second term picks one point where the cell lies flat, and makes the point move continuously. The weight of the third contact also has the factor $\min(1, (\delta_{\mathrm{end}} - \delta(s)) / \rho)$, where $\delta_{\mathrm{end}}$ is the distance of the nearer end, so that it vanishes where an end is as near.

### The load along a cell

A contact at the place $s$ along a cell of length $l$ presses on it along its axis with its force times a lever. For a rod that is $\max(0, s a) / l$, where $a$ is the part of the contact's outward normal along the axis, and for a sphere it is $|a|/2$. On a rod of almost no length the first jumps as the contact passes from one end to the other, by up to half of $|a|$ however short the rod is. With $l_0$ a tenth of the cell's radius, the lever is

$$
\frac{\max(0, s a)}{\max(l, l_0)} + \Bigl(1 - \min\bigl(1, \tfrac{l}{l_0}\bigr)\Bigr) \frac{|a|}{2} ,
$$

which is that of a rod from the length $l_0$ on and that of a sphere at the length zero. A contact at an end of the cell has the same lever under all three. [`Load`](../../../lean/MicroSimulator/Mechanics/Contact/Force/Load.lean) proves that the load of cells and walls that push has no jump.

### Accepting a substep

A substep is accepted when each overlap is no more than its force presses in. The test is made on the row the solve works with, scaled by $\sqrt w$, and to one tolerance for every row, because that is how far the solve carries each of them. Where the weight fades that test says nothing, since a contact of no weight has no force at any depth. A substep therefore also may not deepen an overlap by more than 0.05 µm beyond where it began, once the overlap reaches the depth at which cells of a pair begin to lose their push, or at which a centerline enters a wall. A substep that does is tried again at a shorter length, so a cell can be pressed through another and cannot leap through it.

## Consequences

- Rods whose centerlines meet exactly do not push on each other. Two founders at one place stay there until growth, division, or another cell moves one of them. A planar arrangement of rods stays planar.
- Compared with a rule that switches between one contact and two, colonies grown from 16 seeds each show no change that the spread between seeds does not cover, in extent, packing, shape, and local alignment. That holds for free colonies of 1,024 cells and for 256 cells in a channel 10 µm wide. The solver takes 7% fewer iterations on the free colonies and the same number in the channel.
- The force on a cell that tips over the edge of a box or cylinder has no jump, where a rule that keeps only the nearest point of the centerline moves the push from one end of the cell to the other. Eight colonies grown against the walls of a trap hold 257 to 277 cells, and 256 to 279 with contacts that jump at those edges.
- A cell placed with its centerline inside an obstacle stays there until something moves it.
- A pair just past the end of the length it shares pushes with half the force of a pair well inside it.
- The weight has a place in the contact record that the backends share, and each backend computes it in its own narrow phase.
