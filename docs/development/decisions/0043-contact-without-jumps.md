# ADR 0043: a contact force without jumps

- Status: accepted
- Date: 2026-12-24

## Context

A model of cells that push on each other has one history only if the force between two cells varies continuously with where they are. A pair of rods makes that harder than it looks, because the natural description of their contact changes kind. Rods side by side touch along a stretch and need two contact points to resist turning, while rods that cross touch at one. A rule that switches between the two changes the force at the switch, by up to half for rods that slide past each other's ends, and changes the moment that turns them from tens of pN µm to nothing.

Centerlines that meet are worse. The force there is largest and has no direction, and any direction a rule picks gives the pair two motions: the rods can part along it or against it, since on either side the push points away from the other rod ([`Crossing`](../../../lean/MicroSimulator/Mechanics/Contact/Crossing.lean)). A document can state this case by putting two founders at one place.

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

## Consequences

- Rods whose centerlines meet exactly do not push on each other. Two founders at one place stay there until growth, division, or another cell moves one of them. A planar arrangement of rods stays planar.
- Compared with a rule that switches between one contact and two, colonies grown from 16 seeds each show no change that the spread between seeds does not cover, in extent, packing, shape, and local alignment. That holds for free colonies of 1,024 cells and for 256 cells in a channel 10 µm wide. The solver takes 7% fewer iterations on the free colonies and the same number in the channel.
- A pair just past the end of the length it shares pushes with half the force of a pair well inside it.
- The weight has a place in the contact record that the backends share, and each backend computes it in its own narrow phase.
