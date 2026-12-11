# ADR 0037: walls between the sites of the resolved flow

- Status: accepted
- Date: 2026-12-03

## Context

The resolved solver ([ADR 0023](0023-mac-stokes.md)) holds its walls on the faces between solid and fluid sites. A wall of the device that falls elsewhere is moved by up to half a spacing, so a channel a few sites wide has the wrong width by a large fraction, and a round obstacle is a staircase. The errors this gives in conductance and pressure are several percent on practical grids and do not fall steadily under refinement.

Three constraints shaped the remedy. Transport, deposition, and the cells all read one mask of solid sites, and a velocity field is valid for transport only if it carries nothing through a face that mask closes ([ADR 0029](0029-transport-over-fluid-sites.md)). The momentum solve is a conjugate gradient, so its operator has to stay symmetric and positive. And each backend holds the solve's iterations on its device, so every change to a kernel is a change on three backends.

Three schemes were measured on a manufactured Stokes flow in an annulus, against the walls on faces:

- The wall's distance in the momentum stencil only. The mean error fell at an order near 1.4.
- Faces opened wherever their center lies in fluid, with every site that has an open face given a pressure. This is the common cut-cell arrangement. Its mean error fell at second order on coarse grids and at first order on fine ones, and it makes fluid of sites the rest of the engine holds solid.
- The wall's distance in the momentum stencil, and in continuity the volume a linear profile from the wall carries through each face, on the unchanged mask. The mean error fell at second order throughout and was twenty times smaller than with walls on faces at 256 sites across.

## Decision

**A grid may state its distance from its walls, and the mask of solid sites stays as it is.** `SignalGridSpec.wall_distance` holds the distance at every site's center, positive exactly at fluid sites. A `Layout` with `resolved_flow` states it from its boxes, along the axes, which is exact for walls that face along an axis.

**A face beside a wall holds the wall's zero at the wall's distance.** Only the face's own coefficient changes, so the operator stays symmetric and positive. The difference from the wall on a face joins the face's drag, which every backend already reads, so no momentum kernel changes and the multigrid levels take the wall's distance as they took the wall on a face.

**Continuity sums the volume each face carries.** A face's velocity is multiplied by the volume a linear profile from the wall, or a parabola between two walls, carries from the wall to halfway toward the next face that carries flow. This is the one change to a kernel: the divergence reads a weight for each face.

**The velocity field holds the volume each face carries.** That is what transport conserves solute with, and it has no divergence on the unchanged mask.

**A wall is reached up to one and a half spacings away and held no nearer than a tenth of a spacing.** A reach of one spacing was measured to lose the second order. The floor bounds the face's coefficient and its weight.

## Consequences

- The conductance of a channel between sites, the conductance of a round pipe, and the pressure lost past a round pillar converge at second order. Each is a test and a benchmark gate.
- The velocity at the few faces nearest a curved or slanted wall converges at first order, because fluid that passes between two faces the mask does not join is carried through the nearest face it does join. Wall shear at single sites shares that order; its mean over a wall does not.
- A cell reads the velocity field, so within one site of a wall between sites it reads the volume a face carries and not the velocity at its center. Both fall to zero at the wall.
- The momentum flux of a fluid with inertia ([ADR 0035](0035-inertial-flow.md)) still takes its walls on faces. It is small beside a wall, where the velocity is.
- Solutes still diffuse and are stored on whole sites, so the volume of a site a wall cuts is that of a whole site.
- The shallow solver does not read the distance.
- A grid without a stated distance solves exactly as before, to the last bit.
