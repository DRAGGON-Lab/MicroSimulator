# Protein-mediated cell adhesion on the CPU

**Experimental CPU runs only.** Standard validation rejects protein-mediated bonds until the Lean model covers them. Use `ms.cpu(experimental_cell_adhesion=True)` explicitly when building a model or loading a checkpoint. Neither the model nor the checkpoint saves that permission. Other validation rules still apply.

Define adhesion on a species once. Any two strains expressing that species can bind to one another. A reporter can display the protein level without acquiring its adhesive behavior.

```python
import microsimulator as ms

glass = ms.Surface(adhesion=ms.Adhesion(
    binding_rate=2.0, unbinding_rate=0.05, sites=4,
    reach=0.05, stiffness=10.0, strength=0.6, force_scale=0.3,
))
floor = ms.PlaneConstraintInit(point=(0, 0, 0), inward_normal=(0, 0, 1))
chamber = ms.Chamber(planes=[floor]).with_surface(glass)

A = ms.Species("A")
B = ms.Species("B").with_cell_adhesion(
    half_density=0.25, basal_rate=0.0,
    binding_rate=3.0, unbinding_rate=0.1, sites=16,
    reach=0.05, stiffness=8.0, strength=0.4, force_scale=0.2,
)
producer = ms.Strain("producer").expresses(A, 0.1).expresses(B, 0.3)

model = (
    ms.Model.builder("two-proteins").on(ms.cpu(experimental_cell_adhesion=True)).seed(42)
    .inside(chamber)
    .inoculate(producer, [
        ms.Founder(position=(0, y, 0.5), length=2, radius=0.5)
        for y in (0, 1)
    ])
    .build()
)
model.run(steps=200, dt=0.01)
print("Wall links", sum(link.count for link in model.links()))
print("Cell links", [(b.species, b.count) for b in model.cell_bonds()])
```

These values are illustrative. Each cell produces ordinary species A and adhesive species B. Inspect the law with `B.cell_adhesion`. Every strain expressing B must use the same rule. A second adhesive species would form a separate group of links between cells displaying that species. Complementary A–B recognition is outside the current model.

On the CPU with this seed the example ends with 15 wall links and 15 cell links. Set the production rate of B to zero from the start and the same cells keep 15 wall links and form no cell links. The wall law applies independently at each pole.

## From surface density to binding

For a displayed species at concentration C, visible centerline length L, compression δ and radius r, the CPU uses MicroSimulator’s resting biomass volume V and the current capsule area S.

```text
V = π r² (L + δ + 2r)            S = 2π r (L + 2r)
Q = max(C, 0) V                  ρ = Q / S
a = ρ / (half_density + ρ)       pair activity = min(a₁, a₂)
k_on = proximity × (basal_rate + binding_rate × min(a₁, a₂))
p_on = 1 − exp(−k_on Δt)
```

When amount Q is already known, its equivalent species concentration is Q/V. The model assumes uniform distribution of the displayed pool over the surface. Model transport explicitly with a precursor and a displayed species if only some of the synthesized protein reaches the membrane. Attach the adhesion rule to the displayed species. Binding leaves the species inventory unchanged.

At equal half densities, the pair activity is 0.5. At activities 0.5 and 0.25 it is 0.25. Each homophilic bond needs a partner on each cell, so increasing the more abundant partner alone cannot raise the rate. For a shared half density, taking the minimum of the two activities gives the same value as applying the response to the smaller density. [CompuCell3D AdhesionFlex](https://compucell3dreferencemanual.readthedocs.io/en/latest/adhesion_flex_plugin.html) documents this pairing rule for contact energy. Here it controls the rate of new bond formation.

Without compression, V/S = r/2. Increasing length at fixed concentration leaves density unchanged. Increasing area at fixed amount reduces it.

At every positive step, the model samples levels after division and removal, before mechanics and chemistry. Newly produced protein therefore contributes at the next step. It checks capture against the final surface gap, using a strict positive reach or exact contact and overlap at zero reach. The wall-link proximity rule gives full rate at contact and overlap. It decreases linearly to zero at `reach`. The minimum surface gap sets the rate for a new group, including when both mechanical witnesses lie outside reach. Additional links use the existing anchors’ gap. Obstacles block the anchor segment. For each eligible pair and protein, every free site draws independently with probability p_on. Two parallel contact points share one patch. Basal association requires that both cells express the protein or retain some of it.

## How a group carries force

| Parameter | Meaning |
|---|---|
| `half_density` | Positive amount per µm² at half activity. Concentration units determine the amount units. |
| `binding_rate`, `basal_rate` | Maximum protein-dependent contribution and baseline per free site, per model time. Baseline defaults to zero. |
| `sites` | Maximum parallel links per protein per pair, 1–65,535. Defaults to 1. |
| `reach` | Capture distance in µm, default 0.05. Existing links persist beyond it. |
| `stiffness` | Per link, in pN/µm. Defaults to 100. |
| `strength` | Positive rupture force per link, in pN. |
| `unbinding_rate`, `force_scale` | Unloaded release rate per link and Bell force scale in pN. Each defaults to zero. Zero scale disables force acceleration. |

For n parallel links at anchor separation d and mean rest distance d₀, the tension is bounded by n × strength. The CPU solves the spring together with fluid drag, contacts, wall links, growth and rotation.

```text
T = min(n × strength, n × stiffness × max(0, d − d₀))
k_off = unbinding_rate × exp(T / (n × force_scale))    for force_scale > 0
p_off = 1 − exp(−k_off Δt)
```

The solver removes a group reaching 99.9% of its cap and prevents recapture in the same step. Otherwise each link draws for release before free sites draw for binding. Additional links join at the existing anchors and update the mean rest distance. New links first bear load on the following step. Reduced expression affects future association. Existing links can still carry force until release or rupture.

`group.tension` is the total pN from the last accepted mechanical solve, before turnover. `group.count` is occupancy after turnover. A newly formed group reports zero tension. Ruptured groups disappear from the list. Use a smaller step to resolve fast motion, large rotations or rapid turnover.

This is a per-pair site model with equal load sharing. A cell contacting several neighbors has a separate site capacity for each neighbor. The model has no global protein budget, individual spatial link coordinates or contact-area scaling.

## Growing colony in the trap

The [Python trap example](../../examples/microfluidic_trap_adhesion.py) produces B at 0.2 and degrades it at 0.1 times its concentration. Growth dilutes B separately. From the repository root, run it with an explicit CPU context.

```python
from examples.microfluidic_trap_adhesion import build
import microsimulator as ms

context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_cell_adhesion=True)
model = build(context)
model.run(steps=400, dt=0.02)
print(len(model.ids()), sum(group.count for group in model.cell_bonds()))
```

For the desktop app, launch the executable with `MICROSIMULATOR_EXPERIMENTAL_CELL_ADHESION=1` in its environment. This opts CPU sessions in for the lifetime of that process. Select CPU and paste the example into the Python editor. Leave the variable unset for standard sessions. The CLI and library document validators remain strict.

## Reproduce the checks

Run these commands with the Python extension built from this checkout.

```sh
python scripts/check_adhesion_trigger.py
python -m pytest -q python/tests/test_cell_adhesion.py
```

The [signal-driven example](../../scripts/check_adhesion_trigger.py) converts a synthetic precursor into displayed protein and counts real bonds. The no-signal, no-transfer and no-partner controls produce zero cell links and preserve the same wall-link history. The example also checks exact checkpoint continuation. The [mechanical notes](cell-cell-adhesion.md) describe the independent NUFEB-2 comparison.
