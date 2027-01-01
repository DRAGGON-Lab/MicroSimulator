# Model, `microsimulator.org/v1alpha1`

Status: **draft**. This version may change incompatibly.

A Model document states what is computed: the strains and their founding cells, the device they live in and the media it carries, the physical constants of their mechanics, and the discretization. It says nothing about any one execution. A [Run](run.md) does that.

The key words MUST, MUST NOT, SHOULD, and MAY are to be read as in RFC 2119.

## Document

A Model is a JSON object (RFC 8259).

```json
{
  "apiVersion": "microsimulator.org/v1alpha1",
  "kind": "Model",
  "metadata": { "name": "colony" },
  "spec": {
    "strains": [
      {
        "name": "cell",
        "growth": 0.5,
        "divisionLength": { "type": "Uniform", "lower": 3.2, "upper": 3.8 },
        "founders": [{}]
      }
    ]
  }
}
```

| Member | Required | Meaning |
| --- | --- | --- |
| `apiVersion` | yes | `microsimulator.org/v1alpha1`. |
| `kind` | yes | `Model`. |
| `metadata` | yes | The resource's identity. See [Metadata](#metadata). |
| `spec` | no | The model. An absent `spec` is an empty one. |
| `status` | no | An object. A reader ignores it. |

### What a reader does

A reader MUST reject a document that:

- is not strict JSON, holds an object with a key twice, or holds `NaN` or `Infinity`;
- states an `apiVersion` the reader does not implement;
- holds a member this specification does not name, at any depth outside `extensions` and `status`;
- holds `null`. A member with no value is left out;
- holds a value outside the type and bounds given for its member.

Every object is closed, so a misspelled member is an error and never a silently ignored one.

### Values

| Type | Written as | Rule |
| --- | --- | --- |
| real | a JSON number | The engine's precision is IEEE 754 binary32. A reader rounds the decimal text to the nearest binary64, then to the nearest binary32, ties to even. A magnitude above the largest finite binary32 is rejected. |
| count | a JSON number with no fractional part | At most 2^53 − 1, or less where a member says so. `3` and `3.0` are the same count. A writer SHOULD write `3`. |
| string, boolean | JSON string, JSON boolean | |
| enumerated value | a JSON string | Spelled exactly as given here, in PascalCase. |
| named list | an array of `{"name", "value"}` objects | Names are unique within one list. The order of the entries is part of the model. |

Lengths are in micrometers. See [Units](#units).

### Defaults and the normalized form

A member with a default MAY be left out, and then has that default. The defaults are part of this version: [`model.schema.json`](model.schema.json) states each as a `default`, and the tables below repeat them. An object-valued member that is left out is an empty object, whose own members take their defaults.

Some members have no default. Left out, such a member has no value: a strain with no `growth` does not grow.

The **compact form** used for saving and generating source omits an optional member when its value equals its schema default. Apply the rule from the leaves outward, using the defaults for the selected device type. Compare real parameters exactly to the declared value or its binary32 representation. Preserve array entries, members with no default and extension data. For example, an empty founder object represents one cell. Explicit `jitter: "None"` is kept, because it differs from the default.

For a valid Model or Run, normalizing the compact form MUST give the same result as normalizing the original. Compaction MUST be idempotent. Checkpoints store the complete Run with all defaults resolved.

The **normalized form** of a document is the document with:

- every member that has a default written out;
- every member with no value left out, including an empty `description`, `about`, `references`, `extensions`, or `extensionsRequired`;
- `spec.title` written out, as `metadata.name` when the document states none;
- `status` removed;
- each real spelled as the shortest decimal that round-trips the binary64 holding its binary32 value exactly, so `0.1` is written `0.10000000149011612`;
- each count spelled as an integer;
- a member that governs a feature the model does not have set to its default. These are the other members of `mechanics` and every member of `numerics.contact` when `mechanics.enabled` is false.

Serialized as RFC 8785 canonical JSON, the normalized form is the byte sequence two implementations compare. Two documents with the same normalized form state the same model.

## Metadata

| Member | Required | Rule |
| --- | --- | --- |
| `name` | yes | Lower-case letters, digits, `-`, and `.`, at most 253 characters. Each part between dots starts and ends with a letter or digit and has at most 63 characters. |

## Spec

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `title` | string | `metadata.name` | The model's name for people. Not empty. |
| `description` | string | none | |
| `units` | object | `{"length": "um", "time": "min"}` | The units the model's quantities are in. See [Units](#units). |
| `about` | object | none | Who made the model and under what terms. See [About](#about). |
| `references` | list | none | Links to outside resources. See [References](#references). |
| `extensions` | object | none | Extension data. See [Extensions](#extensions). |
| `extensionsRequired` | list of strings | none | Extensions a reader must implement. |
| `strains` | list of [strain](#strains) | `[]` | Strain names are unique. The order of strains is part of the model. |
| `environment` | [environment](#environment) | its members' defaults | Where the cells live. |
| `mechanics` | [mechanics](#mechanics) | its members' defaults | How cells push on each other and on walls. |
| `flowFeedback` | [object](#flow-feedback) | its members' defaults | How the colony resists the device's flow. |
| `degradation` | object | `{"averagingRadius": 4}` | `averagingRadius`, positive: the radius each cell's biomass is spread over when it degrades a signal or slows its diffusion. |
| `numerics` | [numerics](#numerics) | its members' defaults | The discretization. |

### Units

| Member | Value | Default | Meaning |
| --- | --- | --- | --- |
| `length` | `um` | `um` | Every length is in micrometers. No other value is legal in this version. |
| `time` | `s`, `min`, or `h` | `min` | The physical duration of one unit of model time. |

The values are UCUM codes. Every quantity is in the coherent unit built from these: a speed is a length per time, a diffusion coefficient a length squared per time, a growth rate a reciprocal time.

Forces are in piconewtons and pressures in pascals, which is one piconewton per square micrometer. A fluid's viscosity is the exception to the coherent units: it is stated in Pa·s whatever the time unit.

The levels of signals and species carry no declared unit.

### About

Every member is optional. A reader keeps them and never acts on them.

| Member | Type | Meaning |
| --- | --- | --- |
| `authors` | list | Each with a `familyName`, and optionally `givenName`, `affiliation`, and `orcid`, an ORCID as its URL: `https://orcid.org/0000-0002-1825-0097`. |
| `license` | string | An SPDX license identifier or expression. |
| `citations` | list of URIs | Publications that describe the model. |
| `derivedFrom` | list of URIs | Models this one was made from. |
| `created`, `modified` | string | RFC 3339 dates and times, such as `2026-11-28T09:30:00Z`. |
| `generator` | string | The tool that wrote the document. |

A URI here and in a reference is absolute: it starts with a scheme.

### References

A reference links the model, or something the model names, to an outside resource such as an ontology term, a taxon, or a genetic design.

```json
{
  "subject": { "type": "Species", "name": "LuxI" },
  "qualifier": "bqbiol:isVersionOf",
  "resource": "https://identifiers.org/uniprot/P12747"
}
```

| Member | Rule |
| --- | --- |
| `subject.type` | `Model`, `Strain`, `Signal`, `Species`, or `Property`. |
| `subject.name` | The name of the strain, signal, species, or property. Absent for `Model`, required otherwise. It MUST be one the model declares. |
| `qualifier` | A BioModels qualifier: `bqbiol:encodes`, `bqbiol:hasPart`, `bqbiol:hasProperty`, `bqbiol:hasTaxon`, `bqbiol:hasVersion`, `bqbiol:is`, `bqbiol:isDescribedBy`, `bqbiol:isEncodedBy`, `bqbiol:isHomologTo`, `bqbiol:isPartOf`, `bqbiol:isPropertyOf`, `bqbiol:isVersionOf`, `bqbiol:occursIn`, `bqmodel:hasInstance`, `bqmodel:is`, `bqmodel:isDerivedFrom`, `bqmodel:isDescribedBy`, or `bqmodel:isInstanceOf`. |
| `resource` | An absolute URI. An identifiers.org URI SHOULD be used where one exists. |

Subjects are addressed by name because species and properties appear in a model only as names inside its rules. A reference never changes what a model computes.

### Extensions

`extensions` is an object keyed by extension name. A reader keeps each value as written. An extension name SHOULD carry a prefix its author controls, such as `EXAMPLE_display`.

`extensionsRequired` lists the extensions a reader must implement to run the model. An extension belongs there exactly when ignoring it could change what the model computes. A reader MUST reject a model that requires an extension it does not implement.

## Strains

A strain is a kind of cell and what it does.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `name` | string | required | Not empty. |
| `radius` | real | `0.5` | Positive. The radius of a founder that states none. |
| `growth` | [expression](#expressions) | none | The rate, per unit time, at which a cell's biomass grows as a fraction of itself. The cell keeps its radius `r` and lengthens, at this rate times its length at rest plus `2r`. |
| `expression` | named expressions | `[]` | The rate of change of each intracellular species. Growth dilutes the species besides. |
| `cellAdhesion` | named adhesion laws | none | Experimental CPU runs only. Standard validation refuses nonempty declarations pending proof coverage. Each name MUST appear in this strain’s `expression`. All strains expressing the same adhesive species MUST declare the same law. |
| `exchange` | named expressions | `[]` | The amount per unit time each cell adds to a signal. Uptake is negative. |
| `degradation` | named expressions | `[]` | The rate, per unit time and per unit of the signal, at which a cell's biomass removes a signal from the medium it sits in. |
| `assignment` | named expressions | `[]` | Species held at a value after every step, in place of a rate. |
| `reactions` | list | `[]` | See [Reactions](#reactions). |
| `divisionLength` | [distribution](#distributions) | none | A cell divides in two on reaching a length drawn afresh for every cell. |
| `addsLength` | boolean | `false` | The drawn length is what the cell grows by after its birth. |
| `divisionCondition` | expression | none | A cell divides when this is not zero. A strain states this or a `divisionLength`, not both. |
| `divisionFraction` | distribution | none | A division puts two new caps on the parent, which take two radii from its centerline. The daughter at the parent's lower end takes this share of what is left, drawn afresh at every division, and the other daughter the rest. Every draw lies strictly between zero and one, so a `Normal` distribution states a `minimum` and a `maximum`. Without it the daughters are equal. |
| `jitter` | `None`, `XY`, `XYZ` | `XY` | The small random turn a daughter's axis takes at division: none, in the x/y plane, or in all three directions. |
| `divisionAxis` | `Same`, `Across`, `Any` | `Same` | Which way a daughter's axis points, before the jitter turns it: along the parent's, across it, or any way. A new axis is drawn for each daughter, in the x/y plane where `jitter` is `XY` and in all three directions otherwise. |
| `inheritance` | named distributions | `[]` | Each daughter takes the parent's level of a species times a draw. |
| `partitions` | list of lists of strings | `[]` | Groups of properties that are whole counts of things a cell copies before dividing. Each is doubled and the copies are dealt at random, so each daughter holds as many in all as its parent did. A group holds at least one property. |
| `shares` | list of strings | `[]` | Properties that are whole counts of molecules. At division each molecule goes to one of the daughters at random, with the probability of that daughter's share of the biomass. A property is not in both `shares` and `partitions`. |
| `anchors` | boolean | `false` | When a fixed cell divides, the daughter on the side of the split where its lineage is attached stays fixed and the other is released. A fixed founder is attached at one place, drawn evenly from one of its tips to the other. Otherwise both daughters of a fixed cell are fixed. |
| `swimming` | expression | none | The speed, in length per unit time, at which a cell swims along its axis through fluid that nothing else disturbs. A cell swims by a thrust, its drag along its axis times this speed, so friction and neighbors slow it and a wall can stop it. The cell pushes the fluid backward as hard as the fluid pushes it on. Needs the model's mechanics. |
| `tumbling` | expression | none | The rate, per unit time, at which a cell turns to a new direction, as it does at once. Over a step `dt` a cell turns with the probability `1 - exp(-rate dt)`, at the start of the step. A negative rate is none. A fixed cell does not turn. Needs the model's mechanics. |
| `tumblesInPlane` | boolean | `false` | Whether a tumble draws the new direction in the x/y plane. Otherwise it draws from all directions alike. |
| `cohesion` | named reals | `[]` | The most force, in pN and positive, with which a cell and a touching cell of the strain an entry names pull at each other to stay together. A strain MAY name itself. A pair of strains is stated by one of the two. The contact between them gives under a pull as it does under a push, and holds with this force once it is stretched that far. Any farther apart, the pull falls in proportion to the gap that is left, to nothing where their surfaces are 0.1 apart. Needs the model's mechanics. |
| `jointStrength` | real | `0` | Not negative. The most force, in pN, that the joint between the two daughters of a division carries. A joint holds the tip of one daughter to the tip of the other, the daughters of a joined cell keep its joints, and a joint that is pulled this hard lets go. One between cells of two strains carries the less of the two. Zero parts daughters at division. Needs the model's mechanics, a `divisionAxis` of `Same`, and no `tumbling`. |
| `diffusionInside` | real | `1` | Above zero, and at most one. How fast a signal diffuses inside a cell, as a share of its diffusivity in the medium. Where cells fill the volume fraction f, every signal diffuses (1 - 2S) / (1 + S) times as fast as in the medium, with S the sum of f (1 - d) / (2 + d) over the cells and d the share a cell states. Where the fractions add up to more than one, S is divided by their sum. Between two sites of the lattice the signal diffuses at the harmonic mean of theirs. One leaves diffusion as it is. |
| `shedding` | named expressions | `[]` | The rate at which a cell sheds matrix, per unit time, as a fraction of its own biomass. Each entry names another strain, and a particle of matrix is a cell of that strain with no length and the strain's `radius`. Over a step a cell owes `rate dt` times its biomass over that of one particle. It sheds one of the two whole numbers about that, and that many on average. Each particle starts where it touches the cell, at a place drawn evenly from the cell's surface, across its axis within the x/y plane where `jitter` is `XY`. Where the particle overlaps a wall, the place is kept with a chance equal to the distance of the particle's center from the wall over its radius, and with none where the center is past the wall. A place that is not kept is drawn again, up to eight times in all. Needs the model's mechanics. |
| `death` | expression | none | A cell leaves the model when this is not zero. |
| `transitions` | list | `[]` | See [Transitions](#transitions). |
| `initialSpecies` | named distributions | `[]` | The level of a species in a founder that states none. |
| `initialProperties` | named distributions | `[]` | The value of a property in a founder that states none. |
| `founders` | list | `[]` | See [Founders](#founders). |

An adhesive species requires mechanics. Each law states a positive `halfDensity` (amount per µm²), a nonnegative `bindingRate` (per time) and a positive `strength` (pN per link). Optional members are `sites` (1 to 65535, default 1), `stiffness` (positive, default 100 pN/µm), `reach` (default 0.05 µm), `basalRate` and `unbindingRate` (default 0 per time), and `forceScale` (default 0 pN). Rates, reach and force scale are nonnegative. A zero force scale disables force acceleration.

The amount of a species is its concentration times the resting biomass volume. Divide by the current capsule surface area to obtain density ρ. Each cell contributes activity a = ρ/(ρ + halfDensity). Each free site binds at rate basalRate + bindingRate × min(a₁, a₂) at contact. Across a positive gap this rate falls linearly to zero at reach, as for wall links. Each bound link shares the load equally with the others in that group. See the [CPU model](../../docs/development/conditional-adhesion.md).

A species is an intracellular concentration that growth dilutes. A property is a number each cell carries that only rules and reactions change: a daughter inherits it and growth does not dilute it. The property names `division length`, `anchor x`, `anchor y`, and `anchor z` are reserved: a model MAY read them in an expression and MUST NOT name them in `initialProperties`, `partitions`, `shares`, a reaction's `changes`, or a founder's `properties`.

### Reactions

A reaction changes the molecules that a cell holds in whole numbers, each kind counted by a property. Reactions happen at random, one occurrence at a time.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `changes` | named reals | required | What one occurrence adds to each property. At least one, each a whole number. |
| `propensity` | expression | required | The probability per unit time that the reaction happens next, given the counts. A negative one is none. |

A reaction that would take a count below zero does not happen. Over a step the reactions of a cell are played out exactly, with each propensity read again after every occurrence, while everything but the counts holds still. Two molecules of one kind meet in `n (n - 1) / 2` ways, which the propensity of a reaction between them states. A founder starts with the whole number nearest to what it states of every property that a reaction of its strain changes or that its strain `shares`. A step fails in which a cell may expect more than 2^20 occurrences, or in which a count reaches 2^24.

### Founders

A founder is a cell the model starts with.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `position` | 3 reals | `[0, 0, 0]` | The cell's center. |
| `direction` | 3 reals | `[1, 0, 0]` | The cell's axis. |
| `length` | real | `3.5` | The length of the cell's cylinder, between its end caps. |
| `radius` | real | none | Positive. Left out, the cell takes its strain's radius. |
| `fixed` | boolean | `false` | A fixed cell grows and exchanges, and mechanics do not move it. |
| `species` | named reals | `[]` | Levels this founder starts with, in place of its strain's. |
| `properties` | named reals | `[]` | Property values this founder starts with. |

### Transitions

A transition makes a cell of one strain become a cell of another.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `target` | string | required | The strain the cell becomes. A strain of the model. |
| `neighbors` | list of strings | `[]` | Strains of the model. Each neighbor whose strain is listed can change the cell, at a rate that falls with the gap between them. |
| `rate` | real | `0` | The rate at which a neighbor that touches the cell changes it, per unit time. At least 0. |
| `reach` | real | `0.1` | The gap at which a neighbor no longer changes the cell. Positive. |
| `condition` | expression | none | The cell changes when this is not zero. |

A transition states exactly one of a non-empty `neighbors` and a `condition`.

The gap `g` between two cells is the least distance between their centerlines less their radii. A listed neighbor changes the cell at the rate `rate * min(1, max(0, 1 - g / reach))`, so it does so at the full rate where the two touch or overlap. The rates of all neighbors add up to a rate `R`, and the cell changes within a step `dt` with the probability `1 - exp(-R dt)`.

### Distributions

A distribution is a random quantity, always an object.

| `type` | Members | Draw |
| --- | --- | --- |
| `Constant` | `value` | The value. |
| `Uniform` | `lower`, `upper` | Evenly between them. `upper` is not below `lower`. |
| `Normal` | `mean`, `deviation` | Normally about the mean. The standard deviation is not negative. |

Each MAY also state `minimum` and `maximum`, with `maximum` not below `minimum`. A draw outside them takes the bound.

### Expressions

A rule is an expression: arithmetic over signals, species, properties, and what a cell knows about itself.

| Form | Value |
| --- | --- |
| a real | The constant. |
| `{"signal": name}` | The level of the signal where the cell is. |
| `{"species": name}` | The cell's level of the species. |
| `{"property": name}` | The cell's value of the property. |
| `{"cell": terminal}` | Something the cell knows about itself. |
| `{"op": operation, "args": [...]}` | The operation applied to its operands, each an expression. |

The cell terminals are `X`, `Y`, `Z` (the position of its center), `Length`, `Radius`, `GrowthRate`, `Type` (the index of its strain in `strains`), `Volume`, `SurfaceArea`, and `VolumeChangeRate`.

| Operands | Operations |
| --- | --- |
| 1 | `Negate`, `Exponential`, `Logarithm` |
| 2 | `Add`, `Subtract`, `Multiply`, `Divide`, `Power`, `Minimum`, `Maximum`, `Less`, `LessEqual`, `Greater`, `GreaterEqual`, `Equal` |
| 3 | `Select` |

A comparison is 1 where it holds and 0 elsewhere. `Select` takes a condition and two values, and is the first value where the condition is not zero and the second elsewhere. `Logarithm` and `Exponential` are natural.

An expression object holds exactly the members of one form. `args` holds exactly as many operands as the operation takes.

Two kinds of expression are told apart by what they may read:

- A **rate** is a value of `expression` or `exchange`. It alone MAY read `VolumeChangeRate`, which exists only inside a step.
- Every other expression is a **rule**, and MUST NOT read `VolumeChangeRate`.

Any expression MAY read only signals the environment's media carry.

Uptake has no form of its own. A cell that consumes a nutrient states a negative `exchange`, usually `{"op": "Negate", "args": [...]}`.

## Environment

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `device` | [device](#devices) | `{"type": "Substrate"}` | Where the cells live. |
| `fluid` | object | its members' defaults | The liquid the device carries: `viscosity`, positive, in Pa·s, `0.001` by default, which is water at 20 °C. |
| `surface` | object | its members' defaults | What the device's walls, floor, and roof are to a cell they press on: `friction`, not negative, `0` by default. A wall presses on a cell that overlaps it, as a floor and a roof closer together than a cell is wide do, and rubs it with a force per unit speed of `friction` times the cell's length and the force it presses with. Zero is a surface that only keeps cells out. And `adhesion`, how the poles of cells stick to the surface: see [adhesion](#adhesion). |
| `reservoirs` | list of [reservoirs](#reservoirs) | `[]` | Well-mixed volumes of liquid behind the device's ports. Each name appears once. |
| `media` | list of [media](#media) | `[]` | The signals the medium carries. Each signal appears once. The order is part of the model. |
| `removal` | expression | none | Cells for which this is not zero leave the model. |

### Media

Each signal name identifies one material per model. Its medium is the sole place in the document that holds the coating. Strain exchange and degradation rules refer to the signal by name. Builders that accept a coating on those references must check that it matches the medium before writing the document. Compare definitions after applying defaults and rounding real values to binary32, including the structure of any viscosity expression.

When a builder replaces transport settings for an existing signal, a bare name preserves the coating. An explicit coating can supply a missing definition or repeat an equivalent one. Conflicting explicit coatings are an error in either order, even if a later call replaces the rate. These builder rules do not permit duplicate entries in the document.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `signal` | string | required | The signal's name. Not empty. |
| `diffusion` | real | required | How fast the signal spreads, in µm² per unit of time. Above zero. |
| `inlet` | object | its members' defaults | The concentration of media entering through a port that names none, as a function of model time. |
| `outlet` | real | `0` | The concentration just outside a port that names none, where media leaves through it. |
| `initial` | real | `0` | The concentration the fluid starts at. |
| `coating` | object | none | Experimental CPU runs only. The signal can coat cells, enter the fluid, bind to solid walls and form shed fragments. |

An `inlet` holds `initial` (default `0`), `times` (default `[]`), `values` (default `[]`), and `ramp` (default `false`). The concentration is `initial` until `times[0]` and `values[i]` from `times[i]`. With `ramp` it varies linearly from each listed value to the next and holds the last one afterwards. `times` is strictly increasing, `values` holds one concentration per time, and no concentration is negative.

A `coating` requires positive `density` (amount per µm³), positive `halfDensity` (amount per µm² at half activity) and cell `adsorption`. The nonnegative `decayRate` applies to every state, including shed fragments. The nonnegative `viscosityCoefficient` multiplies mobile concentration to give the fractional rise in viscosity. Both default to zero.

Experimental CPU runs may instead set `relativeViscosity` to an [expression](#expressions). It is mutually exclusive with `viscosityCoefficient`. Within this expression only, the sole allowed input is the enclosing signal, read as its mobile concentration in µM of polymer chains. The grid holds chains per µm³, so the evaluator divides by 602.214076. Every instruction, including both branches of `Select`, MUST produce a finite binary32 value. The result multiplies solvent viscosity and MUST equal one at zero concentration and be at least one wherever evaluated. One EPS signal may affect viscosity. This requires shallow flow. See [EPS viscosity](../../docs/engine/eps-viscosity.md) for units and calibration.

Each adsorption rule requires `bindingRate` (µm per unit time), `releaseRate` (per unit time) and `saturationDensity` (amount per µm²). Rates are nonnegative and saturation density is positive. State `wallAdsorption` and `wallAdhesion` together. State `cellAdhesion` together with `partners`, either `sameCoating` (both cells need this coating) or `anyCell` (one suffices). Both adhesion rules use the surface adhesion link parameters and require positive strength and mechanics. These rules do not enable experimental execution by themselves.

The following optional members of `coating` are for experimental CPU runs only. See [EPS transfer](../../docs/engine/eps-transfer.md) for the update order and mass balance.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `coatingReach` | boolean | `false` | Add the hydrated shell thickness to this material's adhesive range. The cell core stays the same size. |
| `depositionRate` | real | `0` | Nonnegative direct transfer rate per unit time over the contacting footprint. Requires `wallAdsorption` and `wallAdhesion`. |
| `sheddingThickness` | real | none | Positive shell thickness in µm. A thicker coating may shed one fragment per positive step. Requires `sheddingFraction` and mechanics. |
| `sheddingFraction` | real | none | Fraction of the remaining coating transferred on successful placement, above zero and at most one. Requires `sheddingThickness`. |
| `aggregateAdsorption` | object | none | Optional adsorption rule for a fragment's spherical surface, both free and wall-bound. Requires `sheddingThickness` and `sheddingFraction`. Omitting it disables capture and dissolution. |

Fragments inherit their material's density, decay, wall adhesion and pair adhesion. Attachment keeps the same fragment and contributes no additional wall film. A fragment with a positive wall link count is attached. The sum of free and attached amounts is the particulate amount.

### Reservoirs

A reservoir is a well-mixed volume of liquid outside the device, behind one or more ports of the device. What its ports carry out of the device enters it and what they carry in leaves it, so the device can deplete it or feed it back.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `name` | name | required | What a port's `reservoir` names. |
| `volume` | real | required | Positive, in cubic micrometers. |
| `initial` | named reals | `[]` | The concentration of each named signal the reservoir starts with. A signal not named starts at zero. |
| `feedFlow` | real | `0` | Not negative. The volume a feed brings in per unit of time. |
| `feed` | named reals | `[]` | The concentration of each named signal in the feed. |

An overflow carries off whatever the feed and the ports bring in beyond the reservoir's volume, at the reservoir's composition, so the volume stays constant. A reservoir with a feed is a chemostat, and one whose ports return what they take is a recirculation loop. A model whose ports draw more liquid from a reservoir than its feed and its other ports bring in cannot be advanced.

### Devices

A device is an object whose `type` names its shape.

#### `Substrate`

Omitting the device or the entire environment selects a floor at $z = 0$ with no sides or ceiling. The device has no other members. It has no signal lattice. At initialization each founder is raised just enough to clear the floor, if necessary. The minimum center height is $r + L |u_z| / 2$ for radius $r$, initial centerline length $L$ and unit direction $u$. The document retains the requested coordinates. Subsequent motion uses the usual wall contact law when mechanics is enabled.

An explicit `{"type": "Chamber"}` selects free three-dimensional space. Previously normalized documents that specify this chamber retain that behavior.

#### `Chamber`

Walls stated one by one, around an optional lattice for signals. Cells go wherever the walls let them, and media enters and leaves the lattice through its [ports](#ports), each of which opens a whole side.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `planes` | list | `[]` | Each with `point` (`[0, 0, 0]`) and `inwardNormal` (`[0, 1, 0]`). |
| `spheres` | list | `[]` | Each with `center` (`[0, 0, 0]`), `radius` (`1`), and `allowedRegion` (`Outside`). |
| `boxes` | list | `[]` | Each with `center` (`[0, 0, 0]`), `halfExtents` (`[1, 1, 1]`), and `allowedRegion` (`Outside`). |
| `cylinders` | list | `[]` | About the z axis. Each with `center` (`[0, 0, 0]`), `radius` (`1`), `halfHeight` (`1`), and `allowedRegion` (`Outside`). |
| `lattice` | object | none | The lattice the signals live on: `origin` (`[0, 0, 0]`), `shape` (required: three counts of at least 1, the sites along x, y, and z), and `spacing` (`[1, 1, 1]`). |
| `wallsBlockSignals` | boolean | `false` | Lattice sites inside a box or cylinder that keeps cells out are solid, and so are those outside one that holds them. |
| `ports` | list of [ports](#ports) | `[]` | A chamber with ports has a `lattice`. |

`allowedRegion` is `Outside` or `Inside`: the side of the surface cells are kept on.

#### `Layout`

Fluid drawn as boxes standing on a common floor at z = 0, such as a window of a chip design. The window spans 0 to `size[0]` in x and 0 to `size[1]` in y. Where boxes overlap, the fluid is as high as the tallest. Media enters and leaves through the [ports](#ports), whose spans are measured from the window's corner, and the rest of every side is wall.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `boxes` | list | required | At least one box, each with a `low` and a `high` corner. |
| `size` | 2 reals | required | The extent of the window in x and y. |
| `wallThickness` | real | `10` | |
| `ports` | list of [ports](#ports) | `[]` | |
| `resolvedFlow` | boolean | `false` | Solves the resolved Stokes flow through the ports in place of the shallow depth-averaged flow. |

#### Ports

A port is an opening in one side of a device. A device with ports has one that holds a pressure, and ports on one side do not overlap.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `side` | face | `YLower` | A lower or upper x or y face. |
| `low`, `high` | real | the whole side | The span of the opening along its side: along y on an x side and along x on a y side. A port states both or neither, and a `Chamber`'s port states neither. |
| `speed` | real | none | The mean speed through the port, positive into the device. Left out, the port holds `pressure`. |
| `pressure` | real | `0` | The pressure the port holds, in Pa, where it states no speed. |
| `schedule` | object | `{}` | How the port's speed, or its pressure where it states no speed, changes over model time: `times`, strictly increasing; `values`, one for each time; and `ramp`, `false` by default. The port has its stated value until the first time and each listed value from its time. With `ramp` the value varies linearly from each listed value to the next and holds the last one afterwards. |
| `reservoir` | name | none | The reservoir the port opens onto. The media just outside the port are then the reservoir's, whichever way the port flows, and what the port carries enters or leaves the reservoir. A port onto a reservoir names no `media`. |
| `media` | named reals | `[]` | The concentration of each named signal just outside the port. A signal not named takes its medium's inlet where the port's flow runs inward and its outlet elsewhere. At a port that holds a pressure it goes from the outlet to the inlet in proportion to the mean speed inward over the port's open area, and is the inlet from 1 µm a minute, so it does not jump where the flow turns around. At a `Chamber`'s port whose speed is zero it takes the inlet, which diffuses in. |

A face is `XLower`, `XUpper`, `YLower`, `YUpper`, `ZLower`, or `ZUpper`.

#### `Dish`

A cylinder about the z axis that holds the cells inside it.

| Member | Type | Default |
| --- | --- | --- |
| `radius` | real | `30` |
| `height` | real | `2` |
| `center` | 3 reals | `[0, 0, 0]` |

## Adhesion

How the poles of cells stick to a device's surfaces. A pole whose surface comes within `reach` of a wall binds links to it, one free site at a time. The links of a pole act together as one spring that holds the end of the cell's centerline at the mean of where it was as each of them bound, so a link binds without pulling, and a cell held by one pole is free to turn about it. Each link lets go at a rate that rises with the force it carries, and a group pulled as hard as its links can carry lets go of them all. A daughter keeps the links of the pole it inherits, and the poles a division makes hold none. Adhesion needs mechanics.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `strength` | real | `0` | Not negative. The most force one link carries, in pN. Zero is no adhesion. |
| `stiffness` | real | `100` | Positive. The force of one link per unit of its stretch. |
| `reach` | real | `0.05` | Not negative. How far the surface of a pole may be from a wall and still bind to it. The rate of binding falls in a line from full at touch to zero there. |
| `bindingRate` | real | `0` | Not negative. The rate at which a free site of a pole that touches a wall binds, per unit time. |
| `unbindingRate` | real | `0` | Not negative. The rate at which a link that carries no force lets go, per unit time. |
| `forceScale` | real | `0` | Not negative. The force that multiplies a link's rate of letting go by e, in pN. Zero is a rate that does not depend on force. |
| `sites` | integer | `1` | From 1 to 65535. The links a pole can hold. |

## Mechanics

How cells push on each other and on the walls while they grow. Forces and loads are in piconewtons. The device's fluid drags on every cell as it does on a spheroid of the cell's length and width, and where the device carries a flow that drag carries the cells. The surfaces that press on a cell rub it as the environment's `surface` states.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `enabled` | boolean | `true` | When false, cells grow and divide without pushing on anything. |
| `contactStiffness` | real | `10000` | Positive. Contact force per unit of overlap. |
| `wallStiffness` | real | `20000` | Positive. Force per unit of a cell's overlap with a wall. The default is the stiffness of a cell pressed against a rigid wall, twice that of two cells against each other. |
| `axialStiffness` | real | `1000000` | Positive. The stiffness of a cell's length, in pN. A cell under a steady axial load F comes to its length at rest divided by 1 + F over this, so a load equal to it halves the cell, and its length at rest is what grows. |
| `load` | object | its members' defaults | How a cell's elongation responds to the axial load its contacts put on it. |

`load` holds `type` (default `None`), `sensitivity` (`0`), `freeLoad` (`0`), and `stallLoad` (`1`).

| `type` | Response |
| --- | --- |
| `None` | Elongation does not respond to load. |
| `Exponential` | Elongation is scaled by exp(−`sensitivity` × load). |
| `Linear` | Elongation is unscaled up to `freeLoad`, falls linearly, and stops at `stallLoad`, which exceeds `freeLoad`. |

## Flow feedback

How the cells and the device's flow act on each other each time the flow is re-solved. It takes effect only when `numerics.flow.resolveInterval` is not zero. The fluid then receives the opposite of the force it exerts on every cell, spread over the lattice around the cell, and the drag of the cells resists it.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `hindrance` | real | `10` | Not negative. How crowding raises the fluid's drag on a cell: a sphere's by the factor 1 + `hindrance` f / (1 - f)³ at the volume fraction f of cells around it, and a rod's by that addition on the sphere of its own volume, times up to 1.13 along its axis and 1.72 across it. Zero leaves crowding out. |
| `maxVolumeFraction` | real | `0.9` | Between zero and one. The volume fraction the crowding factor is capped at. |
| `averagingRadius` | real | `4` | Positive. The radius each cell's drag and force are spread over. |
| `couplingTolerance` | real | `0` | Not negative. The flow is solved again once what the cells exert on it has changed by this share since it was last solved. Zero solves it only at the interval. |

## Numerics

The discretization the model is computed with. These settings change what the model predicts, so they are part of the model.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `timeStep` | real | none | Positive. The time step the model is meant to be advanced by. A run MAY override it. |
| `lattice.spacing` | 3 reals | none | The spacing of the signal lattice. Left out, the device sets it. |
| `signals.advection` | `Upwind`, `VanLeer` | `Upwind` | How a face's advective flux takes its concentration. |
| `signals.solver.maxIterations` | count | `10000` | At least 1, at most 2^32 − 1. |
| `signals.solver.absoluteTolerance` | real | `1e-7` | |
| `signals.solver.relativeTolerance` | real | `1e-5` | |
| `contact.overlapTolerance` | real | `0.001` | |
| `contact.maxIterations` | count | `20000` | At most 2^32 − 1. |
| `flow.resolveInterval` | count | `0` | Re-solves the flow around the colony at least every this many steps. Zero leaves the flow as it was first solved. Not zero only in a model with mechanics and a device that media flows through. |
| `flow.tolerance` | real | `1e-6` | The relative tolerance of every flow solve. |
| `flow.maxIterations` | count | `50000` | At least 1, at most 2^32 − 1. Resolved flow takes no more than 500. |
| `degradation.interval` | count | `1` | At least 1. Refreshes what the cells degrade, and how they slow diffusion, every this many steps. |

## What a model computes

### Channels

A model's signals, species, and properties are numbered in the order the document first names them, and that numbering is part of the model: a checkpoint stores levels by number.

- **Signals** take the order of `environment.media`.
- **Properties** start with `division length` when any strain states a `divisionLength`, then `anchor x`, `anchor y`, `anchor z` when any strain has `anchors`.
- **Species and properties** are then named strain by strain, in the order of `strains`. Within a strain the order is: `initialSpecies`; each `expression` entry's name and then what its value reads; each `assignment` entry's name and then what its value reads; `inheritance`; `initialProperties`; `partitions`; `shares`; the names in each reaction's `changes` and then what its `propensity` reads; what the `exchange` values read; what the `degradation` values read; what the `shedding` values read; what `growth`, `swimming`, `tumbling`, `divisionCondition`, and `death` read; what the transitions' conditions read; and each founder's `species` and then `properties`.
- Last comes what `environment.removal` reads.

An expression names what it reads depth first, an operation before its operands and the operands in order.

### A step

A model advances by a time step in this order:

1. the inlet concentrations for the present time;
2. every rule, evaluated for every cell;
3. growth rates, the removal of signals by the cells, and strain changes;
4. divisions, in ascending cell identifier;
5. removals;
6. reactions, with everything but the counts as the stages before left it;
7. growth with contact mechanics, species and exchange rates, and signal transport;
8. assigned species, and the flow re-solved around the colony when it is due.

### Randomness

A random draw is a function of the run's seed, the cell it concerns, the step, its purpose, and its position among the draws of that purpose. It does not depend on the order cells are visited in.

This version does not specify the generator, so two implementations MAY draw different values from one seed.

## Whole-model rules

Beyond the rules stated with each member, a model MUST satisfy these to be run:

- no two strains share a name;
- a transition's `target` and each of its `neighbors` is a strain of the model;
- each entry of a strain's `cohesion` names a strain of the model, and no two strains both name each other;
- a strain's `exchange` and `degradation` name signals the media carry;
- no strain both expresses and assigns one species;
- no strain states both a `divisionLength` and a `divisionCondition`;
- a port's `media` name signals the media carry;
- every founder lies where the device's signals can be sampled;
- the device's dimensions describe something that can be built;
- the model is well posed.

### Well-posed models

A model is well posed when it has one outcome for its start and its random draws, up to any time, and that outcome is finite. A reader decides this from the document alone, by working out the range that each expression can take, and MUST refuse a model for which it cannot be shown. The conditions are:

- `growth`, `expression`, `exchange`, `degradation`, `assignment`, `swimming`, `tumbling`, `shedding`, and `propensity` vary without jumps: a comparison in one of them reads only what stays constant between events, no divisor and no argument of a `Logarithm` can come to zero, and no power below one is taken of something that can;
- `growth`, `degradation`, `shedding`, and `propensity` are not negative, and neither are an `expression` where its species is at zero and an `exchange` where its signal is;
- no level, count, or size feeds its own increase faster than in proportion to itself, on its own or through others, where the `Length` and the `SurfaceArea` that `growth` reads count as bounded if every strain states a `divisionLength` whose draws have a least and a greatest value, or neither grows, divides, nor has transitions;
- every level starts at zero or above, and is inherited by a factor that is not negative;
- an assigned species does not depend on itself, and a strain assigns every species that a strain whose cells change to it assigns;
- `divisionCondition`, `death`, `removal`, and the condition of a transition are built from comparisons, joined by `Minimum`, `Maximum`, `Multiply`, and `Select`, and `Equal` compares only what stays constant between events;
- changes of strain on conditions form no loop, unless some level, or something made of levels without a jump, has to travel from one number to a lesser one on the way around;
- matrix that cells shed neither sheds, multiplies, nor gains molecules, and starts with no property drawn at random;
- a round wall around the cells is wider than the thickest of them;
- where a device has `ports`, no two of them touch, one holds a pressure, none opens the floor or the ceiling, and walls that block signals hang from the ceiling and leave a way from each port that states a speed to one that holds a pressure;
- the ports onto a reservoir draw no more than they return and its `feedFlow` brings, as the speeds or the pressures that they state tell;
- where the flow is solved again as the cells move, cells swim at a speed that follows a signal only if the flow between two pressures cannot turn what enters a port around.

[Well-posedness](../../docs/development/well-posedness.md) says what is proved of models that meet them, and which harmless models they turn away.

## Open issues

This draft leaves these undecided:

- units for the levels of individual signals and species;
- a formula syntax for expressions, beside the object form;
- extension points on individual objects, and a registry of extension prefixes;
- a statement of the random generator, which bit-identical results across implementations would need;
- paths that point inside an expression when reporting where a model goes wrong.
