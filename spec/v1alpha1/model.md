# Model, `microsimulator.org/v1alpha1`

Status: **draft**. This version may change incompatibly.

A Model document states what is computed: the strains and their founding cells, the device they live in and the media it carries, the physical constants of their mechanics, and the discretization. It says nothing about any one execution. A [Run](run.md) does that.

The key words MUST, MUST NOT, SHOULD, and MAY are to be read as in RFC 2119.

## Document

A Model is a JSON object (RFC 8259) shaped as a Kubernetes resource.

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
- holds a member this specification does not name, at any depth outside `extensions`, `metadata.labels`, `metadata.annotations`, and `status`;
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

The **compact form** used for saving and generating source omits an optional member when its value equals its schema default. Apply the rule from the leaves outward, using the defaults for the selected device type. Compare real parameters exactly to the declared value or its binary32 representation. Preserve array entries, members with no default, model references and extension data. For example, an empty founder object represents one cell. A default that is an object, such as the model's `divisionOrientation`, matches when it has the same members and each one matches. A strain's explicit `Exact` rule has no default and stays, overriding the model's turn.

For a valid Model, Run or List, normalizing the compact form MUST give the same result as normalizing the original. Compaction MUST be idempotent. Checkpoints store the complete Run with all defaults resolved.

The **normalized form** of a document is the document with:

- every member that has a default written out;
- every member with no value left out, including an empty `description`, `about`, `references`, `extensions`, `extensionsRequired`, `labels`, or `annotations`;
- `spec.title` written out, as `metadata.name` when the document states none;
- `metadata` reduced to `name`, `namespace`, `labels`, and `annotations`;
- `status` removed;
- each real spelled as the shortest decimal that round-trips the binary64 holding its binary32 value exactly, so `0.1` is written `0.10000000149011612`;
- each count spelled as an integer;
- a member that governs a feature the model does not have set to its default. These are the other members of `mechanics` and every member of `numerics.contact` when `mechanics.enabled` is false, and `numerics.flow.portTolerance` when the device is not a `Layout`.

Serialized as RFC 8785 canonical JSON, the normalized form is the byte sequence two implementations compare. Two documents with the same normalized form state the same model.

## Metadata

`metadata` is Kubernetes object metadata.

| Member | Required | Rule |
| --- | --- | --- |
| `name` | yes | A DNS subdomain: lower-case letters, digits, `-`, and `.`, starting and ending with a letter or digit, at most 253 characters. |
| `namespace` | no | A DNS label, at most 63 characters. |
| `labels` | no | An object of strings. Keys and values follow Kubernetes label syntax. |
| `annotations` | no | An object of strings. Keys follow Kubernetes label-key syntax; values are free. |

A reader accepts the members a cluster fills in (`uid`, `resourceVersion`, `generation`, `creationTimestamp`, `deletionTimestamp`, `deletionGracePeriodSeconds`, `finalizers`, `ownerReferences`, `managedFields`, `generateName`, `selfLink`) and keeps none of them.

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
| `divisionOrientation` | [division orientation](#division-orientation) | a planar turn of at most 0.001 rad about z | The rule for every strain that states none. |
| `environment` | [environment](#environment) | its members' defaults | Where the cells live. |
| `mechanics` | [mechanics](#mechanics) | its members' defaults | How cells push on each other and on walls. |
| `flowFeedback` | [object](#flow-feedback) | its members' defaults | How the colony resists the device's flow. |
| `degradation` | object | `{"averagingRadius": 4}` | `averagingRadius`, positive: the radius each cell's biomass is spread over when it degrades a signal. |
| `numerics` | [numerics](#numerics) | its members' defaults | The discretization. |

### Units

| Member | Value | Default | Meaning |
| --- | --- | --- | --- |
| `length` | `um` | `um` | Every length is in micrometers. No other value is legal in this version. |
| `time` | `s`, `min`, or `h` | `min` | The physical duration of one unit of model time. |

The values are UCUM codes. Every quantity is in the coherent unit built from these: a speed is a length per time, a diffusion coefficient a length squared per time, a growth rate a reciprocal time.

Forces are in piconewtons and pressures in pascals, which is one piconewton per square micrometer. A fluid's viscosity and density are the exception to the coherent units: they are stated in Pa·s and kg/m³ whatever the time unit.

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
| `growth` | [expression](#expressions) | none | The elongation rate of a cell, per unit time, as a fraction of its length. |
| `expression` | named expressions | `[]` | The rate of change of each intracellular species. Growth dilutes the species besides. |
| `exchange` | named expressions | `[]` | The amount per unit time each cell adds to a signal. Uptake is negative. |
| `degradation` | named expressions | `[]` | The rate, per unit time and per unit of the signal, at which a cell's biomass removes a signal from the medium it sits in. |
| `assignment` | named expressions | `[]` | Species held at a value after every step, in place of a rate. |
| `divisionLength` | [distribution](#distributions) | none | A cell divides in two equal daughters on reaching a length drawn afresh for every cell. |
| `addsLength` | boolean | `false` | The drawn length is what the cell grows by after its birth. |
| `divisionCondition` | expression | none | A cell divides when this is not zero. |
| `divisionOrientation` | [division orientation](#division-orientation) | inherit the model rule | Overrides the model for this strain. |
| `inheritance` | named distributions | `[]` | Each daughter takes the parent's level of a species times a draw. |
| `partitions` | list of lists of strings | `[]` | Groups of properties that are whole counts of things a cell copies before dividing. Each is doubled and the copies are dealt at random, so each daughter holds as many in all as its parent did. A group holds at least one property. |
| `anchors` | boolean | `false` | When a fixed cell divides, the daughter nearer the place its lineage was first fixed stays fixed and the other is released. Otherwise both daughters of a fixed cell are fixed. |
| `death` | expression | none | A cell leaves the model when this is not zero. |
| `transitions` | list | `[]` | See [Transitions](#transitions). |
| `initialSpecies` | named distributions | `[]` | The level of a species in a founder that states none. |
| `initialProperties` | named distributions | `[]` | The value of a property in a founder that states none. |
| `founders` | list | `[]` | See [Founders](#founders). |

A species is an intracellular concentration that growth dilutes. A property is a number each cell carries that only rules change: a daughter inherits it and growth does not dilute it. The property names `division length`, `anchor x`, `anchor y`, and `anchor z` are reserved: a model MAY read them in an expression and MUST NOT name them in `initialProperties`, `partitions`, or a founder's `properties`.

### Division orientation

The rule applies at placement, independent of the device or whether mechanics is enabled. The model and strain members have the same form. A strain that states a rule overrides the model's, and a strain that states none inherits it. A model that states none uses a planar turn drawn uniformly between −0.001 and 0.001 radians about `[0, 0, 1]`. This default is a numerical convention that breaks the symmetry of a straight chain while keeping a colony in its plane. It has no experimental calibration. A model whose cells should leave the plane states `Isotropic`, and one that needs the parent direction kept states `Exact`.

| `type` | Other required members | Meaning |
| --- | --- | --- |
| `Exact` | none | Keep the parent direction. |
| `Planar` | `angle`, `axis` | Rotate by the signed angle about the finite, nonzero three-vector `axis`, normalized for use. |
| `Isotropic` | `angle` | Turn away from the parent direction by the drawn angle with an independent uniform azimuth around that direction. |

`angle` is a [distribution](#distributions) in radians. Each daughter draws independently from the Run seed and its own identifier. A uniform deviation with a uniform azimuth generally produces a nonuniform density per unit solid angle. The following rule limits the magnitude of each turn about the vertical axis to 0.001 radians.

```json
{
  "type": "Planar",
  "axis": [0, 0, 1],
  "angle": { "type": "Uniform", "lower": -0.001, "upper": 0.001 }
}
```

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
| `neighbors` | list of strings | `[]` | Strains of the model. The cell changes with `probability`, per step, for each neighbor it touches whose strain is listed. |
| `probability` | real | `0` | Between 0 and 1. |
| `condition` | expression | none | The cell changes when this is not zero. |

A transition states exactly one of a non-empty `neighbors` and a `condition`.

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

`Length` is the current geometric centerline length $\ell$. `SurfaceArea` is the area of the deformed capsule, $2\pi r(\ell+2r)$. `Volume` is the biomass $\pi r^2(R+2r)$, where $R$ is the rest centerline length including reversible compression. `VolumeChangeRate` is the biomass gained over all accepted substeps divided by the step duration, or zero for a zero-duration step. [Growth and chemistry](../../docs/engine/growth.md#biomass) gives the accounting at division.

| Operands | Operations |
| --- | --- |
| 1 | `Negate`, `Exponential`, `Logarithm` |
| 2 | `Add`, `Subtract`, `Multiply`, `Divide`, `Power`, `Minimum`, `Maximum`, `Less`, `LessEqual`, `Greater`, `GreaterEqual`, `Equal` |
| 3 | `Select` |

A comparison is 1 where it holds and 0 elsewhere. `Select` takes a condition and two values, and is the first value where the condition is not zero and the second elsewhere. `Logarithm` and `Exponential` are natural.

An expression object holds exactly the members of one form. `args` holds exactly as many operands as the operation takes.

Two kinds of expression are told apart by what they may read:

- A **rate** is a value of `expression` or `exchange`. It MAY read `VolumeChangeRate` and MUST NOT read a property.
- Every other expression is a **rule**. It MAY read properties and MUST NOT read `VolumeChangeRate`, which exists only inside a step.

Any expression MAY read only signals the environment's media carry.

Uptake has no form of its own. A cell that consumes a nutrient states a negative `exchange`, usually `{"op": "Negate", "args": [...]}`.

## Environment

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `device` | [device](#devices) | `{"type": "Substrate"}` | Where the cells live. |
| `fluid` | object | its members' defaults | The liquid the device carries: `viscosity`, positive, in Pa·s, `0.001` by default, which is water at 20 °C; and `density`, not negative, in kg/m³, `0` by default, which leaves inertia out of the flow. A fluid with density flows with inertia: it takes time to follow its ports, and the momentum it carries shapes its flow. That needs a `Layout` with ports and `resolvedFlow`. |
| `surface` | object | its members' defaults | Nonnegative `friction` (default `0`) opposes tangential slip at each loaded wall contact. The [`adhesion`](#adhesion) object controls attachment independently. See [mechanics](#mechanics) for the force law. |
| `flowSpeed` | real | `0` | The mean speed of the media through the device. |
| `reservoirs` | list of [reservoirs](#reservoirs) | `[]` | Well-mixed volumes of liquid behind the device's ports. Each name appears once. |
| `media` | list of [media](#media) | `[]` | The signals the medium carries. Each signal appears once. The order is part of the model. |
| `removal` | expression | none | Cells for which this is not zero leave the model. |

### Media

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `signal` | string | required | The signal's name. Not empty. |
| `diffusion` | real | `0` | Not negative. |
| `inlet` | object | its members' defaults | The concentration entering with the media, as a function of model time. |
| `outlet` | real | `0` | The concentration held just outside the device's outlet. |
| `initial` | real | `0` | The concentration the fluid starts at. |

An `inlet` holds `initial` (default `0`), `times` (default `[]`), `values` (default `[]`), and `ramp` (default `false`). The concentration is `initial` until `times[0]` and `values[i]` from `times[i]`. With `ramp` it varies linearly from each listed value to the next and holds the last one afterwards. `times` is strictly increasing, `values` holds one concentration per time, and no concentration is negative.

### Reservoirs

A reservoir is a well-mixed volume of liquid outside the device, behind one or more ports of a layout. What its ports carry out of the device enters it and what they carry in leaves it, so the device can deplete it or feed it back.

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

Walls stated one by one, around an optional lattice for signals. Cells go wherever the walls let them.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `planes` | list | `[]` | Each with `point` (`[0, 0, 0]`), `inwardNormal` (`[0, 1, 0]`), and `coefficient` (`1`). |
| `spheres` | list | `[]` | Each with `center` (`[0, 0, 0]`), `radius` (`1`), `allowedRegion` (`Outside`), and `coefficient` (`1`). |
| `boxes` | list | `[]` | Each with `center` (`[0, 0, 0]`), `halfExtents` (`[1, 1, 1]`), `allowedRegion` (`Outside`), and `coefficient` (`1`). |
| `cylinders` | list | `[]` | About the z axis. Each with `center` (`[0, 0, 0]`), `radius` (`1`), `halfHeight` (`1`), `allowedRegion` (`Outside`), and `coefficient` (`1`). |
| `lattice` | object | none | The lattice the signals live on: `origin` (`[0, 0, 0]`), `shape` (required: three counts of at least 1, the sites along x, y, and z), and `spacing` (`[1, 1, 1]`). |
| `wallsBlockSignals` | boolean | `false` | Lattice sites inside a box or cylinder that keeps cells out are solid. |
| `yFlowFaces` | boolean | `false` | The lower and upper y faces hold each medium's inlet and outlet concentrations, and flow runs between them. |

`allowedRegion` is `Outside` or `Inside`: the side of the surface cells are kept on. `coefficient` is a positive coefficient of the wall's constraint.

#### `TrapChannel`

An open-sided cell trap beside a straight flow channel. The trap is `trap[0]` deep, `trap[1]` wide, and `trap[2]` high, centered on the x axis with its open face at x = 0. The channel runs along y between x = −`channelWidth` and x = 0, at the trap's height, and media flows along +y.

| Member | Type | Default |
| --- | --- | --- |
| `trap` | 3 reals | `[40, 20, 1.5]` |
| `channelWidth` | real | `20` |
| `channelLength` | real | none: six trap widths. Positive when stated. |
| `wallThickness` | real | `2` |

#### `BiopixelTrap`

A shallow monolayer cavity beside a tall channel. The cavity spans 0 to `trapDepth` in x with its open face at x = 0, `trapWidth` in y, and `trapHeight` in z above the floor at z = 0. The channel runs along y between x = −`channelWidth` and x = 0 at the full `channelHeight`.

| Member | Type | Default |
| --- | --- | --- |
| `trapDepth` | real | `85` |
| `trapWidth` | real | `100` |
| `trapHeight` | real | `1.65` |
| `channelWidth` | real | `100` |
| `channelHeight` | real | `10` |
| `channelLength` | real | `300` |
| `wallThickness` | real | `10` |

#### `Layout`

Fluid drawn as boxes standing on a common floor at z = 0, such as a window of a chip design. The window spans 0 to `size[0]` in x and 0 to `size[1]` in y. Where boxes overlap, the fluid is as high as the tallest. With ports, media enters and leaves through them and the rest of every side is wall. Without ports, media enters through the whole `inlet` face and leaves through the face opposite.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `boxes` | list | required | At least one box, each with a `low` and a `high` corner. |
| `size` | 2 reals | required | The extent of the window in x and y. |
| `inlet` | face | `YLower` | The face media enters through when there are no ports. |
| `wallThickness` | real | `10` | |
| `ports` | list | `[]` | See below. |
| `resolvedFlow` | boolean | `false` | Solves the resolved Stokes flow through the ports in place of the shallow depth-averaged flow. |

A port is an opening in one side.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `side` | face | `YLower` | |
| `low`, `high` | real | required | The span of the opening along its side: along y on an x side and along x on a y side. |
| `speed` | real | none | The mean speed through the port, positive into the device. Left out, the port holds `pressure`. |
| `pressure` | real | `0` | The pressure the port holds, in Pa, where it states no speed. |
| `schedule` | object | `{}` | How the port's speed, or its pressure where it states no speed, changes over model time: `times`, strictly increasing; `values`, one for each time; and `ramp`, `false` by default. The port has its stated value until the first time and each listed value from its time. With `ramp` the value varies linearly from each listed value to the next and holds the last one afterwards. |
| `reservoir` | name | none | The reservoir the port opens onto. The media just outside the port are then the reservoir's, whichever way the port flows, and what the port carries enters or leaves the reservoir. A port onto a reservoir names no `media`. |
| `media` | named reals | `[]` | The concentration of each named signal just outside the port. A signal not named takes its medium's inlet where the port's flow runs inward and its outlet elsewhere. |

A face is `XLower`, `XUpper`, `YLower`, `YUpper`, `ZLower`, or `ZUpper`.

#### `Dish`

A cylinder about the z axis that holds the cells inside it.

| Member | Type | Default |
| --- | --- | --- |
| `radius` | real | `30` |
| `height` | real | `2` |
| `center` | 3 reals | `[0, 0, 0]` |

## Adhesion

Each pole can bind to a wall within `reach`. Links form a separate group for each pole and supporting surface. Recruitment updates the anchor centroid. The engine integrates binding and force-dependent release over accepted mechanical substeps. An elastic roof is nonadhesive.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `strength` | real | `0` | Not negative. The most force one link carries, in pN. Zero is no adhesion. |
| `stiffness` | real | `100` | Positive. The force of one link per unit of its stretch. |
| `reach` | real | `0.05` | Not negative. How far the surface of a pole may be from a wall and still bind to it. |
| `bindingRate` | real | `0` | Not negative. The rate at which a free site of a pole within reach binds, per unit time. |
| `unbindingRate` | real | `0` | Not negative. The rate at which a link that carries no force lets go, per unit time. |
| `forceScale` | real | `0` | Not negative. The force that multiplies a link's rate of letting go by e, in pN. Zero is a rate that does not depend on force. |
| `sites` | integer | `1` | From 1 to 65535. The links a pole can hold on each supporting surface. |

## Mechanics

The solver uses rest length for biomass, signed loads at moving material points, tangent-plane resistance and one attachment history per cell, pole and surface. The orientation rule is independent. See [cell mechanics](../../docs/engine/mechanics.md#surface-mechanics) for the step order and equations.

At each wall contact the tangential force is $-\zeta v_t$, where $v_t$ is the material velocity relative to the wall projected onto its tangent plane. The resistance is $\zeta=f L N/2$, with full cell length $L=\ell+2r$, resolved normal reaction $N$ in pN and `surface.friction` $f$ in model time per µm². An elastic upper plane uses `roofFriction` in place of `surface.friction`. A contact with zero reaction contributes no friction. A cell pair shares `pairResistance` equally among its loaded contacts.

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `enabled` | boolean | `true` | When false, cells grow and divide without pushing on anything. |
| `contactStiffness` | real | `10000` | Positive. Contact force per unit of overlap. |
| `wallStiffness` | real | `20000` | Positive. Force per unit of a cell's overlap with a wall. The default is the stiffness of a cell pressed against a rigid wall, twice that of two cells against each other. |
| `pairResistance` | real | `0` | Nonnegative tangential resistance per loaded pair in pN times model time per µm. |
| `roofModulus` | real | `0` | Positive Young's modulus in pN/µm² enables an elastic upper plane. Requires exactly one downward horizontal plane and excludes fixed-gap flow. |
| `roofPoissonRatio` | real | `0.5` | Greater than −1 and at most 0.5. |
| `roofFootprint` | real | `0.25` | Positive standard deviation of the Gaussian contact footprint in µm. |
| `roofFriction` | real | `0` | Nonnegative pressure-scaled friction on the elastic plane. Positive values require a positive modulus. |
| `axialStiffness` | real | `1000000` | Positive. The axial load, in pN, that would press a cell's length to nothing if its length went on yielding in proportion. A cell under an axial load F is shorter than its length at rest by the fraction F over this, and its length at rest is what grows. |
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
| `signals.integration` | `ForwardEuler`, `CrankNicolson`, `BackwardEuler` | `BackwardEuler` | How signals are advanced in time. |
| `signals.advection` | `Upwind`, `VanLeer` | `Upwind` | How a face's advective flux takes its concentration. |
| `signals.solver.maxIterations` | count | `10000` | At least 1, at most 2^32 − 1. |
| `signals.solver.absoluteTolerance` | real | `1e-7` | |
| `signals.solver.relativeTolerance` | real | `1e-5` | |
| `contact.overlapTolerance` | real | `0.001` | |
| `contact.candidateMargin` | real | `0.1` | Pairs and walls closer than this enter the contact solve. |
| `contact.maxOverlapRecovery` | real | `0.05` | |
| `contact.maxGrowthFraction` | real | `0.25` | The elongation of one cell end per substep at most, in cell radii. |
| `contact.maxIterations` | count | `20000` | At most 2^32 − 1. |
| `contact.maxRefinements` | count | `10` | At most 2^32 − 1. |
| `contact.maxStepHalvings` | count | `12` | At most 2^32 − 1. |
| `contact.parallelSineThreshold` | real | `0.1` | |
| `contact.contactDegeneracyEpsilon` | real | `1e-6` | |
| `contact.constraintDegeneracyEpsilon` | real | `1e-6` | |
| `flow.resolveInterval` | count | `0` | Re-solves the flow around the colony at least every this many steps. Zero leaves the flow as it was first solved. Not zero only in a model with mechanics and a device that media flows through. |
| `flow.tolerance` | real | `1e-6` | |
| `flow.maxIterations` | count | `50000` | At least 1, at most 2^32 − 1. |
| `flow.portTolerance` | real | `1e-6` | The tolerance of the flow through a `Layout`'s ports. |
| `degradation.interval` | count | `1` | At least 1. Refreshes what the cells degrade every this many steps. |

## What a model computes

### Channels

A model's signals, species, and properties are numbered in the order the document first names them, and that numbering is part of the model: a checkpoint stores levels by number.

- **Signals** take the order of `environment.media`.
- **Properties** start with `division length` when any strain states a `divisionLength`, then `anchor x`, `anchor y`, `anchor z` when any strain has `anchors`.
- **Species and properties** are then named strain by strain, in the order of `strains`. Within a strain the order is: `initialSpecies`; each `expression` entry's name and then what its value reads; each `assignment` entry's name and then what its value reads; `inheritance`; `initialProperties`; `partitions`; what the `exchange` values read; what the `degradation` values read; what `growth`, `divisionCondition`, and `death` read; what the transitions' conditions read; and each founder's `species` and then `properties`.
- Last comes what `environment.removal` reads.

An expression names what it reads depth first, an operation before its operands and the operands in order.

### A step

A model advances by a time step in this order:

1. the inlet concentrations for the present time;
2. every rule, evaluated for every cell;
3. growth rates, the removal of signals by the cells, and strain changes;
4. divisions, in ascending cell identifier;
5. removals;
6. growth with contact mechanics, species and exchange rates, and signal transport;
7. assigned species, and the flow re-solved around the colony when it is due.

### Randomness

A random draw is a function of the run's seed, the cell it concerns, the step, its purpose, and its position among the draws of that purpose. It does not depend on the order cells are visited in.

This version does not specify the generator, so two implementations MAY draw different values from one seed.

## Whole-model rules

Beyond the rules stated with each member, a model MUST satisfy these to be run:

- no two strains share a name;
- a transition's `target` and each of its `neighbors` is a strain of the model;
- a strain's `exchange` and `degradation` name signals the media carry;
- no strain both expresses and assigns one species;
- a `Layout` port's `media` name signals the media carry;
- every founder lies where the device's signals can be sampled;
- the device's dimensions describe something that can be built.

## Open issues

This draft leaves these undecided:

- units for the levels of individual signals and species;
- what a wall's `coefficient` means physically, which this draft does not state;
- a formula syntax for expressions, beside the object form;
- extension points on individual objects, and a registry of extension prefixes;
- a statement of the random generator, which bit-identical results across implementations would need;
- paths that point inside an expression when reporting where a model goes wrong.
