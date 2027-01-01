// Written by scripts/generate.ts from the schemas of spec/v1alpha1. Do not edit.

import type { JsonObject } from "../json.ts";

/** What is computed: strains, a device, physical constants, and numerics. */
export interface Model {
  apiVersion: "microsimulator.org/v1alpha1";
  kind: "Model";
  metadata: Metadata & Required<Pick<Metadata, "name">>;
  /** @default {} */
  spec?: ModelSpec;
  status?: JsonObject;
}

/** One execution of a model. */
export interface Run {
  apiVersion: "microsimulator.org/v1alpha1";
  kind: "Run";
  metadata: Metadata & Required<Pick<Metadata, "name">>;
  spec: {
    /** The model to run. Its name, when absent, is the run's. */
    model: {
      metadata?: Metadata;
      /** @default {} */
      spec?: ModelSpec;
    };
    /**
     * The seed of every random draw, an unsigned 64-bit integer in decimal.
     * @default "0"
     */
    seed?: string;
    /** Overrides the model's time step. */
    timeStep?: number;
    /** The run ends at the first of these it reaches. */
    stop?: {
      steps?: number;
      cellCount?: number;
    };
    /** @default {} */
    backend?: {
      /** @default "CPU" */
      type?: "CPU" | "Metal" | "CUDA";
      /** @default 0 */
      deviceIndex?: number;
    };
    /** @default {} */
    checkpoint?: {
      /**
       * Writes a checkpoint every this many steps. Zero writes only the last.
       * @default 0
       */
      every?: number;
    };
    output?: {
      /** Where checkpoints go. A relative path is relative to the document. */
      path: string;
    };
    /**
     * Cells the model holds before its storage grows.
     * @default 0
     */
    reservedCapacity?: number;
  };
  /** What an engine has computed. A reader ignores it. */
  status?: JsonObject;
}

/** Three reals: x, y, and z. */
export type Vec3 = [number, number, number];

/** The resource's identity. */
export interface Metadata {
  name?: string;
}

/** Arithmetic over signals, species, properties, and what a cell knows about itself. A comparison is 1 where it holds and 0 elsewhere. */
export type Expression =
  | number
  | {
    /** The level of this signal where the cell is. */
    signal: string;
  }
  | {
    /** The cell's level of this species. */
    species: string;
  }
  | {
    /** The cell's value of this property. */
    property: string;
  }
  | {
    cell: "X" | "Y" | "Z" | "Length" | "Radius" | "GrowthRate" | "Type" | "Volume" | "SurfaceArea" | "VolumeChangeRate";
  }
  | {
    op: "Negate" | "Exponential" | "Logarithm";
    args: [Expression];
  }
  | {
    op: "Add" | "Subtract" | "Multiply" | "Divide" | "Power" | "Minimum" | "Maximum" | "Less" | "LessEqual" | "Greater" | "GreaterEqual" | "Equal";
    args: [Expression, Expression];
  }
  | {
    op: "Select";
    args: [Expression, Expression, Expression];
  };

export interface ConstantDistribution {
  type: "Constant";
  value: number;
  minimum?: number;
  maximum?: number;
}

export interface UniformDistribution {
  type: "Uniform";
  lower: number;
  upper: number;
  minimum?: number;
  maximum?: number;
}

export interface NormalDistribution {
  type: "Normal";
  mean: number;
  /** The standard deviation. */
  deviation: number;
  minimum?: number;
  maximum?: number;
}

/** A random quantity. A draw outside minimum and maximum takes the bound. */
export type Distribution = ConstantDistribution | UniformDistribution | NormalDistribution;

/** A cell the model starts with. */
export interface Founder {
  /**
   * The cell's center.
   * @default [0,0,0]
   */
  position?: Vec3;
  /**
   * The cell's axis.
   * @default [1,0,0]
   */
  direction?: Vec3;
  /**
   * The length of the cell's cylinder, between its end caps.
   * @default 3.5
   */
  length?: number;
  /** The cell's radius. Absent, the cell takes its strain's. */
  radius?: number;
  /**
   * A fixed cell grows and exchanges, and mechanics do not move it.
   * @default false
   */
  fixed?: boolean;
  /**
   * Levels this founder starts with, in place of its strain's. Names are unique within the list, and their order is kept.
   * @default []
   */
  species?: {
    name: string;
    value: number;
  }[];
  /**
   * Property values this founder starts with. Names are unique within the list, and their order is kept.
   * @default []
   */
  properties?: {
    name: string;
    value: number;
  }[];
}

/** What makes a cell of this strain become a cell of another: contact with the listed neighbors, or a condition. Exactly one of the two is stated. */
export interface Transition {
  /** The strain the cell becomes. */
  target: string;
  /**
   * The strains whose nearness can change the cell.
   * @default []
   */
  neighbors?: string[];
  /**
   * The rate at which each neighbor that touches the cell changes it: the probability per unit time that it does so next.
   * @default 0
   */
  rate?: number;
  /**
   * The gap between the surfaces of two cells at which a neighbor no longer changes the cell. Its rate falls in proportion to the gap, from all of it where the cells touch to nothing here.
   * @default 0.1
   */
  reach?: number;
  /** The cell changes when this is not zero. */
  condition?: Expression;
}

/** A reaction among molecules that a cell holds in whole numbers, which happens at random, one occurrence at a time. */
export interface Reaction {
  /** What one occurrence adds to each property that counts a kind of molecule. Each amount is a whole number. Names are unique within the list, and their order is kept. */
  changes: {
    name: string;
    value: number;
  }[];
  /** The probability per unit time that the reaction happens next, given the counts. A negative one is none. */
  propensity: Expression;
}

/** A kind of cell and what it does. */
export interface Strain {
  name: string;
  /**
   * The radius of a founder that states none.
   * @default 0.5
   */
  radius?: number;
  /** The rate, per unit time, at which a cell's biomass grows as a fraction of itself. The cell keeps its radius and lengthens. */
  growth?: Expression;
  /**
   * The rate of change of each intracellular species. Growth dilutes it besides. Names are unique within the list, and their order is kept.
   * @default []
   */
  expression?: {
    name: string;
    value: Expression;
  }[];
  /** CPU only. Adhesion laws attached to expressed species by name. Identical names share one law. */
  cellAdhesion?: {
    name: string;
    value: {
      /** Protein amount per unit surface area at half activity. */
      halfDensity: number;
      /** Maximum protein-dependent association rate per free site. */
      bindingRate: number;
      /** Rupture force of one link in pN. */
      strength: number;
      /**
       * Additional association rate per eligible free site.
       * @default 0
       */
      basalRate?: number;
      /**
       * Stiffness per link in pN per micrometer.
       * @default 100
       */
      stiffness?: number;
      /**
       * Maximum surface gap for capture in micrometers.
       * @default 0.05
       */
      reach?: number;
      /**
       * Release rate per unloaded link.
       * @default 0
       */
      unbindingRate?: number;
      /**
       * Bell force scale per link in pN. Zero disables force acceleration.
       * @default 0
       */
      forceScale?: number;
      /**
       * Maximum links per pair for this protein.
       * @default 1
       */
      sites?: number;
    };
  }[];
  /**
   * The amount per unit time each cell adds to a signal. Uptake is negative. Names are unique within the list, and their order is kept.
   * @default []
   */
  exchange?: {
    name: string;
    value: Expression;
  }[];
  /**
   * The rate, per unit time and per unit of the signal, at which a cell's biomass removes a signal from the medium it sits in. Names are unique within the list, and their order is kept.
   * @default []
   */
  degradation?: {
    name: string;
    value: Expression;
  }[];
  /**
   * Species held at a value after every step, in place of a rate. Names are unique within the list, and their order is kept.
   * @default []
   */
  assignment?: {
    name: string;
    value: Expression;
  }[];
  /**
   * Reactions among the molecules that a cell holds in whole numbers.
   * @default []
   */
  reactions?: Reaction[];
  /** A cell divides on reaching a length drawn afresh for every cell. */
  divisionLength?: Distribution;
  /**
   * The drawn division length is what the cell grows by after its birth.
   * @default false
   */
  addsLength?: boolean;
  /** A cell divides when this is not zero. */
  divisionCondition?: Expression;
  /** The share of the centerline a division leaves that the daughter at the parent's lower end takes, drawn afresh at every division. Every draw lies strictly between zero and one. Without it the daughters are equal. */
  divisionFraction?: Distribution;
  /**
   * The small random turn a daughter's axis takes at division.
   * @default "XY"
   */
  jitter?: "None" | "XY" | "XYZ";
  /**
   * Which way a daughter's axis points, before the jitter turns it: along the parent's, across it, or any way.
   * @default "Same"
   */
  divisionAxis?: "Same" | "Across" | "Any";
  /**
   * Each daughter takes the parent's level of a species times a draw. Names are unique within the list, and their order is kept.
   * @default []
   */
  inheritance?: {
    name: string;
    value: Distribution;
  }[];
  /**
   * Groups of properties that are whole counts: each is doubled and the copies dealt at random between the daughters.
   * @default []
   */
  partitions?: string[][];
  /**
   * Properties that are whole counts of molecules: at division each molecule goes to one of the daughters at random, with the probability of that daughter's share of the biomass.
   * @default []
   */
  shares?: string[];
  /**
   * When a fixed cell divides, the daughter on the side of the split where its lineage is attached stays fixed and the other is released. A fixed founder is attached at a place drawn evenly over its length.
   * @default false
   */
  anchors?: boolean;
  /** The speed, in length per unit time, at which a cell swims along its axis through fluid that nothing else disturbs. */
  swimming?: Expression;
  /** The rate, per unit time, at which a cell turns to a new direction. A negative rate is none. */
  tumbling?: Expression;
  /**
   * Whether a tumble draws the new direction in the x/y plane. Otherwise it draws from all directions alike.
   * @default false
   */
  tumblesInPlane?: boolean;
  /**
   * The most force, in pN, with which a cell and a touching cell of the strain an entry names pull at each other to stay together. The pull fades to nothing where their surfaces are 0.1 apart. A pair of strains is stated by one of the two. Names are unique within the list, and their order is kept.
   * @default []
   */
  cohesion?: {
    name: string;
    value: number;
  }[];
  /**
   * The most force, in pN, that the joint between the two daughters of a division carries. Zero parts daughters at division.
   * @default 0
   */
  jointStrength?: number;
  /**
   * How fast a signal diffuses inside a cell, as a share of its diffusivity in the medium. One leaves diffusion as it is.
   * @default 1
   */
  diffusionInside?: number;
  /**
   * The rate at which a cell sheds matrix, per unit time, as a fraction of its own biomass. Each entry names the strain whose cells are the particles. Names are unique within the list, and their order is kept.
   * @default []
   */
  shedding?: {
    name: string;
    value: Expression;
  }[];
  /** A cell leaves the model when this is not zero. */
  death?: Expression;
  /** @default [] */
  transitions?: Transition[];
  /**
   * The level of a species in a founder that states none. Names are unique within the list, and their order is kept.
   * @default []
   */
  initialSpecies?: {
    name: string;
    value: Distribution;
  }[];
  /**
   * The value of a property in a founder that states none. Names are unique within the list, and their order is kept.
   * @default []
   */
  initialProperties?: {
    name: string;
    value: Distribution;
  }[];
  /** @default [] */
  founders?: Founder[];
}

/** An opening in one side of a device. A port that states neither end of its span opens the whole side. */
export interface Port {
  /** @default "YLower" */
  side?: "XLower" | "XUpper" | "YLower" | "YUpper" | "ZLower" | "ZUpper";
  /** Where the opening starts along its side, stated with `high`. */
  low?: number;
  /** Where the opening ends along its side, stated with `low`. */
  high?: number;
  /** The mean speed through the port, positive into the device. Absent, the port holds its pressure. */
  speed?: number;
  /** @default 0 */
  pressure?: number;
  /**
   * How the speed the port carries, or the pressure it holds, changes over model time. The port has its stated value until the first time, and each listed value from its time.
   * @default {}
   */
  schedule?: {
    /**
     * Strictly increasing.
     * @default []
     */
    times?: number[];
    /**
     * One for each time.
     * @default []
     */
    values?: number[];
    /**
     * Varies the value linearly from each listed value to the next.
     * @default false
     */
    ramp?: boolean;
  };
  /** The reservoir the port opens onto, by name. The media just outside the port are then the reservoir's, and what the port carries enters or leaves the reservoir. */
  reservoir?: string;
  /**
   * The concentration of each named signal just outside the port. Names are unique within the list, and their order is kept.
   * @default []
   */
  media?: {
    name: string;
    value: number;
  }[];
}

/** Walls stated one by one, around an optional lattice for signals. */
export interface ChamberDevice {
  type: "Chamber";
  /** @default [] */
  planes?: {
    /** @default [0,0,0] */
    point?: Vec3;
    /** @default [0,1,0] */
    inwardNormal?: Vec3;
  }[];
  /** @default [] */
  spheres?: Array<{
    /** @default [0,0,0] */
    center?: Vec3;
    /** @default 1 */
    radius?: number;
    /**
     * The side of the surface that cells are kept on.
     * @default "Outside"
     */
    allowedRegion?: "Outside" | "Inside";
  }>;
  /** @default [] */
  boxes?: Array<{
    /** @default [0,0,0] */
    center?: Vec3;
    /** @default [1,1,1] */
    halfExtents?: Vec3;
    /**
     * The side of the surface that cells are kept on.
     * @default "Outside"
     */
    allowedRegion?: "Outside" | "Inside";
  }>;
  /** @default [] */
  cylinders?: Array<{
    /** @default [0,0,0] */
    center?: Vec3;
    /** @default 1 */
    radius?: number;
    /** @default 1 */
    halfHeight?: number;
    /**
     * The side of the surface that cells are kept on.
     * @default "Outside"
     */
    allowedRegion?: "Outside" | "Inside";
  }>;
  /** The lattice the chamber's signals live on. Absent, the chamber carries no signal lattice of its own. */
  lattice?: {
    /** @default [0,0,0] */
    origin?: Vec3;
    /** The number of sites along x, y, and z. */
    shape: [number, number, number];
    /** @default [1,1,1] */
    spacing?: Vec3;
  };
  /**
   * Lattice sites inside a box or cylinder that keeps cells out are solid, and so are those outside one that holds them.
   * @default false
   */
  wallsBlockSignals?: boolean;
  /**
   * Openings in the lattice's sides. Each opens a whole side and states no span.
   * @default []
   */
  ports?: Port[];
}

/** Fluid drawn as boxes on a common floor, such as a window of a chip design. */
export interface LayoutDevice {
  type: "Layout";
  /** Boxes of fluid standing on the floor at z = 0. */
  boxes: {
    low: Vec3;
    high: Vec3;
  }[];
  /** The extent of the window in x and y. */
  size: [number, number];
  /** @default 10 */
  wallThickness?: number;
  /**
   * Openings in the window's sides, with spans measured from its corner.
   * @default []
   */
  ports?: Port[];
  /**
   * Solves the resolved Stokes flow through the ports in place of the shallow depth-averaged flow.
   * @default false
   */
  resolvedFlow?: boolean;
}

/** A cylinder about the z axis that holds the cells inside it. */
export interface DishDevice {
  type: "Dish";
  /** @default 30 */
  radius?: number;
  /** @default 2 */
  height?: number;
  /** @default [0,0,0] */
  center?: Vec3;
}

/** A floor at z = 0 with open space above it. */
export interface SubstrateDevice {
  type: "Substrate";
}

/** Where the cells live. */
export type Device = ChamberDevice | LayoutDevice | DishDevice | SubstrateDevice;

export interface EnvironmentSurfaceAdhesion {
  /**
   * The most force one link carries, in pN. A group of links pulled that hard gives way and lets go. Zero is no adhesion.
   * @default 0
   */
  strength?: number;
  /**
   * The force of one link per unit of its stretch, in pN per unit length.
   * @default 100
   */
  stiffness?: number;
  /**
   * Maximum gap for capture. The rate falls linearly from full at contact to zero at this distance.
   * @default 0.05
   */
  reach?: number;
  /**
   * Rate per free site at full activity and contact, per unit time.
   * @default 0
   */
  bindingRate?: number;
  /**
   * The rate at which a link that carries no force lets go, per unit time.
   * @default 0
   */
  unbindingRate?: number;
  /**
   * The force that multiplies a link's rate of letting go by e, in pN. Zero is a rate that does not depend on force.
   * @default 0
   */
  forceScale?: number;
  /**
   * Maximum number of links in a group.
   * @default 1
   */
  sites?: number;
}

export interface Adsorption {
  /** Uptake speed at an empty surface, in µm per unit time. */
  bindingRate: number;
  /** Fractional release rate per unit time. */
  releaseRate: number;
  /** Surface amount per µm² at which adsorption stops. */
  saturationDensity: number;
}

export interface Coating {
  /** Amount per µm³ of hydrated coating. */
  density: number;
  /** Amount per µm² for half activity. */
  halfDensity: number;
  /**
   * Decay rate per unit time in the coating, liquid, film and any fragments.
   * @default 0
   */
  decayRate?: number;
  adsorption: Adsorption;
  /** Include hydrated shell thickness in the adhesive range. */
  coatingReach?: boolean;
  /** Direct transfer of contacting coating to wall film per unit time. */
  depositionRate?: number;
  /** Reversible liquid exchange on the surface of each free or wall-bound EPS fragment. */
  aggregateAdsorption?: Adsorption;
  /** Hydrated thickness in µm at which a coating can shed a fragment. */
  sheddingThickness?: number;
  /** Fraction of the coating transferred on successful placement. */
  sheddingFraction?: number;
  /** Experimental CPU runs only. Viscosity divided by solvent viscosity. The only input is this signal's mobile chain concentration in µM. */
  relativeViscosity?: Expression;
  /**
   * Relative viscosity increase per unit mobile concentration.
   * @default 0
   */
  viscosityCoefficient?: number;
  wallAdsorption?: Adsorption;
  wallAdhesion?: EnvironmentSurfaceAdhesion;
  cellAdhesion?: EnvironmentSurfaceAdhesion;
  partners?: "sameCoating" | "anyCell";
}

/** How the medium carries one signal. */
export interface Medium {
  signal: string;
  /** How fast the signal spreads, in µm² per unit of time. */
  diffusion: number;
  /**
   * The concentration of media entering through a port that names none, as a function of model time.
   * @default {}
   */
  inlet?: {
    /**
     * The concentration until the first listed time.
     * @default 0
     */
    initial?: number;
    /**
     * Strictly increasing.
     * @default []
     */
    times?: number[];
    /**
     * One concentration per time.
     * @default []
     */
    values?: number[];
    /**
     * The concentration varies linearly from each listed value to the next.
     * @default false
     */
    ramp?: boolean;
  };
  /**
   * The concentration just outside a port that names none, where media leaves through it.
   * @default 0
   */
  outlet?: number;
  /**
   * The concentration the fluid starts at.
   * @default 0
   */
  initial?: number;
  /** Experimental CPU runs only. Cell coatings, mobile EPS, wall deposits and optional shed fragments. */
  coating?: Coating;
}

export interface Environment {
  /** @default {"type":"Substrate"} */
  device?: Device;
  /**
   * The liquid the device carries.
   * @default {}
   */
  fluid?: {
    /**
     * Dynamic viscosity in Pa·s. The default is water at 20 °C.
     * @default 0.001
     */
    viscosity?: number;
  };
  /**
   * What the device's walls, floor, and roof are to a cell they press on.
   * @default {}
   */
  surface?: {
    /**
     * The friction of a surface on a cell it presses on: a force per unit speed, per unit of the cell's length, and per unit of the force the surface presses with. A wall presses on a cell that overlaps it, as a floor and a roof closer together than a cell is wide do. Zero is a surface that only keeps cells out.
     * @default 0
     */
    friction?: number;
    /**
     * How the poles of cells stick to the surface. A pole within reach of a wall binds links to it, and each link lets go at a rate that rises with the force it carries. The links of a pole hold its end at the mean of where it was as each of them bound.
     * @default {}
     */
    adhesion?: EnvironmentSurfaceAdhesion;
  };
  /**
   * Well-mixed volumes of liquid outside the device, behind its ports. Reservoirs are unique by name.
   * @default []
   */
  reservoirs?: {
    name: string;
    /** In cubic micrometers. */
    volume: number;
    /**
     * The concentration of each named signal the reservoir starts with.
     * @default []
     */
    initial?: {
      name: string;
      value: number;
    }[];
    /**
     * The volume the feed brings in per unit of time.
     * @default 0
     */
    feedFlow?: number;
    /**
     * The concentration of each named signal in the feed.
     * @default []
     */
    feed?: {
      name: string;
      value: number;
    }[];
  }[];
  /**
   * The signals the medium carries. Signals are unique within the list, and their order is kept.
   * @default []
   */
  media?: Medium[];
  /** Cells for which this is not zero leave the model. */
  removal?: Expression;
}

/** Loads are forces in units of drag times length squared per time. */
export interface Mechanics {
  /**
   * Whether cells push on each other and on the walls while they grow.
   * @default true
   */
  enabled?: boolean;
  /**
   * Contact force per unit of overlap.
   * @default 10000
   */
  contactStiffness?: number;
  /**
   * Force per unit of a cell's overlap with a wall. The default is the stiffness of a cell pressed against a rigid wall, twice that of two cells against each other.
   * @default 20000
   */
  wallStiffness?: number;
  /**
   * The stiffness of a cell's length, in pN: that of its wall times its cross-section. A cell under a steady axial load F comes to its length at rest divided by 1 + F over this, so a load equal to it halves the cell. For small loads the cell is shorter by the fraction F over this.
   * @default 1000000
   */
  axialStiffness?: number;
  /**
   * How a cell's elongation responds to the axial load its contacts put on it.
   * @default {}
   */
  load?: {
    /** @default "None" */
    type?: "None" | "Exponential" | "Linear";
    /** @default 0 */
    sensitivity?: number;
    /** @default 0 */
    freeLoad?: number;
    /** @default 1 */
    stallLoad?: number;
  };
}

/** The discretization the model is computed with. */
export interface Numerics {
  /** The time step the model is meant to be advanced by. */
  timeStep?: number;
  /** @default {} */
  lattice?: {
    /** The spacing of the signal lattice. Absent, the device sets it. */
    spacing?: Vec3;
  };
  /** @default {} */
  signals?: {
    /** @default "Upwind" */
    advection?: "Upwind" | "VanLeer";
    /** @default {} */
    solver?: {
      /** @default 10000 */
      maxIterations?: number;
      /** @default 1e-7 */
      absoluteTolerance?: number;
      /** @default 0.00001 */
      relativeTolerance?: number;
    };
  };
  /**
   * The contact solve. It has no effect in a model whose mechanics are disabled.
   * @default {}
   */
  contact?: {
    /** @default 0.001 */
    overlapTolerance?: number;
    /** @default 20000 */
    maxIterations?: number;
  };
  /** @default {} */
  flow?: {
    /**
     * Re-solves the flow around the colony every this many steps. Zero leaves the flow as it was first solved.
     * @default 0
     */
    resolveInterval?: number;
    /**
     * The relative tolerance of every flow solve.
     * @default 0.000001
     */
    tolerance?: number;
    /** @default 50000 */
    maxIterations?: number;
  };
  /** @default {} */
  degradation?: {
    /**
     * Refreshes what the cells degrade every this many steps.
     * @default 1
     */
    interval?: number;
  };
}

export interface Author {
  givenName?: string;
  familyName: string;
  orcid?: string;
  affiliation?: string;
}

/** Who made the model and under what terms. */
export interface About {
  authors?: Author[];
  /** An SPDX license identifier or expression. */
  license?: string;
  /** Publications that describe the model. */
  citations?: string[];
  /** Models this one was made from. */
  derivedFrom?: string[];
  created?: string;
  modified?: string;
  /** The tool that wrote the document. */
  generator?: string;
}

/** A link from the model, or from something it names, to an outside resource. */
export interface Reference {
  subject:
    | {
      type: "Model";
    }
    | {
      type: "Strain" | "Signal" | "Species" | "Property";
      name: string;
    };
  /** A BioModels qualifier. */
  qualifier: "bqbiol:encodes" | "bqbiol:hasPart" | "bqbiol:hasProperty" | "bqbiol:hasTaxon" | "bqbiol:hasVersion" | "bqbiol:is" | "bqbiol:isDescribedBy" | "bqbiol:isEncodedBy" | "bqbiol:isHomologTo" | "bqbiol:isPartOf" | "bqbiol:isPropertyOf" | "bqbiol:isVersionOf" | "bqbiol:occursIn" | "bqmodel:hasInstance" | "bqmodel:is" | "bqmodel:isDerivedFrom" | "bqmodel:isDescribedBy" | "bqmodel:isInstanceOf";
  resource: string;
}

export interface ModelSpec {
  /** The model's name for people. Absent, it is the resource name. */
  title?: string;
  description?: string;
  /**
   * UCUM codes of the units the model's quantities are in.
   * @default {}
   */
  units?: {
    /** @default "um" */
    length?: "um";
    /**
     * The physical duration of one unit of model time.
     * @default "min"
     */
    time?: "s" | "min" | "h";
  };
  about?: About;
  references?: Reference[];
  /** Extension data, keyed by extension name. */
  extensions?: JsonObject;
  /** Extensions a reader must implement to run the model. */
  extensionsRequired?: string[];
  /**
   * Strain names are unique, and the order of strains is kept.
   * @default []
   */
  strains?: Strain[];
  /** @default {} */
  environment?: Environment;
  /** @default {} */
  mechanics?: Mechanics;
  /**
   * How the cells and the device's flow act on each other each time the flow is re-solved.
   * @default {}
   */
  flowFeedback?: {
    /**
     * How crowding raises the fluid's drag on a cell: a sphere's by the factor 1 + hindrance f / (1 - f)^3 at the volume fraction f of cells around it, and a rod's by that addition on the sphere of its own volume, times up to 1.13 along its axis and 1.72 across it. Zero leaves crowding out.
     * @default 10
     */
    hindrance?: number;
    /**
     * The volume fraction the crowding factor is capped at.
     * @default 0.9
     */
    maxVolumeFraction?: number;
    /**
     * The radius each cell's drag and force are spread over.
     * @default 4
     */
    averagingRadius?: number;
    /**
     * The flow is solved again once what the cells exert on it has changed by this share since it was last solved. Zero solves it only at the interval.
     * @default 0
     */
    couplingTolerance?: number;
  };
  /** @default {} */
  degradation?: {
    /** @default 4 */
    averagingRadius?: number;
  };
  /** @default {} */
  numerics?: Numerics;
}
