// Written by scripts/generate.ts from the schemas of spec/v1alpha1. Do not edit.

import type { JsonObject, JsonValue } from "../json.ts";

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
  } & (
    | {
        /** The resource name of the model to run. */
        modelRef: {
          name: string;
        };
        model?: never;
      }
    | {
        modelRef?: never;
        /** The model to run, held inline. Its name, when absent, is the run's. */
        model: {
          metadata?: Metadata;
          /** @default {} */
          spec?: ModelSpec;
        };
      }
  );
  /** What an engine has computed. A reader ignores it. */
  status?: JsonObject;
}

/** Three reals: x, y, and z. */
export type Vec3 = [number, number, number];

/** Kubernetes object metadata. A reader keeps name, namespace, labels, and annotations, and accepts and drops the members a cluster fills in. */
export interface Metadata {
  name?: string;
  namespace?: string;
  labels?: Record<string, string>;
  annotations?: Record<string, string>;
  uid?: JsonValue;
  resourceVersion?: JsonValue;
  generation?: JsonValue;
  creationTimestamp?: JsonValue;
  deletionTimestamp?: JsonValue;
  deletionGracePeriodSeconds?: JsonValue;
  finalizers?: JsonValue;
  ownerReferences?: JsonValue;
  managedFields?: JsonValue;
  generateName?: JsonValue;
  selfLink?: JsonValue;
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
   * The strains whose touch can change the cell.
   * @default []
   */
  neighbors?: string[];
  /**
   * The chance, per step and per touching neighbor, that the cell changes.
   * @default 0
   */
  probability?: number;
  /** The cell changes when this is not zero. */
  condition?: Expression;
}

/** A kind of cell and what it does. */
export interface Strain {
  name: string;
  /**
   * The radius of a founder that states none.
   * @default 0.5
   */
  radius?: number;
  /** The elongation rate of a cell, per unit time, as a fraction of its length. */
  growth?: Expression;
  /**
   * The rate of change of each intracellular species. Growth dilutes it besides. Names are unique within the list, and their order is kept.
   * @default []
   */
  expression?: {
    name: string;
    value: Expression;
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
  /** A cell divides on reaching a length drawn afresh for every cell. */
  divisionLength?: Distribution;
  /**
   * The drawn division length is what the cell grows by after its birth.
   * @default false
   */
  addsLength?: boolean;
  /** A cell divides when this is not zero. */
  divisionCondition?: Expression;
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
   * When a fixed cell divides, the daughter nearer the place its lineage was first fixed stays fixed and the other is released.
   * @default false
   */
  anchors?: boolean;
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
  divisionOrientation?: DivisionOrientation;
}

/** An opening in one side of a layout. */
export interface Port {
  /** @default "YLower" */
  side?: "XLower" | "XUpper" | "YLower" | "YUpper" | "ZLower" | "ZUpper";
  /** Where the opening starts along its side. */
  low: number;
  /** Where the opening ends along its side. */
  high: number;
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
    /**
     * A positive coefficient of the wall's constraint.
     * @default 1
     */
    coefficient?: number;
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
    /**
     * A positive coefficient of the wall's constraint.
     * @default 1
     */
    coefficient?: number;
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
    /**
     * A positive coefficient of the wall's constraint.
     * @default 1
     */
    coefficient?: number;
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
    /**
     * A positive coefficient of the wall's constraint.
     * @default 1
     */
    coefficient?: number;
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
   * Lattice sites inside a box or cylinder that keeps cells out are solid.
   * @default false
   */
  wallsBlockSignals?: boolean;
  /**
   * The lower and upper y faces hold each medium's inlet and outlet concentrations, and flow runs between them.
   * @default false
   */
  yFlowFaces?: boolean;
}

/** An open-sided cell trap beside a straight flow channel. */
export interface TrapChannelDevice {
  type: "TrapChannel";
  /**
   * The trap's depth, width, and height.
   * @default [40,20,1.5]
   */
  trap?: Vec3;
  /** @default 20 */
  channelWidth?: number;
  /** Absent, the channel is six trap widths long. */
  channelLength?: number;
  /** @default 2 */
  wallThickness?: number;
}

/** A shallow monolayer cavity beside a tall channel. */
export interface BiopixelTrapDevice {
  type: "BiopixelTrap";
  /** @default 85 */
  trapDepth?: number;
  /** @default 100 */
  trapWidth?: number;
  /** @default 1.65 */
  trapHeight?: number;
  /** @default 100 */
  channelWidth?: number;
  /** @default 10 */
  channelHeight?: number;
  /** @default 300 */
  channelLength?: number;
  /** @default 10 */
  wallThickness?: number;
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
  /**
   * The face media enters through when there are no ports.
   * @default "YLower"
   */
  inlet?: "XLower" | "XUpper" | "YLower" | "YUpper" | "ZLower" | "ZUpper";
  /** @default 10 */
  wallThickness?: number;
  /** @default [] */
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
export type Device = ChamberDevice | TrapChannelDevice | BiopixelTrapDevice | LayoutDevice | DishDevice | SubstrateDevice;

/** How the medium carries one signal. */
export interface Medium {
  signal: string;
  /** @default 0 */
  diffusion?: number;
  /**
   * The concentration entering with the media, as a function of model time.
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
   * The concentration held just outside the device's outlet.
   * @default 0
   */
  outlet?: number;
  /**
   * The concentration the fluid starts at.
   * @default 0
   */
  initial?: number;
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
    /**
     * Density in kg/m³. Zero leaves inertia out of the flow.
     * @default 0
     */
    density?: number;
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
     * How the poles of cells stick to the surface. A pole within reach of a wall binds links to it, and each link lets go at a rate that rises with the force it carries. The links of a pole hold its end where it was when the first of them bound.
     * @default {}
     */
    adhesion?: {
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
       * How far the surface of a pole may be from a wall and still bind to it.
       * @default 0.05
       */
      reach?: number;
      /**
       * The rate at which a free site of a pole within reach binds, per unit time.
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
       * The links a pole can hold on each supporting surface.
       * @default 1
       */
      sites?: number;
    };
  };
  /**
   * The mean speed of the media through the device.
   * @default 0
   */
  flowSpeed?: number;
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
   * Tangential resistance per loaded cell pair, in pN times model time per micrometre.
   * @default 0
   */
  pairResistance?: number;
  /**
   * Young’s modulus of the upper half-space in pN per square micrometre. Zero disables roof mechanics.
   * @default 0
   */
  roofModulus?: number;
  /**
   * Poisson ratio of the upper half-space, greater than -1 and at most 0.5.
   * @default 0.5
   */
  roofPoissonRatio?: number;
  /**
   * Gaussian contact footprint standard deviation in micrometres.
   * @default 0.25
   */
  roofFootprint?: number;
  /**
   * Pressure-dependent tangential friction of the upper plane.
   * @default 0
   */
  roofFriction?: number;
  /**
   * The axial load that would press a cell's length to nothing if its length went on yielding in proportion, in pN: the stiffness of the cell's wall times its cross-section. A cell under an axial load F is shorter than its length at rest by the fraction F over this.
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
    /** @default "BackwardEuler" */
    integration?: "ForwardEuler" | "CrankNicolson" | "BackwardEuler";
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
    /** @default 0.1 */
    candidateMargin?: number;
    /** @default 0.05 */
    maxOverlapRecovery?: number;
    /** @default 0.25 */
    maxGrowthFraction?: number;
    /** @default 20000 */
    maxIterations?: number;
    /** @default 10 */
    maxRefinements?: number;
    /** @default 12 */
    maxStepHalvings?: number;
    /** @default 0.1 */
    parallelSineThreshold?: number;
    /** @default 0.000001 */
    contactDegeneracyEpsilon?: number;
    /** @default 0.000001 */
    constraintDegeneracyEpsilon?: number;
  };
  /** @default {} */
  flow?: {
    /**
     * Re-solves the flow around the colony every this many steps. Zero leaves the flow as it was first solved.
     * @default 0
     */
    resolveInterval?: number;
    /** @default 0.000001 */
    tolerance?: number;
    /** @default 50000 */
    maxIterations?: number;
    /**
     * The tolerance of the flow through a layout's ports.
     * @default 0.000001
     */
    portTolerance?: number;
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
  /**
   * The turn every strain takes at division unless it states its own.
   * @default {"type":"Planar","angle":{"type":"Uniform","lower":-0.001,"upper":0.001},"axis":[0,0,1]}
   */
  divisionOrientation?: DivisionOrientation;
}

export interface ExactDivisionOrientation {
  type: "Exact";
}

export interface PlanarDivisionOrientation {
  type: "Planar";
  angle: Distribution;
  axis: Vec3;
}

export interface IsotropicDivisionOrientation {
  type: "Isotropic";
  angle: Distribution;
}

/** The turn at division, in radians. Each daughter draws independently. */
export type DivisionOrientation = ExactDivisionOrientation | PlanarDivisionOrientation | IsotropicDivisionOrientation;
