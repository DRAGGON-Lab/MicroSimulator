// The model builder: strains, an environment, and mechanics, gathered into a
// Model document or a Run of it, and run by the engine.

import { Environment } from "./environment.ts";
import {
  ModelError,
  type Property,
  type Signal,
  type Species,
} from "./expr.ts";
import type * as documents from "./generated/documents.ts";
import type { JsonObject } from "./json.ts";
import { apiVersion } from "./normalize.ts";
import { Strain } from "./strain.ts";

// A cell the model starts with. `species` and `properties` give the levels
// this founder starts with, by name, in place of its strain's.
export interface Founder extends Omit<
  documents.Founder,
  "species" | "properties"
> {
  species?: Readonly<Record<string, number>>;
  properties?: Readonly<Record<string, number>>;
}

type Load = NonNullable<documents.Mechanics["load"]>;
type Contact = NonNullable<documents.Numerics["contact"]>;
type Feedback = NonNullable<documents.ModelSpec["flowFeedback"]>;

// How cells push on each other and on walls, and the limits of the contact
// solve.
export interface Mechanics
  extends Omit<documents.Mechanics, "enabled">, Contact {}

// How the colony resists the device's flow.
export type FlowFeedback = Feedback;

export type TimeUnit = NonNullable<
  NonNullable<documents.ModelSpec["units"]>["time"]
>;
export type Qualifier = documents.Reference["qualifier"];
export type About = documents.About;

// What a run states beside its model.
export interface RunOptions {
  // The run's resource name. Left out, the run is named as its model is.
  name?: string;
  // The seed of every random draw, an unsigned 64-bit integer.
  seed?: bigint | number | string;
  timeStep?: number;
  stop?: NonNullable<documents.Run["spec"]["stop"]>;
  backend?: NonNullable<documents.Run["spec"]["backend"]>;
  checkpoint?: NonNullable<documents.Run["spec"]["checkpoint"]>;
  output?: NonNullable<documents.Run["spec"]["output"]>;
  reservedCapacity?: number;
}

// Where a run arrived.
export interface RunReport {
  // The steps the run took.
  completedSteps: number;
  stopReason: "stepLimit" | "cellCount" | "interrupted";
  // The model time reached.
  time: number;
  cellCount: number;
  // The last checkpoint's path, or null when the run states no output.
  output: string | null;
  // The paths of the checkpoints written along the way, in order.
  periodicCheckpoints: string[];
}

// How a run is carried out, beside what it states.
export interface RunSettings {
  // Replaces checkpoints that exist. Without it, they fail the run.
  overwrite?: boolean;
  // Ends the run after the step it is taking. The run still writes its last
  // checkpoint and reports `stopReason: "interrupted"`.
  signal?: AbortSignal;
}

// The package that holds the engine. It is native and runs under Node.js, so
// it is loaded when a model is run and never by a program that only states
// models.
const enginePackage = "@microsimulator/engine";

interface Engine {
  run(document: documents.Run, settings?: RunSettings): Promise<RunReport>;
}

async function engine(): Promise<Engine> {
  try {
    return (await import(/* @vite-ignore */ enginePackage)) as Engine;
  } catch (cause) {
    const failure = new ModelError(
      `running a model needs the ${enginePackage} package, which runs under Node.js`,
    );
    failure.cause = cause;
    throw failure;
  }
}

// Elongation is unscaled up to `freeLoad`, falls linearly, and stops at
// `stallLoad`.
export function linearLoad(stallLoad: number, freeLoad = 0): Load {
  if (!(freeLoad >= 0 && stallLoad > freeLoad && Number.isFinite(stallLoad))) {
    throw new ModelError(
      "a growth stall load must exceed a free load that is not negative",
    );
  }
  return { type: "Linear", freeLoad, stallLoad };
}

// Elongation is scaled by exp(-sensitivity × load).
export function exponentialLoad(sensitivity: number): Load {
  if (!(sensitivity >= 0 && Number.isFinite(sensitivity))) {
    throw new ModelError("a growth load sensitivity must not be negative");
  }
  return { type: "Exponential", sensitivity };
}

const resourceName =
  /^[a-z0-9]([-a-z0-9]{0,61}[a-z0-9])?(\.[a-z0-9]([-a-z0-9]{0,61}[a-z0-9])?)*$/;

/**
 * The resource name a title gives: its letters in lower case and its digits,
 * with each run of anything else as one hyphen, and at most 63 characters.
 */
export function resourceNameFrom(title: string): string {
  let name = "";
  for (const letter of title) {
    if (/^[a-z0-9]$/.test(letter)) {
      name += letter;
    } else if (/^[A-Z]$/.test(letter)) {
      name += letter.toLowerCase();
    } else if (name !== "" && !name.endsWith("-")) {
      name += "-";
    }
  }
  name = name.slice(0, 63).replace(/-+$/, "");
  return name === "" ? "model" : name;
}

function named(
  entries: Readonly<Record<string, number>>,
): Array<{ name: string; value: number }> {
  return Object.entries(entries).map(([name, value]) => ({ name, value }));
}

function founderJson(founder: Founder): documents.Founder {
  const { species, properties, ...rest } = founder;
  const held: documents.Founder = { ...rest };
  if (species !== undefined) {
    held.species = named(species);
  }
  if (properties !== undefined) {
    held.properties = named(properties);
  }
  return held;
}

function seedText(seed: bigint | number | string): string {
  if (typeof seed === "number" && !Number.isSafeInteger(seed)) {
    throw new ModelError(
      "a seed beyond 2^53 - 1 is written as a bigint or a decimal string",
    );
  }
  const text = String(seed);
  if (!/^(0|[1-9][0-9]{0,19})$/.test(text) || BigInt(text) >= 2n ** 64n) {
    throw new ModelError("a seed is an unsigned 64-bit integer");
  }
  return text;
}

const contactMembers = [
  "overlapTolerance",
  "maxIterations",
] as const satisfies ReadonlyArray<keyof Contact>;

/**
 * A model being stated. Each verb returns the builder, so that they chain,
 * and `document` and `run` give what has been stated so far.
 */
export class ModelBuilder {
  readonly #title: string;
  readonly #strains: Array<{ strain: Strain; founders: readonly Founder[] }> =
    [];
  readonly #references: documents.Reference[] = [];
  #name: string | undefined;
  #description: string | undefined;
  #timeUnit: TimeUnit | undefined;
  #about: About | undefined;
  #environment: Environment | undefined;
  #mechanics: Mechanics | false | undefined;
  #feedback: FlowFeedback | undefined;
  #resolveInterval: number | undefined;
  #flowLimits: { tolerance: number; maxIterations: number } | undefined;
  #degradation: { interval: number; averagingRadius: number } | undefined;
  #timeStep: number | undefined;

  // `title` is the model's name for people.
  constructor(title: string) {
    if (title === "") {
      throw new ModelError("a model needs a title");
    }
    this.#title = title;
  }

  // The cells live in this environment.
  inside(environment: Environment): this {
    this.#environment = environment;
    return this;
  }

  // The model starts with these cells of a strain. Strains are numbered in
  // the order they are inoculated.
  inoculate(strain: Strain, founders: readonly Founder[] = []): this {
    this.#strains.push({ strain, founders });
    return this;
  }

  mechanics(mechanics: Mechanics): this {
    this.#mechanics = mechanics;
    return this;
  }

  // Cells grow and divide without pushing on anything.
  withoutMechanics(): this {
    this.#mechanics = false;
    return this;
  }

  // The flow is solved again around the colony every this many steps.
  resolvingFlowEvery(steps: number, feedback: FlowFeedback = {}): this {
    if (!(Number.isSafeInteger(steps) && steps > 0)) {
      throw new ModelError("the flow must be re-solved at least every step");
    }
    this.#resolveInterval = steps;
    this.#feedback = feedback;
    return this;
  }

  // The flow is solved to this relative tolerance in at most
  // `maxIterations` iterations.
  solvingFlowTo(tolerance: number, maxIterations: number): this {
    if (!(Number.isFinite(tolerance) && tolerance > 0)) {
      throw new ModelError("the flow tolerance must be finite and positive");
    }
    if (!(Number.isSafeInteger(maxIterations) && maxIterations > 0)) {
      throw new ModelError("the flow solve needs at least one iteration");
    }
    this.#flowLimits = { tolerance, maxIterations };
    return this;
  }

  // What the cells degrade, and how they slow diffusion, is refreshed every this many steps, with each
  // cell's biomass spread over a radius.
  refreshingDegradationEvery(steps: number, averagingRadius = 4): this {
    this.#degradation = { interval: steps, averagingRadius };
    return this;
  }

  // The time step the model is meant to be advanced by.
  steppingBy(timeStep: number): this {
    if (!(Number.isFinite(timeStep) && timeStep > 0)) {
      throw new ModelError("a model's time step must be positive and finite");
    }
    this.#timeStep = timeStep;
    return this;
  }

  // The model's resource name. Left out, the title gives it.
  resourceName(name: string): this {
    if (name.length > 253 || !resourceName.test(name)) {
      throw new ModelError(
        "a resource name is lower-case letters, digits, hyphens, and dots, at most 253 characters and 63 between dots",
      );
    }
    this.#name = name;
    return this;
  }

  describing(description: string): this {
    this.#description = description;
    return this;
  }

  // The physical duration of one unit of model time.
  timeUnit(unit: TimeUnit): this {
    this.#timeUnit = unit;
    return this;
  }

  // Who made the model and under what terms.
  about(about: About): this {
    this.#about = about;
    return this;
  }

  // Links the model, or a strain, signal, species, or property of it, to an
  // outside resource.
  reference(
    subject: "Model" | Strain | Signal | Species | Property,
    qualifier: Qualifier,
    resource: string,
  ): this {
    this.#references.push({
      subject:
        subject === "Model"
          ? { type: "Model" }
          : {
              type: subject instanceof Strain ? "Strain" : subject.kind,
              name: subject.name,
            },
      qualifier,
      resource,
    });
    return this;
  }

  #spec(): documents.ModelSpec {
    const spec: documents.ModelSpec = { title: this.#title };
    if (this.#description !== undefined) {
      spec.description = this.#description;
    }
    if (this.#timeUnit !== undefined) {
      spec.units = { time: this.#timeUnit };
    }
    if (this.#about !== undefined) {
      spec.about = this.#about;
    }
    if (this.#references.length > 0) {
      spec.references = this.#references;
    }
    spec.strains = this.#strains.map(({ strain, founders }) => ({
      ...strain.toJSON(),
      founders: founders.map(founderJson),
    }));

    const numerics: documents.Numerics = this.#environment?.numerics() ?? {};
    if (this.#environment !== undefined) {
      spec.environment = this.#environment.toJSON();
    }
    for (const { strain } of this.#strains)
      strain.checkCoatings(spec.environment?.media ?? []);
    if (this.#timeStep !== undefined) {
      numerics.timeStep = this.#timeStep;
    }
    if (this.#mechanics === false) {
      spec.mechanics = { enabled: false };
    } else if (this.#mechanics !== undefined) {
      const physical: JsonObject = { ...this.#mechanics };
      const contact: JsonObject = {};
      for (const member of contactMembers) {
        if (physical[member] !== undefined) {
          contact[member] = physical[member];
        }
        delete physical[member];
      }
      spec.mechanics = physical;
      if (Object.keys(contact).length > 0) {
        numerics.contact = contact;
      }
    }
    if (this.#resolveInterval !== undefined) {
      spec.flowFeedback = { ...this.#feedback };
      numerics.flow = { resolveInterval: this.#resolveInterval };
    }
    if (this.#flowLimits !== undefined) {
      numerics.flow = { ...numerics.flow, ...this.#flowLimits };
    }
    if (this.#degradation !== undefined) {
      spec.degradation = {
        averagingRadius: this.#degradation.averagingRadius,
      };
      numerics.degradation = { interval: this.#degradation.interval };
    }
    if (Object.keys(numerics).length > 0) {
      spec.numerics = numerics;
    }
    return structuredClone(spec);
  }

  #metadata(): { name: string } {
    return { name: this.#name ?? resourceNameFrom(this.#title) };
  }

  /**
   * The Model document of what has been stated. It holds only the members
   * that were stated: `normalizeDocument` writes out the rest, and the engine's
   * `validateDocument` says what stops the model from being run.
   */
  document(): documents.Model {
    return {
      apiVersion,
      kind: "Model",
      metadata: this.#metadata(),
      spec: this.#spec(),
    };
  }

  /**
   * Runs the model to the end `options.stop` states, writing the checkpoints
   * `options.output` and `options.checkpoint` state, and gives where the run
   * arrived. A relative output path is relative to the working directory.
   * The run is `runDocument(options)`, taken by the engine off the JavaScript
   * thread.
   */
  async run(
    options: RunOptions = {},
    settings: RunSettings = {},
  ): Promise<RunReport> {
    return (await engine()).run(this.runDocument(options), settings);
  }

  // A Run document that holds the model inline.
  runDocument(options: RunOptions = {}): documents.Run {
    const { name, seed, ...rest } = options;
    const metadata = this.#metadata();
    return {
      apiVersion,
      kind: "Run",
      metadata: { name: name ?? metadata.name },
      spec: {
        model: { metadata, spec: this.#spec() },
        ...(seed === undefined ? {} : { seed: seedText(seed) }),
        ...structuredClone(rest),
      },
    };
  }
}

export function model(title: string): ModelBuilder {
  return new ModelBuilder(title);
}
