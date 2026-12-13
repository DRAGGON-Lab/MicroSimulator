// The rules of the specification that span members, which no schema states.
// Each takes a model's spec as the schema has read it, with every default
// written out, and rejects it at a document path.

import type {
  Distribution,
  DivisionOrientation,
  Expression,
  ModelSpec,
  Strain,
} from "./generated/documents.ts";
import { fail, itemPath } from "./schema.ts";
import {
  isReservedProperty,
  symbolsOf,
  walk,
  type Symbols,
} from "./symbols.ts";

interface Named {
  name: string;
}

function uniqueNames(
  entries: readonly Named[] | undefined,
  path: string,
): void {
  const seen = new Set<string>();
  (entries ?? []).forEach(({ name }, index) => {
    if (seen.has(name)) {
      fail(`${itemPath(path, index)}.name`, `'${name}' is named twice`);
    }
    seen.add(name);
  });
}

function distribution(held: Distribution | undefined, path: string): void {
  if (held === undefined) {
    return;
  }
  if (held.type === "Uniform" && held.upper < held.lower) {
    fail(
      path,
      "a uniform distribution's upper bound must not be below its lower bound",
    );
  }
  if (held.type === "Normal" && held.deviation < 0) {
    fail(path, "a normal distribution's deviation must not be negative");
  }
  if (
    held.minimum !== undefined &&
    held.maximum !== undefined &&
    held.maximum < held.minimum
  ) {
    fail(path, "a distribution's bounds must be ordered");
  }
}

function checkOrientation(
  rule: DivisionOrientation | undefined,
  path: string,
): void {
  if (rule === undefined || rule.type === "Exact") return;
  distribution(rule.angle, path + ".angle");
  if (rule.type === "Planar" && Math.hypot(...rule.axis) === 0) {
    fail(path, "a planar division axis must be finite and nonzero");
  }
}

function statedStrain(strain: Strain, path: string): void {
  for (const member of [
    "expression",
    "exchange",
    "degradation",
    "assignment",
  ] as const) {
    uniqueNames(strain[member], `${path}.${member}`);
  }
  if (strain.divisionOrientation !== undefined && strain.jitter !== undefined) {
    fail(
      path + ".jitter",
      "choose either divisionOrientation or legacy jitter",
    );
  }
  checkOrientation(strain.divisionOrientation, path + ".divisionOrientation");
  distribution(strain.divisionLength, `${path}.divisionLength`);
  for (const member of [
    "inheritance",
    "initialSpecies",
    "initialProperties",
  ] as const) {
    const at = `${path}.${member}`;
    uniqueNames(strain[member], at);
    (strain[member] ?? []).forEach(({ value }, index) => {
      distribution(value, `${itemPath(at, index)}.value`);
    });
  }
  (strain.transitions ?? []).forEach((transition, index) => {
    const onContact = (transition.neighbors ?? []).length > 0;
    if (onContact === (transition.condition !== undefined)) {
      fail(
        itemPath(`${path}.transitions`, index),
        "a transition fires on contact or on a condition, and not on both",
      );
    }
  });
  (strain.founders ?? []).forEach((founder, index) => {
    const at = itemPath(`${path}.founders`, index);
    uniqueNames(founder.species, `${at}.species`);
    uniqueNames(founder.properties, `${at}.properties`);
  });
}

/**
 * The rules about what a model's members state, one member at a time or a few
 * together: names unique within a list, distributions and inlet schedules
 * that are ordered, a transition with one trigger, tolerances that can be met.
 */
export function checkStated(spec: ModelSpec, path: string): void {
  checkOrientation(spec.divisionOrientation, path + ".divisionOrientation");
  (spec.strains ?? []).forEach((strain, index) => {
    statedStrain(strain, itemPath(`${path}.strains`, index));
  });

  const environment = spec.environment ?? {};
  const signals = new Set<string>();
  (environment.media ?? []).forEach((medium, index) => {
    const at = itemPath(`${path}.environment.media`, index);
    if (signals.has(medium.signal)) {
      fail(`${at}.signal`, `'${medium.signal}' is named twice`);
    }
    signals.add(medium.signal);
    const inlet = medium.inlet ?? {};
    const times = inlet.times ?? [];
    const values = inlet.values ?? [];
    if (times.length !== values.length) {
      fail(`${at}.inlet`, "an inlet schedule needs one concentration per time");
    }
    if (times.some((time, at) => at > 0 && time <= (times[at - 1] as number))) {
      fail(`${at}.inlet`, "inlet schedule times must be strictly increasing");
    }
    if ((inlet.initial ?? 0) < 0 || values.some((value) => value < 0)) {
      fail(`${at}.inlet`, "inlet schedule concentrations must not be negative");
    }
    if ((medium.outlet ?? 0) < 0 || (medium.initial ?? 0) < 0) {
      fail(
        at,
        `signal '${medium.signal}' needs concentrations that are not negative`,
      );
    }
  });
  const device = environment.device;
  if (device?.type === "Layout") {
    const reservoirs = (environment.reservoirs ?? []).map(
      (reservoir) => reservoir.name,
    );
    (device.ports ?? []).forEach((port, index) => {
      const at = itemPath(`${path}.environment.device.ports`, index);
      uniqueNames(port.media, `${at}.media`);
      if (port.reservoir !== undefined) {
        if (!reservoirs.includes(port.reservoir)) {
          fail(
            `${at}.reservoir`,
            `a port opens onto reservoir '${port.reservoir}', which the environment does not hold`,
          );
        }
        if ((port.media ?? []).length > 0) {
          fail(at, "a port onto a reservoir carries the reservoir's media");
        }
      }
    });
  }

  const numerics = spec.numerics ?? {};
  if ((numerics.lattice?.spacing ?? []).some((spacing) => !(spacing > 0))) {
    fail(
      `${path}.numerics.lattice.spacing`,
      "lattice spacing must be positive",
    );
  }
  const solver = numerics.signals?.solver ?? {};
  const absolute = solver.absoluteTolerance ?? 1;
  const relative = solver.relativeTolerance ?? 1;
  if (absolute < 0 || relative < 0 || (absolute === 0 && relative === 0)) {
    fail(
      `${path}.numerics.signals.solver`,
      "signal solver tolerances must not be negative, and not both zero",
    );
  }
}

// What an expression may read where it is used.
interface Allowed {
  readonly properties: boolean;
  readonly volumeChange: boolean;
}

const rate: Allowed = { properties: false, volumeChange: true };
const rule: Allowed = { properties: true, volumeChange: false };

function reads(
  expression: Expression | undefined,
  symbols: Symbols,
  allowed: Allowed,
  where: string,
  path: string,
): void {
  if (expression === undefined) {
    return;
  }
  walk(expression, (node) => {
    if (typeof node !== "object") {
      return;
    }
    if ("signal" in node && !symbols.signals.includes(node.signal)) {
      fail(
        path,
        `${where}: it reads signal '${node.signal}', which no device carries`,
      );
    }
    if ("property" in node && !allowed.properties) {
      fail(
        path,
        `${where}: it reads property '${node.property}', and a rate cannot read a cell property`,
      );
    }
    if (
      "cell" in node &&
      node.cell === "VolumeChangeRate" &&
      !allowed.volumeChange
    ) {
      fail(
        path,
        `${where}: it reads the volume change rate, which exists only inside a step's rates`,
      );
    }
  });
}

// Whether media flows through the device from one face to the opposite one.
function flowsAlongAnAxis(spec: ModelSpec, symbols: Symbols): boolean {
  const device = spec.environment?.device ?? { type: "Substrate" };
  if (symbols.signals.length === 0) {
    return false;
  }
  switch (device.type) {
    case "TrapChannel":
    case "BiopixelTrap":
      return true;
    case "Layout":
      return (device.ports ?? []).length === 0;
    case "Chamber":
      return device.yFlowFaces === true;
    case "Substrate":
    case "Dish":
      return false;
  }
}

function mechanics(spec: ModelSpec, path: string): void {
  const held = spec.mechanics ?? {};
  if (held.version === 2) {
    if (held.enabled === false)
      fail(path, "mechanics version 2 requires enabled mechanics");
    if ((held.pairResistance ?? 0) < 0)
      fail(path, "pair resistance must be nonnegative");
    if (
      (held.roofModulus ?? 0) < 0 ||
      (held.roofFriction ?? 0) < 0 ||
      ((held.roofFriction ?? 0) > 0 && !held.roofModulus) ||
      (held.roofFootprint ?? 0.25) <= 0 ||
      (held.roofPoissonRatio ?? 0.5) <= -1 ||
      (held.roofPoissonRatio ?? 0.5) > 0.5
    )
      fail(path, "invalid elastic roof parameters");
  } else if (
    [
      held.pairResistance,
      held.roofModulus,
      held.roofFriction,
      held.roofFootprint,
      held.roofPoissonRatio,
    ].some((value) => value !== undefined)
  ) {
    fail(path, "surface and pair parameters require mechanics version 2");
  }
  if (held.enabled === false) {
    if ((spec.environment?.surface?.adhesion?.strength ?? 0) > 0) {
      fail(
        `${path}.environment.surface.adhesion`,
        "adhesion needs mechanics, which solve the forces its links carry",
      );
    }
    return;
  }
  const contact = spec.numerics?.contact ?? {};
  const at = `${path}.mechanics`;
  const positive = (value: number | undefined) =>
    value === undefined || value > 0;
  if (!positive(held.axialStiffness)) {
    fail(at, "the axial stiffness of a cell must be positive");
  }
  if (!positive(held.contactStiffness) || !positive(held.wallStiffness)) {
    fail(at, "contact and wall stiffness must be positive");
  }
  if (!positive(contact.overlapTolerance)) {
    fail(at, "contact overlap tolerance must be positive");
  }
  if ((contact.candidateMargin ?? 0) < 0) {
    fail(at, "contact candidate margin must not be negative");
  }
  if (!positive(contact.maxOverlapRecovery)) {
    fail(at, "contact overlap recovery must be positive");
  }
  if (!positive(contact.maxGrowthFraction)) {
    fail(at, "contact growth fraction must be positive");
  }
  if (contact.maxIterations === 0) {
    fail(at, "the contact iteration limit must be positive");
  }
  const load = held.load ?? {};
  if ((load.sensitivity ?? 0) < 0) {
    fail(at, "growth load sensitivity must not be negative");
  }
  const free = load.freeLoad ?? 0;
  if (free < 0 || (load.stallLoad ?? 1) <= free) {
    fail(
      at,
      "the growth stall load must exceed a free load that is not negative",
    );
  }
}

/**
 * The rules about a model as a whole: strains, signals, species, and
 * properties that are named are declared, each expression reads what it may
 * where it is used, and a feature is asked of a device that has it.
 *
 * Two rules are not checked here, because only building the device decides
 * them: that every founder lies where the device's signals can be sampled,
 * and that the device's dimensions describe something that can be built.
 */
export function checkModel(spec: ModelSpec, path: string): void {
  const strains = spec.strains ?? [];
  const strainPath = (index: number, member: string) =>
    `${itemPath(`${path}.strains`, index)}.${member}`;
  const said = (index: number, verb: string) =>
    `strain '${(strains[index] as Strain).name}' ${verb}`;

  const names = new Set<string>();
  strains.forEach((strain, index) => {
    if (names.has(strain.name)) {
      fail(strainPath(index, "name"), `strain '${strain.name}' is named twice`);
    }
    names.add(strain.name);
  });
  strains.forEach((strain, index) => {
    (strain.transitions ?? []).forEach((transition, item) => {
      const at = itemPath(strainPath(index, "transitions"), item);
      if (!names.has(transition.target)) {
        fail(
          `${at}.target`,
          `${said(index, "becomes")} '${transition.target}', which is not a strain of the model`,
        );
      }
      for (const neighbor of transition.neighbors ?? []) {
        if (!names.has(neighbor)) {
          fail(
            `${at}.neighbors`,
            `${said(index, "responds to contact with")} '${neighbor}', which is not a strain of the model`,
          );
        }
      }
    });
  });
  const required = spec.extensionsRequired ?? [];
  if (required.length > 0) {
    fail(
      `${path}.extensionsRequired[0]`,
      `the model requires extension '${required[0]}', which this reader does not implement`,
    );
  }
  strains.forEach((strain, index) => {
    const reject = (name: string, member: string) => {
      if (isReservedProperty(name)) {
        fail(
          strainPath(index, member),
          `${said(index, "sets property")} '${name}', which a model may read and never set`,
        );
      }
    };
    for (const { name } of strain.initialProperties ?? []) {
      reject(name, "initialProperties");
    }
    for (const name of (strain.partitions ?? []).flat()) {
      reject(name, "partitions");
    }
    for (const founder of strain.founders ?? []) {
      for (const { name } of founder.properties ?? []) {
        reject(name, "founders");
      }
    }
  });

  const symbols = symbolsOf(spec);
  (spec.references ?? []).forEach((reference, index) => {
    const subject = reference.subject;
    if (subject.type === "Model") {
      return;
    }
    const declared = {
      Strain: [...names],
      Signal: symbols.signals,
      Species: symbols.species,
      Property: symbols.properties,
    }[subject.type];
    if (!declared.includes(subject.name)) {
      fail(
        `${itemPath(`${path}.references`, index)}.subject.name`,
        `a reference names '${subject.name}', which the model does not declare`,
      );
    }
  });

  const device = spec.environment?.device ?? { type: "Substrate" };
  if (
    device.type === "Chamber" &&
    symbols.signals.length > 0 &&
    device.lattice === undefined
  ) {
    fail(path, "a chamber that carries signals needs a lattice");
  }
  if (device.type === "Substrate" && symbols.signals.length > 0) {
    fail(
      path,
      "a substrate has no signal lattice. Use a chamber with a lattice",
    );
  }
  if (device.type === "Layout" && symbols.signals.length > 0) {
    for (const port of device.ports ?? []) {
      for (const { name } of port.media ?? []) {
        if (!symbols.signals.includes(name)) {
          fail(
            path,
            `a layout port carries signal '${name}', which the device does not carry`,
          );
        }
      }
    }
  }

  // Each expression, in the order an engine compiles them.
  for (const species of symbols.species) {
    strains.forEach((strain, index) => {
      const found = (strain.expression ?? []).find(
        ({ name }) => name === species,
      );
      reads(
        found?.value,
        symbols,
        rate,
        said(index, `expresses '${species}'`),
        strainPath(index, "expression"),
      );
    });
  }
  strains.forEach((strain, index) => {
    for (const [member, verb] of [
      ["exchange", "exchanges"],
      ["degradation", "degrades"],
    ] as const) {
      for (const { name } of strain[member] ?? []) {
        if (!symbols.signals.includes(name)) {
          fail(
            strainPath(index, member),
            `${said(index, verb)} signal '${name}', which no device carries`,
          );
        }
      }
    }
  });
  strains.forEach((strain, index) => {
    for (const { name, value } of strain.exchange ?? []) {
      reads(
        value,
        symbols,
        rate,
        said(index, `exchanges '${name}'`),
        strainPath(index, "exchange"),
      );
    }
  });
  strains.forEach((strain, index) => {
    reads(
      strain.growth,
      symbols,
      rule,
      said(index, "grows"),
      strainPath(index, "growth"),
    );
    reads(
      strain.death,
      symbols,
      rule,
      said(index, "dies"),
      strainPath(index, "death"),
    );
    if (strain.divisionLength === undefined) {
      reads(
        strain.divisionCondition,
        symbols,
        rule,
        said(index, "divides"),
        strainPath(index, "divisionCondition"),
      );
    }
  });
  reads(
    spec.environment?.removal,
    symbols,
    rule,
    "the device removes cells",
    `${path}.environment.removal`,
  );
  strains.forEach((strain, index) => {
    for (const transition of strain.transitions ?? []) {
      reads(
        transition.condition,
        symbols,
        rule,
        said(index, `becomes '${transition.target}'`),
        strainPath(index, "transitions"),
      );
    }
  });
  strains.forEach((strain, index) => {
    for (const { name, value } of strain.degradation ?? []) {
      reads(
        value,
        symbols,
        rule,
        said(index, `degrades '${name}'`),
        strainPath(index, "degradation"),
      );
    }
  });
  strains.forEach((strain, index) => {
    for (const { name, value } of strain.assignment ?? []) {
      const at = strainPath(index, "assignment");
      reads(value, symbols, rule, said(index, `reports '${name}'`), at);
      if ((strain.expression ?? []).some((entry) => entry.name === name)) {
        fail(at, said(index, `both expresses and reports '${name}'`));
      }
    }
  });

  mechanics(spec, path);
  if ((spec.environment?.fluid?.density ?? 0) > 0) {
    const device = spec.environment?.device;
    const resolved =
      device?.type === "Layout" &&
      (device.ports ?? []).length > 0 &&
      device.resolvedFlow === true &&
      symbols.signals.length > 0;
    if (!resolved) {
      fail(
        `${path}.environment.fluid.density`,
        "a fluid with density flows with inertia, which needs a layout with ports and resolved flow",
      );
    }
  }
  if ((spec.numerics?.flow?.resolveInterval ?? 0) !== 0) {
    const device = spec.environment?.device;
    const ported =
      device?.type === "Layout" &&
      (device.ports ?? []).length > 0 &&
      symbols.signals.length > 0;
    const along =
      flowsAlongAnAxis(spec, symbols) &&
      (spec.environment?.flowSpeed ?? 0) !== 0;
    if (!ported && !along) {
      fail(
        `${path}.numerics.flow.resolveInterval`,
        "the flow can be re-solved only in a device that media flows through",
      );
    }
    if (spec.mechanics?.enabled === false) {
      fail(
        `${path}.numerics.flow.resolveInterval`,
        "re-solving the flow needs mechanics, which give the force of the fluid on each cell",
      );
    }
  }
}
