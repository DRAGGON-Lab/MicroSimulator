// The signals, species, and properties of a model, in the order the
// specification numbers them.

import type { Expression, ModelSpec } from "./generated/documents.ts";

export interface Symbols {
  signals: string[];
  species: string[];
  properties: string[];
}

const divisionLengthProperty = "division length";
const anchorProperties = ["anchor x", "anchor y", "anchor z"] as const;

function add(names: string[], name: string): void {
  if (!names.includes(name)) {
    names.push(name);
  }
}

// Calls `visit` with an expression and then with each of its operands, depth
// first and in order.
function walk(expression: Expression, visit: (node: Expression) => void): void {
  visit(expression);
  if (typeof expression === "object" && "args" in expression) {
    for (const operand of expression.args) {
      walk(operand, visit);
    }
  }
}

function collect(expression: Expression | undefined, symbols: Symbols): void {
  if (expression === undefined) {
    return;
  }
  walk(expression, (node) => {
    if (typeof node !== "object") {
      return;
    }
    if ("species" in node) {
      add(symbols.species, node.species);
    } else if ("property" in node) {
      add(symbols.properties, node.property);
    }
  });
}

/**
 * The channels of a model: its signals, species, and properties, each in the
 * order the specification numbers them. A checkpoint stores levels by that
 * number, and a viewer names channels by it.
 */
export function symbolsOf(spec: ModelSpec): Symbols {
  const symbols: Symbols = { signals: [], species: [], properties: [] };
  const strains = spec.strains ?? [];
  for (const medium of spec.environment?.media ?? []) {
    add(symbols.signals, medium.signal);
  }
  if (strains.some((strain) => strain.divisionLength !== undefined)) {
    symbols.properties.push(divisionLengthProperty);
  }
  if (strains.some((strain) => strain.anchors === true)) {
    symbols.properties.push(...anchorProperties);
  }
  for (const strain of strains) {
    for (const { name } of strain.initialSpecies ?? []) {
      add(symbols.species, name);
    }
    for (const list of [strain.expression ?? [], strain.assignment ?? []]) {
      for (const { name, value } of list) {
        add(symbols.species, name);
        collect(value, symbols);
      }
    }
    for (const { name } of strain.inheritance ?? []) {
      add(symbols.species, name);
    }
    for (const { name } of strain.initialProperties ?? []) {
      add(symbols.properties, name);
    }
    for (const name of (strain.partitions ?? []).flat()) {
      add(symbols.properties, name);
    }
    for (const name of strain.shares ?? []) {
      add(symbols.properties, name);
    }
    for (const { changes, propensity } of strain.reactions ?? []) {
      for (const { name } of changes) {
        add(symbols.properties, name);
      }
      collect(propensity, symbols);
    }
    for (const list of [strain.exchange ?? [], strain.degradation ?? []]) {
      for (const { value } of list) {
        collect(value, symbols);
      }
    }
    for (const { value } of strain.shedding ?? []) {
      collect(value, symbols);
    }
    collect(strain.growth, symbols);
    collect(strain.swimming, symbols);
    collect(strain.tumbling, symbols);
    collect(strain.divisionCondition, symbols);
    collect(strain.death, symbols);
    for (const transition of strain.transitions ?? []) {
      collect(transition.condition, symbols);
    }
    for (const founder of strain.founders ?? []) {
      for (const { name } of founder.species ?? []) {
        add(symbols.species, name);
      }
      for (const { name } of founder.properties ?? []) {
        add(symbols.properties, name);
      }
    }
  }
  collect(spec.environment?.removal, symbols);
  return symbols;
}
