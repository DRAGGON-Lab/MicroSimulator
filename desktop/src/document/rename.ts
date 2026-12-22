// Renaming what a model names: a strain, a signal, a species, or a property
// is named wherever the model refers to it, and all of those change together.

import type { Expression, documents } from "@microsimulator/model";

import type { ModelResource } from "./document.ts";

export type Kind = "strain" | "signal" | "species" | "property";

type Named = Array<{ name: string }> | undefined;

function renameIn(entries: Named, from: string, to: string): void {
  for (const entry of entries ?? []) {
    if (entry.name === from) {
      entry.name = to;
    }
  }
}

// An expression with one of the names it reads changed.
function renamed(
  expression: Expression,
  key: "signal" | "species" | "property",
  from: string,
  to: string,
): Expression {
  if (typeof expression !== "object") {
    return expression;
  }
  if ("args" in expression) {
    return {
      op: expression.op,
      args: expression.args.map((arg) => renamed(arg, key, from, to)),
    } as Expression;
  }
  const held = expression as Record<string, string>;
  return held[key] === from ? ({ [key]: to } as Expression) : expression;
}

// Changes a name in every expression of a model.
function renameInExpressions(
  spec: documents.ModelSpec,
  key: "signal" | "species" | "property",
  from: string,
  to: string,
): void {
  const change = (expression: Expression | undefined) =>
    expression === undefined ? undefined : renamed(expression, key, from, to);
  for (const strain of spec.strains ?? []) {
    for (const member of [
      "growth",
      "swimming",
      "tumbling",
      "divisionCondition",
      "death",
    ] as const) {
      const next = change(strain[member]);
      if (next !== undefined) {
        strain[member] = next;
      }
    }
    for (const member of [
      "expression",
      "exchange",
      "degradation",
      "assignment",
      "shedding",
    ] as const) {
      for (const entry of strain[member] ?? []) {
        entry.value = renamed(entry.value, key, from, to);
      }
    }
    for (const reaction of strain.reactions ?? []) {
      reaction.propensity = renamed(reaction.propensity, key, from, to);
    }
    for (const transition of strain.transitions ?? []) {
      const next = change(transition.condition);
      if (next !== undefined) {
        transition.condition = next;
      }
    }
  }
  const removal = change(spec.environment?.removal);
  if (removal !== undefined && spec.environment !== undefined) {
    spec.environment.removal = removal;
  }
}

/**
 * Renames a strain, signal, species, or property of a model, in place,
 * wherever the model names it: where it is declared, in every rule that
 * reads it, and in every reference to it.
 */
export function rename(
  model: ModelResource,
  kind: Kind,
  from: string,
  to: string,
): void {
  const spec = model.spec;
  if (spec === undefined || from === to) {
    return;
  }
  const subject = {
    strain: "Strain",
    signal: "Signal",
    species: "Species",
    property: "Property",
  }[kind];
  for (const reference of spec.references ?? []) {
    const about = reference.subject;
    if (
      about.type !== "Model" &&
      about.type === subject &&
      about.name === from
    ) {
      about.name = to;
    }
  }
  const strains = spec.strains ?? [];
  switch (kind) {
    case "strain":
      for (const strain of strains) {
        if (strain.name === from) {
          strain.name = to;
        }
        renameIn(strain.cohesion, from, to);
        renameIn(strain.shedding, from, to);
        for (const transition of strain.transitions ?? []) {
          if (transition.target === from) {
            transition.target = to;
          }
          if (transition.neighbors !== undefined) {
            transition.neighbors = transition.neighbors.map((name) =>
              name === from ? to : name,
            );
          }
        }
      }
      return;
    case "signal": {
      for (const medium of spec.environment?.media ?? []) {
        if (medium.signal === from) {
          medium.signal = to;
        }
      }
      for (const reservoir of spec.environment?.reservoirs ?? []) {
        renameIn(reservoir.initial, from, to);
        renameIn(reservoir.feed, from, to);
      }
      const device = spec.environment?.device;
      if (device?.type === "Layout" || device?.type === "Chamber") {
        for (const port of device.ports ?? []) {
          renameIn(port.media, from, to);
        }
      }
      for (const strain of strains) {
        renameIn(strain.exchange, from, to);
        renameIn(strain.degradation, from, to);
      }
      renameInExpressions(spec, "signal", from, to);
      return;
    }
    case "species":
      for (const strain of strains) {
        for (const member of [
          "expression",
          "assignment",
          "inheritance",
          "initialSpecies",
        ] as const) {
          renameIn(strain[member], from, to);
        }
        for (const founder of strain.founders ?? []) {
          renameIn(founder.species, from, to);
        }
      }
      renameInExpressions(spec, "species", from, to);
      return;
    case "property":
      for (const strain of strains) {
        renameIn(strain.initialProperties, from, to);
        if (strain.partitions !== undefined) {
          strain.partitions = strain.partitions.map((group) =>
            group.map((name) => (name === from ? to : name)),
          );
        }
        if (strain.shares !== undefined) {
          strain.shares = strain.shares.map((name) =>
            name === from ? to : name,
          );
        }
        for (const reaction of strain.reactions ?? []) {
          renameIn(reaction.changes, from, to);
        }
        for (const founder of strain.founders ?? []) {
          renameIn(founder.properties, from, to);
        }
      }
      renameInExpressions(spec, "property", from, to);
  }
}
