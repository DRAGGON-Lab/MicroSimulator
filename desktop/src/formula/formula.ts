// Formulas: the rules of a model as a person writes them, and the expression
// trees a document holds them as.
//
//   formula   = or
//   or        = and { "or" and }
//   and       = not { "and" not }
//   not       = "not" not | compare
//   compare   = sum [ ( "<" | "<=" | ">" | ">=" | "==" | "!=" ) sum ]
//   sum       = product { ( "+" | "-" ) product }
//   product   = unary { ( "*" | "/" ) unary }
//   unary     = "-" unary | power
//   power     = primary [ "^" unary ]
//   primary   = number | name | "cell" "." terminal | call | "(" formula ")"
//   call      = function "(" formula { "," formula } ")"
//             | ( "signal" | "species" | "property" ) "(" name ")"
//   name      = identifier | '"' any text '"'
//
// A bare name is the signal, species, or property of that name in the model.
// `signal(...)`, `species(...)`, and `property(...)` say which outright, and
// are how a name the model does not yet hold is first written.

import type { Expression, Symbols } from "@microsimulator/model";

import { numberText } from "@microsimulator/ui";

// A formula that is not one, and where in its text.
export class FormulaError extends Error {
  // The offsets of the text at fault: its start, and one past its end.
  readonly from: number;
  readonly to: number;

  constructor(message: string, from: number, to: number) {
    super(message);
    this.name = "FormulaError";
    this.from = from;
    this.to = to;
  }
}

type Cell = Extract<Expression, { cell: string }>["cell"];
type Binary = Extract<Expression, { args: [Expression, Expression] }>["op"];
type Kind = "signal" | "species" | "property";

const terminals: Record<string, Cell> = {
  x: "X",
  y: "Y",
  z: "Z",
  length: "Length",
  radius: "Radius",
  growthRate: "GrowthRate",
  type: "Type",
  volume: "Volume",
  surfaceArea: "SurfaceArea",
  volumeChangeRate: "VolumeChangeRate",
};
const terminalNames = Object.fromEntries(
  Object.entries(terminals).map(([written, held]) => [held, written]),
) as Record<Cell, string>;

const functions: Record<string, { arity: number; op: string }> = {
  max: { arity: 2, op: "Maximum" },
  min: { arity: 2, op: "Minimum" },
  pow: { arity: 2, op: "Power" },
  exp: { arity: 1, op: "Exponential" },
  log: { arity: 1, op: "Logarithm" },
  abs: { arity: 1, op: "abs" },
  select: { arity: 3, op: "Select" },
};
const kinds: readonly Kind[] = ["signal", "species", "property"];
const words = new Set([
  "and",
  "or",
  "not",
  "cell",
  ...kinds,
  ...Object.keys(functions),
]);

const select = (
  condition: Expression,
  whenTrue: Expression,
  whenFalse: Expression,
): Expression => ({ op: "Select", args: [condition, whenTrue, whenFalse] });
const binary = (
  op: Binary,
  first: Expression,
  second: Expression,
): Expression => ({
  op,
  args: [first, second],
});

interface Token {
  type: "number" | "name" | "text" | "symbol" | "end";
  text: string;
  from: number;
  to: number;
}

const pattern =
  /\s*(?:(\d+\.?\d*(?:[eE][+-]?\d+)?|\.\d+(?:[eE][+-]?\d+)?)|([A-Za-z_][A-Za-z0-9_]*)|"([^"]*)"|(<=|>=|==|!=|[-+*/^<>(),.]))/y;

function tokens(text: string): Token[] {
  const found: Token[] = [];
  let at = 0;
  while (at < text.length) {
    if (/^\s*$/.test(text.slice(at))) {
      break;
    }
    pattern.lastIndex = at;
    const match = pattern.exec(text);
    if (match === null) {
      const from =
        at + (text.slice(at).length - text.slice(at).trimStart().length);
      throw new FormulaError(
        `'${text.charAt(from)}' has no meaning in a formula`,
        from,
        from + 1,
      );
    }
    const to = pattern.lastIndex;
    const [whole, number, name, quoted, symbol] = match;
    const from = to - whole.trimStart().length;
    if (number !== undefined) {
      found.push({ type: "number", text: number, from, to });
    } else if (name !== undefined) {
      found.push({ type: "name", text: name, from, to });
    } else if (quoted !== undefined) {
      found.push({ type: "text", text: quoted, from, to });
    } else {
      found.push({ type: "symbol", text: symbol as string, from, to });
    }
    at = to;
  }
  found.push({ type: "end", text: "", from: text.length, to: text.length });
  return found;
}

class Parser {
  readonly #tokens: Token[];
  readonly #symbols: Symbols;
  #at = 0;

  constructor(text: string, symbols: Symbols) {
    this.#tokens = tokens(text);
    this.#symbols = symbols;
  }

  formula(): Expression {
    if (this.#peek().type === "end") {
      throw new FormulaError("A formula is not empty", 0, 0);
    }
    const expression = this.#or();
    const rest = this.#peek();
    if (rest.type !== "end") {
      throw new FormulaError(
        `'${rest.text}' is not expected here`,
        rest.from,
        rest.to,
      );
    }
    return expression;
  }

  #peek(): Token {
    return this.#tokens[this.#at] as Token;
  }

  #next(): Token {
    const token = this.#peek();
    this.#at += 1;
    return token;
  }

  #is(type: Token["type"], text: string): boolean {
    const token = this.#peek();
    return token.type === type && token.text === text;
  }

  #take(type: Token["type"], text: string): boolean {
    if (this.#is(type, text)) {
      this.#at += 1;
      return true;
    }
    return false;
  }

  #expect(text: string): void {
    const token = this.#peek();
    if (!this.#take("symbol", text)) {
      throw new FormulaError(
        token.type === "end"
          ? `'${text}' is missing at the end`
          : `'${text}' is expected before '${token.text}'`,
        token.from,
        token.to,
      );
    }
  }

  #or(): Expression {
    let left = this.#and();
    while (this.#take("name", "or")) {
      left = select(left, 1, select(this.#and(), 1, 0));
    }
    return left;
  }

  #and(): Expression {
    let left = this.#not();
    while (this.#take("name", "and")) {
      left = select(left, select(this.#not(), 1, 0), 0);
    }
    return left;
  }

  #not(): Expression {
    if (this.#take("name", "not")) {
      return select(this.#not(), 0, 1);
    }
    return this.#compare();
  }

  #compare(): Expression {
    const left = this.#sum();
    const comparisons: Record<string, Binary> = {
      "<": "Less",
      "<=": "LessEqual",
      ">": "Greater",
      ">=": "GreaterEqual",
      "==": "Equal",
    };
    const token = this.#peek();
    if (token.type !== "symbol") {
      return left;
    }
    if (token.text === "!=") {
      this.#at += 1;
      return select(binary("Equal", left, this.#sum()), 0, 1);
    }
    const op = comparisons[token.text];
    if (op === undefined) {
      return left;
    }
    this.#at += 1;
    return binary(op, left, this.#sum());
  }

  #sum(): Expression {
    let left = this.#product();
    for (;;) {
      if (this.#take("symbol", "+")) {
        left = binary("Add", left, this.#product());
      } else if (this.#take("symbol", "-")) {
        left = binary("Subtract", left, this.#product());
      } else {
        return left;
      }
    }
  }

  #product(): Expression {
    let left = this.#unary();
    for (;;) {
      if (this.#take("symbol", "*")) {
        left = binary("Multiply", left, this.#unary());
      } else if (this.#take("symbol", "/")) {
        left = binary("Divide", left, this.#unary());
      } else {
        return left;
      }
    }
  }

  #unary(): Expression {
    if (this.#take("symbol", "-")) {
      // A minus before a number is the number's own sign.
      const token = this.#peek();
      if (token.type === "number") {
        const next = this.#tokens[this.#at + 1] as Token;
        if (!(next.type === "symbol" && next.text === "^")) {
          this.#at += 1;
          return -Number(token.text);
        }
      }
      return { op: "Negate", args: [this.#unary()] };
    }
    return this.#power();
  }

  #power(): Expression {
    const base = this.#primary();
    if (this.#take("symbol", "^")) {
      return binary("Power", base, this.#unary());
    }
    return base;
  }

  #name(): { name: string; token: Token } {
    const token = this.#next();
    if (token.type !== "name" && token.type !== "text") {
      throw new FormulaError("A name is expected here", token.from, token.to);
    }
    if (token.text === "") {
      throw new FormulaError("A name is not empty", token.from, token.to);
    }
    return { name: token.text, token };
  }

  #resolve(name: string, token: Token): Expression {
    const found = kinds.filter((kind) =>
      this.#symbols[
        kind === "signal"
          ? "signals"
          : kind === "species"
            ? "species"
            : "properties"
      ].includes(name),
    );
    if (found.length === 1) {
      return { [found[0] as Kind]: name } as Expression;
    }
    const written = /^[A-Za-z_][A-Za-z0-9_]*$/.test(name) ? name : `"${name}"`;
    throw new FormulaError(
      found.length === 0
        ? `'${name}' is no signal, species, or property of this model. Write species(${written}) or property(${written}) to begin one.`
        : `'${name}' is both a ${found.join(" and a ")}. Write ${found[0]}(${written}) to say which.`,
      token.from,
      token.to,
    );
  }

  #primary(): Expression {
    const token = this.#next();
    if (token.type === "number") {
      return Number(token.text);
    }
    if (token.type === "text") {
      return this.#resolve(token.text, token);
    }
    if (token.type === "symbol" && token.text === "(") {
      const inner = this.#or();
      this.#expect(")");
      return inner;
    }
    if (token.type !== "name") {
      throw new FormulaError(
        token.type === "end"
          ? "The formula ends where a value is expected"
          : `'${token.text}' is not expected here`,
        token.from,
        token.to,
      );
    }
    if (token.text === "cell") {
      this.#expect(".");
      const { name, token: at } = this.#name();
      const terminal = terminals[name];
      if (terminal === undefined) {
        throw new FormulaError(
          `A cell has no '${name}'. It has ${Object.keys(terminals).join(", ")}.`,
          at.from,
          at.to,
        );
      }
      return { cell: terminal };
    }
    if (kinds.includes(token.text as Kind) && this.#is("symbol", "(")) {
      this.#expect("(");
      const { name } = this.#name();
      this.#expect(")");
      return { [token.text]: name } as Expression;
    }
    const called = functions[token.text];
    if (called !== undefined && this.#is("symbol", "(")) {
      this.#expect("(");
      const args = [this.#or()];
      while (this.#take("symbol", ",")) {
        args.push(this.#or());
      }
      const close = this.#peek();
      this.#expect(")");
      if (args.length !== called.arity) {
        throw new FormulaError(
          `${token.text} takes ${called.arity === 1 ? "one value" : `${called.arity} values`}, and here has ${args.length}`,
          token.from,
          close.to,
        );
      }
      if (called.op === "abs") {
        const [value] = args as [Expression];
        return binary("Maximum", value, { op: "Negate", args: [value] });
      }
      return { op: called.op, args } as Expression;
    }
    if (token.text === "and" || token.text === "or" || token.text === "not") {
      throw new FormulaError(
        `'${token.text}' is not expected here`,
        token.from,
        token.to,
      );
    }
    return this.#resolve(token.text, token);
  }
}

/**
 * The expression a formula states, for a model with these signals, species,
 * and properties. Throws a `FormulaError` that says what is wrong and where.
 */
export function parseFormula(text: string, symbols: Symbols): Expression {
  return new Parser(text, symbols).formula();
}

// How tightly each form binds: a form inside one that binds tighter is
// written in parentheses.
const levels = {
  or: 1,
  and: 2,
  not: 3,
  compare: 4,
  sum: 5,
  product: 6,
  unary: 7,
  power: 8,
  primary: 9,
} as const;

const infix: Partial<Record<string, { level: number; sign: string }>> = {
  Add: { level: levels.sum, sign: "+" },
  Subtract: { level: levels.sum, sign: "-" },
  Multiply: { level: levels.product, sign: "*" },
  Divide: { level: levels.product, sign: "/" },
  Less: { level: levels.compare, sign: "<" },
  LessEqual: { level: levels.compare, sign: "<=" },
  Greater: { level: levels.compare, sign: ">" },
  GreaterEqual: { level: levels.compare, sign: ">=" },
  Equal: { level: levels.compare, sign: "==" },
};
const called: Partial<Record<string, string>> = {
  Maximum: "max",
  Minimum: "min",
  Exponential: "exp",
  Logarithm: "log",
};

function same(first: Expression, second: Expression): boolean {
  return JSON.stringify(first) === JSON.stringify(second);
}

interface Written {
  text: string;
  level: number;
}

class Printer {
  readonly #symbols: Symbols;

  constructor(symbols: Symbols) {
    this.#symbols = symbols;
  }

  // The text of an expression where a form of at least `level` is expected.
  at(expression: Expression, level: number): string {
    const written = this.#write(expression);
    return written.level < level ? `(${written.text})` : written.text;
  }

  #named(kind: Kind, name: string): Written {
    const plain = /^[A-Za-z_][A-Za-z0-9_]*$/.test(name) && !words.has(name);
    const held = kinds.filter((other) =>
      this.#symbols[
        other === "signal"
          ? "signals"
          : other === "species"
            ? "species"
            : "properties"
      ].includes(name),
    );
    const bare = held.length === 1 && held[0] === kind;
    const text = bare
      ? plain
        ? name
        : `"${name}"`
      : `${kind}(${plain ? name : `"${name}"`})`;
    return { text, level: levels.primary };
  }

  #write(expression: Expression): Written {
    if (typeof expression === "number") {
      return {
        text: numberText(expression),
        level:
          expression < 0 || Object.is(expression, -0)
            ? levels.unary
            : levels.primary,
      };
    }
    if ("signal" in expression) {
      return this.#named("signal", expression.signal);
    }
    if ("species" in expression) {
      return this.#named("species", expression.species);
    }
    if ("property" in expression) {
      return this.#named("property", expression.property);
    }
    if ("cell" in expression) {
      return {
        text: `cell.${terminalNames[expression.cell]}`,
        level: levels.primary,
      };
    }
    const { op, args } = expression;
    if (op === "Select") {
      return this.#select(args);
    }
    if (op === "Negate") {
      // A minus before a number is read as the number's sign, so a negated
      // number keeps its parentheses.
      if (typeof args[0] === "number") {
        return {
          text: `-(${numberText(args[0])})`,
          level: levels.unary,
        };
      }
      return {
        text: `-${this.at(args[0], levels.unary)}`,
        level: levels.unary,
      };
    }
    if (op === "Power") {
      // A base that begins with a minus is written in parentheses, and the
      // exponent takes whatever follows it.
      return {
        text: `${this.at(args[0], levels.primary)} ^ ${this.at(args[1], levels.unary)}`,
        level: levels.power,
      };
    }
    if (op === "Maximum") {
      const [value, negated] = args;
      if (
        typeof negated === "object" &&
        "op" in negated &&
        negated.op === "Negate" &&
        same(negated.args[0], value)
      ) {
        return { text: `abs(${this.at(value, 0)})`, level: levels.primary };
      }
    }
    const sign = infix[op];
    if (sign !== undefined) {
      const [left, right] = args as [Expression, Expression];
      // Sums and products group from the left; a comparison takes no
      // comparison on either side.
      const leftLevel =
        sign.level === levels.compare ? sign.level + 1 : sign.level;
      return {
        text: `${this.at(left, leftLevel)} ${sign.sign} ${this.at(right, sign.level + 1)}`,
        level: sign.level,
      };
    }
    const name = called[op] ?? op;
    return {
      text: `${name}(${args.map((arg) => this.at(arg, 0)).join(", ")})`,
      level: levels.primary,
    };
  }

  #select(args: [Expression, Expression, Expression]): Written {
    const [condition, whenTrue, whenFalse] = args;
    const flag = (value: Expression): Expression | null =>
      typeof value === "object" &&
      "op" in value &&
      value.op === "Select" &&
      value.args[1] === 1 &&
      value.args[2] === 0
        ? value.args[0]
        : null;
    if (whenTrue === 0 && whenFalse === 1) {
      if (
        typeof condition === "object" &&
        "op" in condition &&
        condition.op === "Equal"
      ) {
        return {
          text: `${this.at(condition.args[0], levels.sum)} != ${this.at(condition.args[1], levels.sum)}`,
          level: levels.compare,
        };
      }
      return {
        text: `not ${this.at(condition, levels.not)}`,
        level: levels.not,
      };
    }
    const both = whenFalse === 0 ? flag(whenTrue) : null;
    if (both !== null) {
      return {
        text: `${this.at(condition, levels.and)} and ${this.at(both, levels.not)}`,
        level: levels.and,
      };
    }
    const either = whenTrue === 1 ? flag(whenFalse) : null;
    if (either !== null) {
      return {
        text: `${this.at(condition, levels.or)} or ${this.at(either, levels.and)}`,
        level: levels.or,
      };
    }
    return {
      text: `select(${args.map((arg) => this.at(arg, 0)).join(", ")})`,
      level: levels.primary,
    };
  }
}

/**
 * An expression as a formula, which `parseFormula` reads back as the same
 * expression for the same model.
 */
export function printFormula(expression: Expression, symbols: Symbols): string {
  return new Printer(symbols).at(expression, 0);
}

// What a formula reads: the names of its signals, species, and properties.
export function readsOf(expression: Expression): Symbols {
  const reads: Symbols = { signals: [], species: [], properties: [] };
  const visit = (node: Expression): void => {
    if (typeof node !== "object") {
      return;
    }
    if ("signal" in node) {
      reads.signals.includes(node.signal) || reads.signals.push(node.signal);
    } else if ("species" in node) {
      reads.species.includes(node.species) || reads.species.push(node.species);
    } else if ("property" in node) {
      reads.properties.includes(node.property) ||
        reads.properties.push(node.property);
    } else if ("args" in node) {
      node.args.forEach(visit);
    }
  };
  visit(expression);
  return reads;
}
