module

public import Lean.Data.Json /- Json -/
public import MicroSimulator.Document.Check.Reasons /- Labels, Model -/

/-!
# Reading a model file

`Document.read` takes the JSON of a Model document to the `Model` that it states, so that the check
can be evaluated on a file. Every member that is left out takes the default that `Model` has for it.

The numbers of a file are read exactly as they are written, and not rounded to the precision of the
engine. A member that the format does not have is an error, since a misspelled one would otherwise
be left out without a word. Members that do not say what is modelled, such as titles, references,
and the settings of the solvers, are passed over, and nothing is said of what is wrong in them. The
whole format is checked by `microsimulator validate`.

The format lets a signal not diffuse, or not enter a cell, which a `Model` cannot say. Such a file
is a `Fault.unsound` and not a `Fault.unreadable`: it is a good document of a model that is not well
posed.
-/

@[expose] public section

open Lean (Json)

namespace MicroSimulator.Document

/-- **Why a file gives no model.** -/
inductive Fault where
  /-- the file is no document of the format -/
  | unreadable (place reason : String)
  /-- the document states something that no well-posed model has -/
  | unsound (place reason : String)
  deriving Inhabited

namespace Read

/-- What is read, or why it cannot be. -/
abbrev Result := Except Fault

/-- The file is no document of the format. -/
def unreadable {α : Type} (place reason : String) : Result α := .error (.unreadable place reason)

/-! ### Values -/

/-- A number, as it is written. -/
def rational (place : String) : Json → Result ℚ
  | .num n => .ok (n.mantissa / 10 ^ n.exponent)
  | _ => unreadable place "is not a number"

/-- A positive number. -/
def positive (place : String) (json : Json) : Result Positive := do
  let a ← rational place json
  if h : 0 < a then .ok ⟨a, h⟩ else unreadable place "is not positive"

/-- A number that is not negative. -/
def nonneg (place : String) (json : Json) : Result ℚ≥0 := do
  let a ← rational place json
  if h : 0 ≤ a then .ok ⟨a, h⟩ else unreadable place "is negative"

/-- A whole number. -/
def whole (place : String) (json : Json) : Result ℤ := do
  let a ← rational place json
  if a.den = 1 then .ok a.num else unreadable place "is not a whole number"

/-- A positive whole number. -/
def count (place : String) (json : Json) : Result ℕ+ := do
  let n := (← whole place json).toNat
  if h : 0 < n then .ok ⟨n, h⟩ else unreadable place "is not at least one"

/-- A truth value. -/
def truth (place : String) : Json → Result Bool
  | .bool b => .ok b
  | _ => unreadable place "is neither true nor false"

/-- A piece of text. -/
def text (place : String) : Json → Result String
  | .str s => .ok s
  | _ => unreadable place "is not a string"

/-- One of a few words. -/
def word {α : Type} (words : List (String × α)) (place : String) (json : Json) : Result α := do
  let s ← text place json
  match words.lookup s with
  | some a => .ok a
  | none => unreadable place s!"is not one of {", ".intercalate (words.map (·.1))}"

/-- A list. -/
def list {α : Type} (item : String → Json → Result α) (place : String) : Json → Result (List α)
  | .arr values => values.toList.zipIdx.mapM fun (value, i) => item s!"{place}[{i}]" value
  | _ => unreadable place "is not a list"

/-- As many values as there are axes. -/
def vector {α : Type} {n : ℕ} (item : String → Json → Result α) (place : String) (json : Json) :
    Result (Fin n → α) := do
  let values := (← list item place json).toArray
  if h : values.size = n then .ok fun i => values[i] else
    unreadable place s!"does not have {n} entries"

/-- A direction, which is not zero. -/
def direction (place : String) (json : Json) : Result (Fin 3 → ℚ) := do
  let v ← vector rational place json
  if v = 0 then unreadable place "has no direction" else .ok v

/-! ### Objects -/

/-- **An object of the format**: where it stands, and its members. -/
structure Object where
  /-- where the object stands in the document -/
  place : String
  /-- its members -/
  members : List (String × Json)

/-- An object that has no members but the ones listed. -/
def object (known : List String) (place : String) : Json → Result Object
  | .obj members => do
    let members := members.toList
    match members.find? (!known.contains ·.1) with
    | some (name, _) => unreadable s!"{place}.{name}" "is no member of the format"
    | none => .ok ⟨place, members⟩
  | _ => unreadable place "is not an object"

namespace Object

variable (o : Object) {α : Type}

/-- Where a member stands. -/
def at_ (name : String) : String := s!"{o.place}.{name}"

/-- A member, where there is one. -/
def get? (name : String) (read : String → Json → Result α) : Result (Option α) :=
  (o.members.lookup name).mapM (read (o.at_ name))

/-- A member, or what stands for it where it is left out. -/
def get (name : String) (read : String → Json → Result α) (absent : α) : Result α :=
  return (← o.get? name read).getD absent

/-- A member that cannot be left out. -/
def require (name : String) (read : String → Json → Result α) : Result α := do
  match ← o.get? name read with
  | some a => .ok a
  | none => unreadable (o.at_ name) "is left out"

/-- An object that is a member, with no members itself where it is left out. -/
def inner (name : String) (known : List String) : Result Object :=
  o.get name (object known) ⟨o.at_ name, []⟩

end Object

/-! ### Names -/

/-- The number of a name. -/
def named (sort : String) (names : List String) (place : String) (json : Json) :
    Result (Fin names.length) := do
  let name ← text place json
  match names.finIdxOf? name with
  | some i => .ok i
  | none => unreadable place s!"names the {sort} {name}, which the model does not have"

/-- **A value for each of some names**, from a list of names with their values. -/
def table {α : Type} (sort : String) (names : List String) (item : String → Json → Result α)
    (place : String) (json : Json) : Result (Fin names.length → Option α) := do
  let entries ← list (fun place json => do
    let o ← object ["name", "value"] place json
    return (← o.require "name" (named sort names), ← o.require "value" item)) place json
  if (entries.map (·.1)).Nodup then .ok fun i => entries.lookup i else
    unreadable place "names something twice"

/-- What is called by names in part of a document: the text that stands under `sort`. -/
partial def mentions (sort : String) : Json → List String
  | .arr values => values.toList.flatMap (mentions sort)
  | .obj members => members.toList.flatMap fun
    | (key, .str s) => if key = sort then [s] else []
    | (_, value) => mentions sort value
  | _ => []

/-- The names that a list of names with values gives values to. -/
def entryNames : Json → List String
  | .arr entries => entries.toList.filterMap fun entry =>
    ((entry.getObjVal? "name").bind (·.getStr?)).toOption
  | _ => []

/-- **The names of a document**, each sort in the order in which the document first uses them. -/
structure Names where
  /-- the names of the signals -/
  signals : List String
  /-- the names of the species -/
  species : List String
  /-- the names of the properties -/
  properties : List String
  /-- the names of the strains -/
  strains : List String
  /-- how many reactions a strain has at most -/
  reactions : ℕ

/-- How many names there are. -/
abbrev Names.vocabulary (names : Names) : Vocabulary where
  signals := names.signals.length
  species := names.species.length
  properties := names.properties.length
  strains := names.strains.length
  reactions := names.reactions

/-- What each part is called. -/
def Names.labels (names : Names) : Labels names.vocabulary where
  signal := names.signals.get
  species := names.species.get
  property := names.properties.get
  strain := names.strains.get

/-- Properties that the engine keeps for a cell, and what a rule that reads one reads. -/
def kept : List (String × Terminal) :=
  [("division length", .divisionLength), ("anchor x", .anchor 0), ("anchor y", .anchor 1),
    ("anchor z", .anchor 2)]

/-- **The names that a strain uses** for its species or its properties, member by member in the
order of the format. The members in `lists` are lists of such names with values. -/
def strainNames (sort founders : String) (lists : List String) (strain : Json) : List String :=
  let member (json : Json) (name : String) : Json := (json.getObjVal? name).toOption.getD .null
  let items : Json → List Json
    | .arr values => values.toList
    | _ => []
  let ownNames (name : String) (json : Json) : List String :=
    if lists.contains name then entryNames json else []
  (["initialSpecies", "expression", "assignment", "inheritance", "initialProperties"].flatMap
    fun name => (items (member strain name)).flatMap fun entry =>
      ownNames name (.arr #[entry]) ++ mentions sort entry) ++
  (if sort = "property" then
    (items (member strain "partitions")).flatMap (fun group =>
      (items group).filterMap (·.getStr?.toOption)) ++
    (items (member strain "shares")).filterMap (·.getStr?.toOption) else []) ++
  (items (member strain "reactions")).flatMap (fun reaction =>
    (if sort = "property" then entryNames (member reaction "changes") else []) ++
      mentions sort (member reaction "propensity")) ++
  ["exchange", "degradation", "shedding", "growth", "swimming", "tumbling", "divisionCondition",
    "death", "transitions"].flatMap (fun name => mentions sort (member strain name)) ++
  (items (member strain "founders")).flatMap fun founder => entryNames (member founder founders)

/-- The names of a document, from its strains and its environment. -/
def namesOf (strains : List Json) (environment : Json) : Names :=
  let removal := (environment.getObjVal? "removal").toOption.getD .null
  let media := (environment.getObjVal? "media").toOption.getD .null
  let called (json : Json) (name : String) : List String :=
    ((json.getObjVal? name).bind (·.getStr?)).toOption.toList
  { signals := match media with
      | .arr media => media.toList.flatMap (called · "signal")
      | _ => []
    species := ((strains.flatMap (strainNames "species" "species"
      ["initialSpecies", "expression", "assignment", "inheritance"])) ++
        mentions "species" removal).eraseDups
    properties := ((strains.flatMap (strainNames "property" "properties" ["initialProperties"])) ++
      mentions "property" removal).eraseDups.filter fun name => (kept.lookup name).isNone
    strains := strains.flatMap (called · "name")
    reactions := (strains.map fun strain => match strain.getObjVal? "reactions" with
      | .ok (.arr reactions) => reactions.size
      | _ => 0).foldl max 0 }

/-! ### Rules -/

/-- What a rule may ask of a cell. -/
def terminals : List (String × Terminal) :=
  [("X", .x), ("Y", .y), ("Z", .z), ("Length", .length), ("Radius", .radius),
    ("GrowthRate", .growthRate), ("Type", .strain), ("Volume", .volume),
    ("SurfaceArea", .surfaceArea), ("VolumeChangeRate", .volumeChangeRate)]

/-- The operations on one value. -/
def unaryOps : List (String × UnaryOp) :=
  [("Negate", .negate), ("Exponential", .exponential), ("Logarithm", .logarithm)]

/-- The operations on two values. -/
def binaryOps : List (String × BinaryOp) :=
  [("Add", .add), ("Subtract", .subtract), ("Multiply", .multiply), ("Divide", .divide),
    ("Power", .power), ("Minimum", .minimum), ("Maximum", .maximum), ("Less", .less),
    ("LessEqual", .lessEqual), ("Greater", .greater), ("GreaterEqual", .greaterEqual),
    ("Equal", .equal)]

variable (names : Names)

/-- **A rule.** -/
partial def rule (place : String) : Json → Result (Rule names.vocabulary)
  | .num n => return .constant (← rational place (.num n))
  | .obj members => match members.toList with
    | [("signal", name)] => return .signal (← named "signal" names.signals place name)
    | [("species", name)] => return .species (← named "species" names.species place name)
    | [("property", name)] => do
      match kept.lookup (← text place name) with
      | some terminal => return .cell terminal
      | none => return .property (← named "property" names.properties place name)
    | [("cell", name)] => return .cell (← word terminals place name)
    | [("args", .arr args), ("op", .str op)] => do
      let args ← args.toList.zipIdx.mapM fun (arg, i) => rule s!"{place}.args[{i}]" arg
      match args, unaryOps.lookup op, binaryOps.lookup op with
      | [a], some op, _ => return .unary op a
      | [a, b], _, some op => return .binary op a b
      | [condition, a, b], _, _ =>
        if op = "Select" then return .select condition a b else
          unreadable place s!"has no operation {op} on three values"
      | _, _, _ => unreadable place s!"has no operation {op} on {args.length} values"
    | _ => unreadable place "is no expression"
  | _ => unreadable place "is no expression"

/-- A distribution. -/
def distribution (place : String) (json : Json) : Result Distribution := do
  let bounds := ["type", "minimum", "maximum"]
  let o ← object (bounds ++ ["value", "lower", "upper", "mean", "deviation"]) place json
  let only (members : List String) := object (bounds ++ members) place json
  let spread ← match ← o.require "type" text with
    | "Constant" => do
      let o ← only ["value"]
      pure (Spread.constant (← o.require "value" rational))
    | "Uniform" => do
      let o ← only ["lower", "upper"]
      let lower ← o.require "lower" rational
      let upper ← o.require "upper" rational
      if upper < lower then unreadable place "has an upper end below its lower one"
      pure (.uniform lower upper)
    | "Normal" => do
      let o ← only ["mean", "deviation"]
      pure (.normal (← o.require "mean" rational) (← o.require "deviation" nonneg))
    | other => unreadable place s!"has the type {other}, which the format does not have"
  return { spread, minimum := ← o.get? "minimum" rational, maximum := ← o.get? "maximum" rational }

/-! ### Strains -/

/-- A founder. -/
def founder (place : String) (json : Json) : Result (Founder names.vocabulary) := do
  let absent : Founder names.vocabulary := {}
  let o ← object ["position", "direction", "length", "radius", "fixed", "species", "properties"]
    place json
  return {
    position := ← o.get "position" (vector rational) absent.position
    direction := ← o.get "direction" direction absent.direction
    length := ← o.get "length" nonneg absent.length
    radius := ← o.get? "radius" positive
    fixed := ← o.get "fixed" truth absent.fixed
    species := ← o.get "species" (table "species" names.species nonneg) absent.species
    properties := ← o.get "properties" (table "property" names.properties rational)
      absent.properties }

/-- A reaction. -/
def reaction (place : String) (json : Json) : Result (Reaction names.vocabulary) := do
  let o ← object ["changes", "propensity"] place json
  let changes ← o.require "changes" (table "property" names.properties whole)
  let propensity ← o.require "propensity" (rule names)
  return { changes := fun p => (changes p).getD 0, propensity }

/-- A change of strain. -/
def transition (place : String) (json : Json) : Result (Transition names.vocabulary) := do
  let o ← object ["target", "neighbors", "rate", "reach", "condition"] place json
  let strain := named "strain" names.strains
  let target ← o.require "target" strain
  match ← o.get "neighbors" (list strain) [], ← o.get? "condition" (rule names) with
  | [], some condition => return { target, trigger := .condition condition }
  | [], none => unreadable place "states neither neighbors nor a condition"
  | _, some _ => unreadable place "states both neighbors and a condition"
  | neighbors, none =>
    let rate ← o.get "rate" nonneg 0
    let reach ← o.get "reach" positive ⟨1 / 10, by norm_num⟩
    return { target, trigger := .neighbors neighbors rate reach }

/-- A share of the diffusivity in the medium, which is not zero. -/
def share (place : String) (json : Json) : Result {d : ℚ // 0 < d ∧ d ≤ 1} := do
  let d ← rational place json
  if h : 0 < d ∧ d ≤ 1 then .ok ⟨d, h⟩ else
    if d = 0 then
      .error (.unsound place "is zero, so cells that fill their surroundings stop all diffusion")
    else unreadable place "is not between zero and one"

/-- The members of a strain. -/
def strainMembers : List String :=
  ["name", "radius", "growth", "expression", "exchange", "degradation", "assignment", "reactions",
    "divisionLength", "addsLength", "divisionCondition", "divisionFraction", "jitter",
    "divisionAxis", "inheritance", "partitions", "shares", "anchors", "swimming", "tumbling",
    "tumblesInPlane", "cohesion", "jointStrength", "diffusionInside", "shedding", "death",
    "transitions", "initialSpecies", "initialProperties", "founders"]

/-- **A strain.** -/
def strain (place : String) (json : Json) : Result (Strain names.vocabulary) := do
  let absent : Strain names.vocabulary := {}
  let o ← object strainMembers place json
  let rule := rule names
  let signals {α : Type} := table (α := α) "signal" names.signals
  let species {α : Type} := table (α := α) "species" names.species
  let strains {α : Type} := table (α := α) "strain" names.strains
  let property := named "property" names.properties
  let reactions := (← o.get "reactions" (list (reaction names)) []).toArray
  return {
    radius := ← o.get "radius" positive absent.radius
    growth := ← o.get? "growth" rule
    expression := ← o.get "expression" (species rule) absent.expression
    exchange := ← o.get "exchange" (signals rule) absent.exchange
    degradation := ← o.get "degradation" (signals rule) absent.degradation
    assignment := ← o.get "assignment" (species rule) absent.assignment
    reactions := fun j => reactions[(j : ℕ)]?
    divisionLength := ← o.get? "divisionLength" distribution
    addsLength := ← o.get "addsLength" truth absent.addsLength
    divisionCondition := ← o.get? "divisionCondition" rule
    divisionFraction := ← o.get? "divisionFraction" distribution
    jitter := ← o.get "jitter" (word [("None", .none), ("XY", .xy), ("XYZ", .xyz)]) absent.jitter
    divisionAxis := ← o.get "divisionAxis"
      (word [("Same", .same), ("Across", .across), ("Any", .any)]) absent.divisionAxis
    inheritance := ← o.get "inheritance" (species distribution) absent.inheritance
    partitions := ← o.get "partitions" (list (list property)) absent.partitions
    shares := ← o.get "shares" (list property) absent.shares
    anchors := ← o.get "anchors" truth absent.anchors
    swimming := ← o.get? "swimming" rule
    tumbling := ← o.get? "tumbling" rule
    tumblesInPlane := ← o.get "tumblesInPlane" truth absent.tumblesInPlane
    cohesion := ← o.get "cohesion" (strains positive) absent.cohesion
    jointStrength := ← o.get "jointStrength" nonneg absent.jointStrength
    diffusionInside := ← o.get "diffusionInside" share absent.diffusionInside
    shedding := ← o.get "shedding" (strains rule) absent.shedding
    death := ← o.get? "death" rule
    transitions := ← o.get "transitions" (list (transition names)) absent.transitions
    initialSpecies := ← o.get "initialSpecies" (species distribution) absent.initialSpecies
    initialProperties := ← o.get "initialProperties"
      (table "property" names.properties distribution) absent.initialProperties
    founders := ← o.get "founders" (list (founder names)) absent.founders }

/-! ### The device -/

/-- The value that a schedule starts at, and the values that it lists with their times. -/
def schedule (value : String → Json → Result ℚ) (initial : ℚ) (o : Object) : Result Schedule := do
  let times ← o.get "times" (list rational) []
  let values ← o.get "values" (list value) []
  if times.length ≠ values.length then
    unreadable o.place "does not list one value for each time"
  return { initial, changes := times.zip values, ramp := ← o.get "ramp" truth false }

/-- The faces of a device. -/
def faces : List (String × Side) :=
  [("XLower", ⟨0, false⟩), ("XUpper", ⟨0, true⟩), ("YLower", ⟨1, false⟩), ("YUpper", ⟨1, true⟩),
    ("ZLower", ⟨2, false⟩), ("ZUpper", ⟨2, true⟩)]

/-- A port, whose reservoir is one of those listed. -/
def port (reservoirs : List String) (place : String) (json : Json) :
    Result (Port names.vocabulary) := do
  let o ← object ["side", "low", "high", "speed", "pressure", "schedule", "reservoir", "media"]
    place json
  let speed ← o.get? "speed" rational
  let span ← match ← o.get? "low" rational, ← o.get? "high" rational with
    | some low, some high => pure (some (low, high))
    | none, none => pure none
    | _, _ => unreadable place "states one end of its span and not the other"
  return {
    side := ← o.get "side" (word faces) ⟨1, false⟩
    span
    statesSpeed := speed.isSome
    value := ← schedule rational (speed.getD (← o.get "pressure" rational 0))
      (← o.inner "schedule" ["times", "values", "ramp"])
    media := ← o.get "media" (table "signal" names.signals nonneg) fun _ => none
    reservoir := (← o.get? "reservoir" (named "reservoir" reservoirs)).map (·.val) }

/-- The side of a surface that cells are kept on. -/
def holdsCells (o : Object) : Result Bool :=
  o.get "allowedRegion" (word [("Outside", false), ("Inside", true)]) false

/-- The walls of a chamber. -/
def walls (o : Object) : Result (List Wall) := do
  let one : Positive := ⟨1, one_pos⟩
  let center (o : Object) := o.get "center" (vector rational) 0
  let round := ["center", "radius", "allowedRegion"]
  let planes ← o.get "planes" (list fun place json => do
    let o ← object ["point", "inwardNormal"] place json
    return Wall.plane (← o.get "point" (vector rational) 0)
      (← o.get "inwardNormal" direction ![0, 1, 0])) []
  let spheres ← o.get "spheres" (list fun place json => do
    let o ← object round place json
    return Wall.sphere (← center o) (← o.get "radius" positive one) (← holdsCells o)) []
  let boxes ← o.get "boxes" (list fun place json => do
    let o ← object ["center", "halfExtents", "allowedRegion"] place json
    return Wall.box (← center o) (← o.get "halfExtents" (vector positive) fun _ => one)
      (← holdsCells o)) []
  let cylinders ← o.get "cylinders" (list fun place json => do
    let o ← object ("halfHeight" :: round) place json
    return Wall.cylinder (← center o) (← o.get "radius" positive one)
      (← o.get "halfHeight" positive one) (← holdsCells o)) []
  return planes ++ spheres ++ boxes ++ cylinders

/-- The lattice of a chamber. -/
def lattice (place : String) (json : Json) : Result Lattice := do
  let o ← object ["origin", "shape", "spacing"] place json
  return {
    origin := ← o.get "origin" (vector rational) 0
    shape := ← o.require "shape" (vector count)
    spacing := ← o.get "spacing" (vector positive) fun _ => ⟨1, one_pos⟩ }

/-- **A device.** -/
def device (reservoirs : List String) (place : String) (json : Json) :
    Result (Shape names.vocabulary) := do
  let kind ← match json.getObjVal? "type" with
    | .ok kind => text s!"{place}.type" kind
    | .error _ => unreadable s!"{place}.type" "is left out"
  let ports (o : Object) := o.get "ports" (list (port names reservoirs)) []
  match kind with
  | "Substrate" => do
    let _ ← object ["type"] place json
    return .substrate
  | "Chamber" => do
    let o ← object ["type", "planes", "spheres", "boxes", "cylinders", "lattice",
      "wallsBlockSignals", "ports"] place json
    return .chamber (← walls o) (← o.get? "lattice" lattice)
      (← o.get "wallsBlockSignals" truth false) (← ports o)
  | "Layout" => do
    let o ← object ["type", "boxes", "size", "wallThickness", "ports", "resolvedFlow"] place json
    let boxes ← o.require "boxes" (list fun place json => do
      let o ← object ["low", "high"] place json
      return (← o.require "low" (vector rational), ← o.require "high" (vector rational)))
    return .layout boxes (← o.require "size" (vector positive)) (← o.get "wallThickness" nonneg 10)
      (← ports o) (← o.get "resolvedFlow" truth false)
  | "Dish" => do
    let o ← object ["type", "radius", "height", "center"] place json
    return .dish (← o.get "radius" positive ⟨30, by norm_num⟩)
      (← o.get "height" positive ⟨2, by norm_num⟩) (← o.get "center" (vector rational) 0)
  | other => unreadable s!"{place}.type" s!"is {other}, which the format does not have"

/-! ### The surroundings -/

/-- A signal that the fluid carries. -/
def medium (place : String) (json : Json) : Result Medium := do
  let o ← object ["signal", "diffusion", "inlet", "outlet", "initial"] place json
  let diffusion ← o.get "diffusion" nonneg 0
  let inlet ← o.inner "inlet" ["initial", "times", "values", "ramp"]
  let level (place : String) (json : Json) : Result ℚ := return (← nonneg place json : ℚ≥0)
  if h : 0 < (diffusion : ℚ) then
    return {
      diffusion := ⟨diffusion, h⟩
      inlet := ← schedule level (← inlet.get "initial" level 0) inlet
      outlet := ← o.get "outlet" nonneg 0
      initial := ← o.get "initial" nonneg 0 }
  else .error (.unsound (o.at_ "diffusion") "is zero, so the signal does not spread")

/-- A reservoir. -/
def reservoir (place : String) (json : Json) : Result (Reservoir names.vocabulary) := do
  let o ← object ["name", "volume", "initial", "feedFlow", "feed"] place json
  let levels := table "signal" names.signals nonneg
  let initial ← o.get "initial" levels fun _ => none
  let feed ← o.get "feed" levels fun _ => none
  return {
    volume := ← o.require "volume" positive
    initial := fun k => (initial k).getD 0
    feedFlow := ← o.get "feedFlow" nonneg 0
    feed := fun k => (feed k).getD 0 }

/-- How the poles of cells stick to surfaces. -/
def adhesion (o : Object) : Result Adhesion := do
  let absent : Adhesion := {}
  return {
    strength := ← o.get "strength" nonneg absent.strength
    stiffness := ← o.get "stiffness" positive absent.stiffness
    reach := ← o.get "reach" nonneg absent.reach
    bindingRate := ← o.get "bindingRate" nonneg absent.bindingRate
    unbindingRate := ← o.get "unbindingRate" nonneg absent.unbindingRate
    forceScale := ← o.get "forceScale" nonneg absent.forceScale
    sites := ← o.get "sites" count absent.sites }

/-- **The surroundings of the cells**, where a unit of time lasts `seconds`. The viscosity of a file
is in pascal seconds whatever the unit of time, and that of a `Model` is in the unit of time. So is
the speed from which on the inlet medium alone stands outside a port. -/
def environment (seconds : Positive) (o : Object) : Result (Environment names.vocabulary) := do
  let absent : Environment names.vocabulary := { media := fun _ => { diffusion := ⟨1, one_pos⟩ } }
  let fluid ← o.inner "fluid" ["viscosity"]
  let surface ← o.inner "surface" ["friction", "adhesion"]
  let viscosity ← fluid.get "viscosity" positive ⟨1 / 1000, by norm_num⟩
  let reservoirNames ← o.get "reservoirs" (list fun place json => do
    let o ← object ["name", "volume", "initial", "feedFlow", "feed"] place json
    o.require "name" text) []
  let media := (← o.get "media" (list medium) []).toArray
  if h : media.size = names.signals.length then
    return {
      device := ← o.get "device" (device names reservoirNames) absent.device
      viscosity := ⟨viscosity / seconds, div_pos viscosity.2 seconds.2⟩
      mediaBlend := ⟨seconds / 60, div_pos seconds.2 (by norm_num)⟩
      friction := ← surface.get "friction" nonneg absent.friction
      adhesion := ← adhesion (← surface.inner "adhesion" ["strength", "stiffness", "reach",
        "bindingRate", "unbindingRate", "forceScale", "sites"])
      reservoirs := ← o.get "reservoirs" (list (reservoir names)) []
      media := fun k => media[(k : ℕ)]
      removal := ← o.get? "removal" (rule names) }
  else unreadable (o.at_ "media") "holds a medium with no signal"

/-! ### Mechanics and flow -/

/-- How cells push. -/
def mechanics (o : Object) : Result Mechanics := do
  let absent : Mechanics := {}
  let load ← o.inner "load" ["type", "sensitivity", "freeLoad", "stallLoad"]
  let freeLoad ← load.get "freeLoad" rational 0
  let stallLoad ← load.get "stallLoad" rational 1
  let response ← match ← load.get "type" text "None" with
    | "None" => pure Response.none
    | "Exponential" => pure (.exponential (← load.get "sensitivity" nonneg 0))
    | "Linear" =>
      if h : freeLoad < stallLoad then pure (.linear freeLoad stallLoad h) else
        unreadable load.place "stops growth at a load that is not above the free one"
    | other => unreadable load.place s!"has the type {other}, which the format does not have"
  return {
    enabled := ← o.get "enabled" truth absent.enabled
    contactStiffness := ← o.get "contactStiffness" positive absent.contactStiffness
    wallStiffness := ← o.get "wallStiffness" positive absent.wallStiffness
    axialStiffness := ← o.get "axialStiffness" positive absent.axialStiffness
    load := response }

/-- How the cells act on the flow, which they do where the flow is solved again as they move. -/
def flowFeedback (o numerics : Object) : Result FlowFeedback := do
  let absent : FlowFeedback := {}
  let flow ← numerics.inner "flow" ["resolveInterval", "tolerance", "maxIterations"]
  let fraction ← o.get "maxVolumeFraction" rational absent.maxVolumeFraction
  if h : 0 < fraction ∧ fraction < 1 then
    return {
      enabled := (← flow.get "resolveInterval" whole 0) ≠ 0
      hindrance := ← o.get "hindrance" nonneg absent.hindrance
      maxVolumeFraction := ⟨fraction, h⟩
      averagingRadius := ← o.get "averagingRadius" positive absent.averagingRadius }
  else unreadable (o.at_ "maxVolumeFraction") "is not between zero and one"

/-- How long a unit of time lasts, in seconds. -/
def durations : List (String × Positive) :=
  [("s", ⟨1, one_pos⟩), ("min", ⟨60, by norm_num⟩), ("h", ⟨3600, by norm_num⟩)]

end Read

/-- **A file that has been read**: a model, and what the file calls its parts. -/
structure File where
  /-- the model -/
  model : Model
  /-- the names of its parts -/
  labels : Labels model.names

open Read in
/-- **The model that a document states**, with the names that the document gives its parts. -/
def read (json : Json) : Result File := do
  let o ← object ["apiVersion", "kind", "metadata", "spec", "status"] "$" json
  let _ ← o.require "apiVersion" (word [("microsimulator.org/v1alpha1", ())])
  let _ ← o.require "kind" (word [("Model", ())])
  let spec ← o.inner "spec" ["title", "description", "units", "about", "references", "extensions",
    "extensionsRequired", "strains", "environment", "mechanics", "flowFeedback", "degradation",
    "numerics"]
  if !(← spec.get "extensionsRequired" (list text) []).isEmpty then
    unreadable (spec.at_ "extensionsRequired") "asks for an extension, and this reader has none"
  let strains := (← spec.get "strains" (list fun _ => pure) []).toArray
  let names := namesOf strains.toList ((spec.members.lookup "environment").getD .null)
  let read ← spec.get "strains" (list (strain names)) []
  let numerics ← spec.inner "numerics"
    ["timeStep", "lattice", "signals", "contact", "flow", "degradation"]
  let surroundings ← spec.inner "environment"
    ["device", "fluid", "surface", "reservoirs", "media", "removal"]
  let push ← spec.inner "mechanics"
    ["enabled", "contactStiffness", "wallStiffness", "axialStiffness", "load"]
  let feedback ← spec.inner "flowFeedback"
    ["hindrance", "maxVolumeFraction", "averagingRadius", "couplingTolerance"]
  let units ← spec.inner "units" ["length", "time"]
  let _ ← units.get "length" (word [("um", ())]) ()
  let seconds ← units.get "time" (word durations) ⟨60, by norm_num⟩
  if !names.strains.Nodup then unreadable (spec.at_ "strains") "has two strains of one name"
  if !names.signals.Nodup then
    unreadable (spec.at_ "environment.media") "has two media of one signal"
  if h : read.length = names.strains.length then
    return { labels := names.labels, model := {
      names := names.vocabulary
      strain := fun s => read[(s : ℕ)]
      environment := ← environment names seconds surroundings
      mechanics := ← mechanics push
      flowFeedback := ← flowFeedback feedback numerics
      degradationRadius := ← (← spec.inner "degradation" ["averagingRadius"]).get
        "averagingRadius" positive ⟨4, by norm_num⟩ } }
  else unreadable (spec.at_ "strains") "has a strain with no name"

end MicroSimulator.Document
