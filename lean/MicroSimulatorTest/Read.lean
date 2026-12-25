import MicroSimulator

/-!
# Files that are read

A document that states every member, none at its default, is read member by member, and each value
is looked for where it belongs. A document that states nothing has the defaults. Files that are no
documents are turned away.
-/

open Lean (Json)
open MicroSimulator MicroSimulator.Document

set_option linter.hashCommand false -- the checks are evaluated with `#guard`

namespace Files

/-- A document that states every member of the format that says what is modelled. -/
def full : String := r#"{
  "apiVersion": "microsimulator.org/v1alpha1", "kind": "Model", "metadata": {"name": "full"},
  "spec": {
    "units": {"time": "h"},
    "strains": [
      {"name": "a", "radius": 0.4, "growth": {"op": "Multiply", "args": [2, {"signal": "S"}]},
       "expression": [{"name": "Y", "value": {"species": "X"}}],
       "exchange": [{"name": "R", "value": 3}], "degradation": [{"name": "S", "value": 4}],
       "assignment": [{"name": "Z", "value": 5}],
       "reactions": [
         {"changes": [{"name": "n", "value": -1}, {"name": "m", "value": 2}], "propensity": 6}],
       "divisionLength": {"type": "Uniform", "lower": 3, "upper": 4, "minimum": 2, "maximum": 5},
       "addsLength": true,
       "divisionFraction": {"type": "Constant", "value": 0.25},
       "jitter": "XYZ", "divisionAxis": "Across",
       "inheritance": [{"name": "X", "value": {"type": "Normal", "mean": 1, "deviation": 0.5}}],
       "partitions": [["p", "q"]], "shares": ["n"], "anchors": true, "swimming": 8, "tumbling": 9,
       "tumblesInPlane": true, "cohesion": [{"name": "b", "value": 10}], "jointStrength": 11,
       "diffusionInside": 0.5, "shedding": [{"name": "b", "value": 12}], "death": 13,
       "transitions": [
         {"target": "b", "condition": {"property": "division length"}},
         {"target": "b", "neighbors": ["a", "b"], "rate": 14, "reach": 0.2}],
       "initialSpecies": [{"name": "X", "value": {"type": "Constant", "value": 15}}],
       "initialProperties": [{"name": "p", "value": {"type": "Constant", "value": 16}}],
       "founders": [
         {"position": [1, 2, 3], "direction": [0, 0, 2], "length": 17, "radius": 0.3,
          "fixed": true, "species": [{"name": "Y", "value": 18}],
          "properties": [{"name": "q", "value": 19}]}]},
      {"name": "b", "divisionCondition": 7, "growth": {"op": "Select", "args": [
        {"op": "Less", "args": [{"property": "anchor y"}, {"cell": "Type"}]}, 1,
        {"op": "Negate", "args": [{"cell": "VolumeChangeRate"}]}]}}],
    "environment": {
      "device": {"type": "Chamber",
        "planes": [{"point": [1, 0, 0], "inwardNormal": [0, 0, 1]}],
        "spheres": [{"center": [2, 0, 0], "radius": 20, "allowedRegion": "Inside"}],
        "boxes": [{"center": [3, 0, 0], "halfExtents": [1, 2, 3]}],
        "cylinders": [{"center": [4, 0, 0], "radius": 21, "halfHeight": 22}],
        "lattice": {"origin": [5, 0, 0], "shape": [6, 7, 8], "spacing": [1, 2, 3]},
        "wallsBlockSignals": true,
        "ports": [
          {"side": "XUpper", "low": 1, "high": 2, "speed": 23,
           "schedule": {"times": [1, 2], "values": [24, 25], "ramp": true},
           "media": [{"name": "S", "value": 26}]},
          {"side": "XLower", "pressure": 27, "reservoir": "tank"}]},
      "fluid": {"viscosity": 0.36},
      "surface": {"friction": 28, "adhesion": {"strength": 29, "stiffness": 30, "reach": 31,
        "bindingRate": 32, "unbindingRate": 33, "forceScale": 34, "sites": 35}},
      "reservoirs": [{"name": "tank", "volume": 36, "initial": [{"name": "R", "value": 37}],
        "feedFlow": 38, "feed": [{"name": "S", "value": 39}]}],
      "media": [
        {"signal": "S", "diffusion": 40, "inlet": {"initial": 41, "times": [3], "values": [42]},
         "outlet": 43, "initial": 44},
        {"signal": "R", "diffusion": 45}],
      "removal": 46},
    "mechanics": {"enabled": false, "contactStiffness": 47, "wallStiffness": 48,
      "axialStiffness": 49, "load": {"type": "Linear", "freeLoad": 50, "stallLoad": 51}},
    "flowFeedback": {"hindrance": 52, "maxVolumeFraction": 0.5, "averagingRadius": 53},
    "degradation": {"averagingRadius": 54},
    "numerics": {"flow": {"resolveInterval": 1}}}}"#

/-- A document with one strain that states what is given, and a founder. -/
def small (members : String) (environment : String := "{}") : String :=
  "{\"apiVersion\": \"microsimulator.org/v1alpha1\", \"kind\": \"Model\", \"metadata\": {}, " ++
    "\"spec\": {\"environment\": " ++ environment ++
    ", \"strains\": [{\"name\": \"cell\", \"founders\": [{}]" ++ members ++ "}]}}"

/-- What is read from the text of a file. -/
def file (text : String) : Option File :=
  (Json.parse text).toOption.bind fun json => (read json).toOption

/-- A property of the model in a file. -/
def states (text : String) (property : Model → Bool) : Bool := (file text).any (property ·.model)

/-- Names of the document, by number. -/
def called {names : Vocabulary} (labels : Labels names) : List (List String) :=
  [List.ofFn labels.signal, List.ofFn labels.species, List.ofFn labels.property,
    List.ofFn labels.strain]

/-- The number that a rule is. -/
def value {names : Vocabulary} : Option (Rule names) → Option ℚ
  | some (.constant a) => some a
  | _ => none

/-- A property of the first strain. -/
def firstStrain (property : (names : Vocabulary) → Strain names → Bool) : Bool :=
  states full fun model => match List.ofFn model.strain with
    | first :: _ => property _ first
    | [] => false

/-- Everything that a function is not empty on, as numbers. -/
def listed {n : ℕ} {α : Type} (f : Fin n → Option α) (number : α → ℚ) : List (Option ℚ) :=
  List.ofFn fun i => (f i).map number

/-- The numbers of a distribution. -/
def numbers (d : Distribution) : List (Option ℚ) :=
  (match d.spread with
    | .constant a => [some 0, some a]
    | .uniform a b => [some 1, some a, some b]
    | .normal a b => [some 2, some a, some b]) ++ [d.minimum, d.maximum]

/-! ### Names, in the order of their first use -/

#guard (file full).map (called ·.labels) =
  some [["S", "R"], ["X", "Y", "Z"], ["p", "q", "n", "m"], ["a", "b"]]

/-! ### A strain -/

#guard firstStrain fun _ s => s.radius.1 = 2 / 5 && s.addsLength && s.anchors && s.tumblesInPlane &&
  s.jitter = .xyz && s.divisionAxis = .across && s.jointStrength = 11 && s.diffusionInside.1 = 1 / 2
#guard firstStrain fun _ s => [s.divisionCondition, s.swimming, s.tumbling, s.death].map value =
  [none, some 8, some 9, some 13]
#guard states full fun model =>
  (List.ofFn fun s => value (model.strain s).divisionCondition) = [none, some 7]
#guard firstStrain fun _ s => match s.growth with
  | some (.binary .multiply (.constant 2) (.signal k)) => k.val = 0
  | _ => false
#guard firstStrain fun _ s => (List.ofFn s.expression).map (·.isSome) = [false, true, false]
#guard firstStrain fun _ s => (List.ofFn s.exchange).map value = [none, some 3]
#guard firstStrain fun _ s => (List.ofFn s.degradation).map value = [some 4, none]
#guard firstStrain fun _ s => (List.ofFn s.assignment).map value = [none, none, some 5]
#guard firstStrain fun _ s => (List.ofFn s.shedding).map value = [none, some 12]
#guard firstStrain fun _ s => listed s.cohesion (·.1) = [none, some 10]
#guard firstStrain fun _ s => (List.ofFn s.reactions).map (·.map fun reaction =>
  (List.ofFn reaction.changes, value (some reaction.propensity))) =
    [some ([0, 0, -1, 2], some 6)]
#guard firstStrain fun _ s => s.divisionLength.map numbers =
  some [some 1, some 3, some 4, some 2, some 5]
#guard firstStrain fun _ s => s.divisionFraction.map numbers =
  some [some 0, some (1 / 4), none, none]
#guard firstStrain fun _ s => (List.ofFn s.inheritance).map (·.map numbers) =
  [some [some 2, some 1, some (1 / 2), none, none], none, none]
#guard firstStrain fun _ s => (List.ofFn s.initialSpecies).map (·.map numbers) =
  [some [some 0, some 15, none, none], none, none]
#guard firstStrain fun _ s => (List.ofFn s.initialProperties).map (·.map numbers) =
  [some [some 0, some 16, none, none], none, none, none]
#guard firstStrain fun _ s => s.partitions.map (·.map (·.val)) = [[0, 1]] &&
  s.shares.map (·.val) = [2]
#guard firstStrain fun _ s => match s.transitions with
  | [⟨one, .condition (.cell .divisionLength)⟩, ⟨two, .neighbors strains rate reach⟩] =>
    one.val = 1 && two.val = 1 && strains.map (·.val) = [0, 1] && rate = 14 && reach.1 = 1 / 5
  | _ => false
#guard firstStrain fun _ s => match s.founders with
  | [f] => List.ofFn f.position = [1, 2, 3] && List.ofFn f.direction = [0, 0, 2] &&
    f.length = 17 && f.radius.map (·.1) = some (3 / 10) && f.fixed &&
    listed f.species (·) = [none, some 18, none] &&
    listed f.properties id = [none, some 19, none, none]
  | _ => false
#guard states full fun model =>
  match ((List.ofFn model.strain).map (·.growth) : List (Option (Rule model.names))) with
  | [_, some (.select (.binary .less (.cell (.anchor axis)) (.cell .strain)) (.constant 1)
      (.unary .negate (.cell .volumeChangeRate)))] => axis = 1
  | _ => false

/-! ### The surroundings -/

/-- A property of the surroundings. -/
def around (property : (names : Vocabulary) → Environment names → Bool) : Bool :=
  states full fun model => property _ model.environment

-- the viscosity is in the unit of time of the model, an hour
#guard around fun _ e => e.viscosity.1 = 1 / 10000 && e.friction = 28 && value e.removal = some 46
#guard around fun _ e => let a := e.adhesion
  [a.strength, ⟨a.stiffness.1, a.stiffness.2.le⟩, a.reach, a.bindingRate, a.unbindingRate,
    a.forceScale, (a.sites : ℕ)] = [29, 30, 31, 32, 33, 34, 35]
#guard around fun _ e => e.reservoirs.map (fun r =>
  (r.volume.1, List.ofFn r.initial, r.feedFlow, List.ofFn r.feed)) = [(36, [0, 37], 38, [39, 0])]
#guard around fun _ e => (List.ofFn e.media).map (fun m =>
  [m.diffusion.1, m.inlet.initial, m.outlet, m.initial]) = [[40, 41, 43, 44], [45, 0, 0, 0]] &&
  (List.ofFn e.media).map (·.inlet.changes) = [[(3, 42)], []]
#guard around fun _ e => match e.device with
  | .chamber [.plane point normal, .sphere sphere R true, .box box half false,
      .cylinder cylinder r h false] (some lattice) true [one, two] =>
    [List.ofFn point, List.ofFn normal, List.ofFn sphere, List.ofFn box, List.ofFn cylinder] =
      [[1, 0, 0], [0, 0, 1], [2, 0, 0], [3, 0, 0], [4, 0, 0]] &&
    R.1 = 20 && (List.ofFn half).map (·.1) = [1, 2, 3] && r.1 = 21 && h.1 = 22 &&
    List.ofFn lattice.origin = [5, 0, 0] && (List.ofFn lattice.shape).map (·.val) = [6, 7, 8] &&
    (List.ofFn lattice.spacing).map (·.1) = [1, 2, 3] &&
    one.side = ⟨0, true⟩ && one.span = some (1, 2) && one.statesSpeed && one.value.initial = 23 &&
    one.value.changes = [(1, 24), (2, 25)] && one.value.ramp && one.reservoir = none &&
    listed one.media (·) = [some 26, none] &&
    two.side = ⟨0, false⟩ && !two.statesSpeed && two.value.initial = 27 && two.reservoir = some 0
  | _ => false

/-! ### Mechanics and flow -/

#guard states full fun model => let m := model.mechanics
  !m.enabled && m.contactStiffness.1 = 47 && m.wallStiffness.1 = 48 && m.axialStiffness.1 = 49 &&
    match m.load with
    | .linear free stall _ => free = 50 && stall = 51
    | _ => false
#guard states full fun model => let f := model.flowFeedback
  f.enabled && f.hindrance = 52 && f.maxVolumeFraction.1 = 1 / 2 && f.averagingRadius.1 = 53 &&
    model.degradationRadius.1 = 54

/-! ### Other devices, and what is left out -/

#guard states (small "") fun model => model.validates &&
  model.environment.viscosity.1 = 1 / 60000 && model.mechanics.enabled &&
  !model.flowFeedback.enabled && model.degradationRadius.1 = 4
#guard states (small "" r#"{"device": {"type": "Dish", "radius": 5, "height": 6,
    "center": [7, 8, 9]}}"#) fun model => match model.environment.device with
  | .dish radius height center => radius.1 = 5 && height.1 = 6 && List.ofFn center = [7, 8, 9]
  | _ => false
#guard states (small "" r#"{"device": {"type": "Layout", "size": [1, 2], "wallThickness": 3,
    "boxes": [{"low": [4, 5, 6], "high": [7, 8, 9]}], "resolvedFlow": true}}"#) fun model =>
  match model.environment.device with
  | .layout [(low, high)] size thickness [] true => List.ofFn low = [4, 5, 6] &&
    List.ofFn high = [7, 8, 9] && (List.ofFn size).map (·.1) = [1, 2] && thickness = 3
  | _ => false

/-! ### Files that are turned away, and why a document is refused -/

/-- The reasons against a file that can be read. -/
def against (text : String) : Option (List String × List String) :=
  (file text).map fun file =>
    (file.model.unsound file.labels, file.model.resolved.uncovered)

#guard (file (small ", \"radus\": 1")).isNone
#guard (file (small ", \"radius\": 0")).isNone
#guard (file (small ", \"growth\": {\"signal\": \"S\"}")).isNone
#guard (file (small ", \"growth\": {\"op\": \"Add\", \"args\": [1]}")).isNone
#guard (file (small "" "{\"media\": [{\"signal\": \"S\"}]}")).isNone
#guard (file (small ", \"diffusionInside\": 0")).isNone
#guard (file (small (", \"divisionLength\": {\"type\": \"Constant\", \"value\": 3}, " ++
  "\"divisionCondition\": 0"))).isNone
#guard against (small ", \"growth\": 1") = some ([], [])
#guard against (small ", \"diffusionInside\": 0.3") = some ([], [])
#guard against (small ", \"jointStrength\": 1") = some ([], [])
#guard against (small ", \"jointStrength\": 1, \"divisionAxis\": \"Any\"") = some
  (["strain cell: jointStrength needs mechanics, a divisionAxis of Same, and no tumbling"], [])
#guard against (small (", \"expression\": [{\"name\": \"X\", \"value\": " ++
    "{\"op\": \"Multiply\", \"args\": [{\"species\": \"X\"}, {\"species\": \"X\"}]}}]")) =
  some (["the species X cannot be shown to stay finite, since it feeds its own increase " ++
    "faster than in proportion to itself"], [])

end Files
