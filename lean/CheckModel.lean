import MicroSimulator.Document.Check.Read

/-!
# Checking model files

`lake exe check_model <file>...` reads Model documents and says what the library knows of each.

* *proved*: the check accepts the document, so its model is well posed
  (`everyValidModelIsWellPosed`).
* *not yet proved*: the document meets every condition of the check, and uses a feature that the
  theorem does not speak of.
* *refused*: the document breaks a condition of the check. Some such models are harmless.
* *unsupported*: the reader cannot represent a feature in the formal model.
* *unreadable*: the file is no Model document.

The command returns 0 where every model is proved, 1 where one is not, and 2 where a file cannot be
read. The engine applies the same conditions, in the same words, where it validates a model.
-/

open Lean MicroSimulator

/-- What the library knows of a model file: the code to return, the verdict, and the reasons. -/
def verdict (text : String) : UInt32 × String × List String :=
  match Json.parse text with
  | .error reason => (2, "unreadable", [reason])
  | .ok json => match Document.read json with
    | .error (.unsupported place) => (1, "unsupported", [place])
    | .error (.invalid place reason) => (2, "unreadable", [s!"{place} {reason}"])
    | .ok file =>
      let unsound := file.model.unsound file.labels
      let uncovered := file.model.resolved.uncovered.map (s!"not covered: {·}")
      match unsound, uncovered with
      | [], [] => (0, "proved", [])
      | [], _ => (1, "not yet proved", uncovered)
      | _, _ => (1, "refused", unsound ++ uncovered)

def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: lake exe check_model <file>..."
    return 2
  let mut worst := 0
  for file in files do
    let (code, answer, reasons) := verdict (← IO.FS.readFile file)
    IO.println s!"{(System.FilePath.mk file).fileName.getD file}: {answer}"
    for reason in reasons do
      IO.println s!"  {reason}"
    worst := max worst code
  return worst
