import Lean

/-! # Detective

Walks the import graph of the compiled libraries (their `.olean` files), from the library roots.
Run from the repository root, after `lake build`. -/

namespace Detective

abbrev Imports :=
  Array Lean.Name

def fs_root :=
  System.mkFilePath [".lake", "build", "lib", "lean"]

def root_module_names : List Lean.Name :=
  [`Base, `Core, `Algebra]

def recognise_name (name : Lean.Name) : Bool :=
  root_module_names.contains name.getRoot

def load_module (name : Lean.Name) : IO Lean.ModuleData := do
  let path := Lean.modToFilePath fs_root name "olean"
  let (mod, _owner) ← Lean.readModuleData path
  pure mod

partial def dfs (name : Lean.Name) (visited : Std.HashMap Lean.Name (Option Imports)) :
    IO (Std.HashMap Lean.Name (Option Imports)) := do
  let rec recurse (xs : List Lean.Import) (visited : Std.HashMap Lean.Name (Option Imports)) :
    IO (Std.HashMap Lean.Name (Option Imports)) :=
    match xs with
    | [] => pure visited
    | .cons imp tail => do
      if visited.contains imp.module then
        recurse tail visited
      else
        let visited ← dfs imp.module visited
        recurse tail visited
  if recognise_name name then
    let mod ← load_module name
    let imports := Array.map (λ imp => imp.module) mod.imports
    recurse mod.imports.toList (visited.insert name (Option.some imports))
  else
    -- this file/module isn't mine. let's mark it so
    let visited := visited.insert name Option.none
    pure visited

def traverse : IO (Std.HashMap Lean.Name (Option Imports)) :=
  root_module_names.foldlM (λ visited root => dfs root visited) ∅

end Detective

def main : IO Unit := do
  let visited ← Detective.traverse
  let modules : Std.HashMap Lean.Name Detective.Imports :=
    Std.HashMap.filterMap
      (λ _key value => value.map (λ imports => imports.filter Detective.recognise_name)) visited
  let sorted : Array Lean.Name := modules.keysArray.qsort (λ a b => a.toString < b.toString)
  -- DOT on stdout: one node per module, an edge `A -> B` when `A` imports `B` (importers on the left)
  IO.println "digraph imports {"
  IO.println "  rankdir=LR;"
  sorted.forM λ name => do
      IO.println s!"  \"{name}\";"
      let imports := (modules.getD name #[]).qsort (λ a b => a.toString < b.toString)
      imports.forM λ imp => IO.println s!"  \"{name}\" -> \"{imp}\";"
  IO.println "}"
  -- the count goes to stderr, so it doesn't end up in the DOT file
  IO.eprintln s!"{modules.size} modules"
