import Lean

namespace Detective

def fs_root :=
  System.mkFilePath [".lake", "build", "lib", "lean"]

def root_module_names :=
  ["Algebra", "Base"]

def recognise_name (name : Lean.Name) : Bool :=
  root_module_names.contains name.getRoot.toString

def load_module (name : Lean.Name) : IO (Option Lean.ModuleData) := do
  if ¬recognise_name name then
    pure Option.none
  else
    let path := Lean.modToFilePath fs_root name "olean"
    let (mod, _owner) ← Lean.readModuleData path
    pure (Option.some mod)

partial def dfs (name : Lean.Name) (visited : Std.HashSet Lean.Name) : IO (Std.HashSet Lean.Name) :=
  do
  let rec recurse (xs : List Lean.Import) (visited : Std.HashSet Lean.Name) :
    IO (Std.HashSet Lean.Name) :=
    match xs with
    | [] => pure visited
    | .cons imp tail => do
      if visited.contains imp.module then
        recurse tail visited
      else
        let visited' ← dfs imp.module visited
        recurse tail visited'
  let maybe_module ← load_module name
  match maybe_module with
  | Option.some mod =>
    recurse mod.imports.toList (visited.insert name)
  | Option.none =>
    pure visited

def traverse (name : String) (visited : Std.HashSet Lean.Name) : IO (Std.HashSet Lean.Name) :=
  dfs (Lean.Name.mkStr1 name) visited

end Detective

def main : IO Unit := do
  let visited ← Detective.traverse "Base" ∅
  let visited ← Detective.traverse "Algebra" visited
  IO.println s!"{visited.size} modules"
