import Lean

def fs_root :=
  System.mkFilePath [".lake", "build", "lib", "lean"]

def root_module_names :=
  ["`Algebra", "`Base"]

def load_module (name : Lean.Name) : IO (Option Lean.ModuleData) := do
  IO.println s!"trying {name}"
  let root : String := name.getRoot.toString
  if ¬root_module_names.contains root then
    IO.println s!"{root} root denied"
    pure Option.none
  else
    let path := Lean.modToFilePath fs_root name "olean"
    let (mod, _owner) ← Lean.readModuleData path
    IO.println s!"{name} ok"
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

def traverse (name : String) : IO (Std.HashSet Lean.Name) :=
  dfs (Lean.Name.mkStr1 name) ∅

def main : IO Unit := do
  let visited ← traverse "Algebra"
  IO.println s!"{visited.size} modules"
