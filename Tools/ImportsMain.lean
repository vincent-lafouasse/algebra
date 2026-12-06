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

partial def dfs (node : Lean.ModuleData) (name : Lean.Name) (visited : Std.HashSet Lean.Name) :
    IO (Std.HashSet Lean.Name) := do
  let rec recurse (xs : List Lean.Import) (visited : Std.HashSet Lean.Name) :
    IO (Std.HashSet Lean.Name) :=
    let accept (imp : Lean.Import) (tail : List Lean.Import) (visited : Std.HashSet Lean.Name) :
      IO (Std.HashSet Lean.Name) := do
      let path := Lean.modToFilePath fs_root imp.module "olean"
      let (mod, _mod_owner) ← Lean.readModuleData path
      let visited ← dfs mod imp.module visited
      recurse tail visited
    match xs with
    | [] => pure visited
    | .cons imp tail =>
      if visited.contains imp.module then recurse tail visited else accept imp tail visited
  recurse node.imports.toList (visited.insert name)

def traverse (root : Lean.ModuleData) (name : Lean.Name) : IO (Std.HashSet Lean.Name) :=
  dfs root name ∅

def main : IO Unit := do
  let root := fs_root / "Algebra.olean"
  let some root_name := root.fileStem | throw (IO.userError "eat shit")
  let (mod, _mod_owner) ← Lean.readModuleData root
  let visited ← traverse mod (Lean.Name.mkSimple root_name)
  IO.println s!"{visited.size} modules"
