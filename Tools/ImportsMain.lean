import Lean

def fs_root :=
  System.mkFilePath [".lake", "build", "lib", "lean"]

def dfs (node : Lean.ModuleData) (name : Lean.Name) (visited : Std.HashSet Lean.Name) :
    IO (Std.HashSet Lean.Name) := do
  let rec recurse (xs : List Lean.Import) (visited : Std.HashSet Lean.Name) :
    IO (Std.HashSet Lean.Name) :=
    match xs with
    | [] => pure visited
    | .cons imp tail =>
      if visited.contains imp.module
      then recurse tail visited
      else sorry
  recurse node.imports.toList (visited.insert name)

def traverse (root : Lean.ModuleData) (name : Lean.Name) : IO (Std.HashSet Lean.Name) :=
  dfs root name ∅

def main : IO Unit := do
  let algebra_root := fs_root / "Algebra.olean"
  let (mod, _mod_owner) ← Lean.readModuleData algebra_root
  let visited ← traverse mod (Lean.Name.mkSimple "Algebra")
  IO.println s!"{visited.size} modules"
