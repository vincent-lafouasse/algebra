import Tools.Imports

/-! `lake exe imports`: load `Base` and `Algebra` from their compiled `.olean` files and print
their import graph as DOT on standard output (`lake exe imports | dot -Tsvg > imports.svg`).
Build the libraries first: this reads the compiled files, like `check.py`. -/

def dump_list {α : Type} [ToString α] (xs : List α) : IO Unit := do
  match xs with
  | [] => pure ()
  | .cons x tail =>
    IO.println x;
    dump_list tail

def dump_imports (xs : List Lean.Import) : IO Unit :=
  let names : List Lean.Name := List.map (λ i : Lean.Import => i.module) xs;
  dump_list names

def dfs (node : Lean.ModuleData) (visited : Std.HashSet Lean.Name) : IO (Std.HashSet Lean.Name) := do
  let imports : List Lean.Import := node.imports.toList;
  -- let recurse () () := λ
  sorry

def traverse (root : Lean.ModuleData) : IO (Std.HashSet Lean.Name) :=
  dfs root ∅

def main : IO Unit := do
  let root := System.mkFilePath [".lake", "build", "lib", "lean"];
  let algebra_root := root / "Algebra.lean"
  let (mod, _mod_owner) ← Lean.readModuleData algebra_root;
  let visited ← traverse mod
  IO.println s!"{visited.size} modules"
