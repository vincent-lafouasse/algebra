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

def experiment_pass (xs : List Lean.Import) (visited : Std.HashSet Lean.Import) :
    IO <| Std.HashSet Lean.Import :=
  let recurse (xs : List Lean.Import) (visited : Std.HashSet Lean.Import) (depth : Nat) :
    IO <| Std.HashSet Lean.Import := match depth with
    | Nat.zero => pure visited
    | Nat.succ n => sorry
  recurse xs visited 1

def main : IO Unit := do
  let root := System.mkFilePath [".lake", "build", "lib", "lean"];
  let algebra_root := root / "Algebra.lean"
  let (mod, _mod_owner) ← Lean.readModuleData algebra_root;
  let imports := mod.imports;
  dump_imports imports.toList;
  let _visited : Std.HashSet Lean.Import := Std.HashSet.ofList imports.toList
  IO.println "Ok"
