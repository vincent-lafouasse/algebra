import Tools.Imports

/-! `lake exe imports`: load `Base` and `Algebra` from their compiled `.olean` files and print
their import graph as DOT on standard output (`lake exe imports | dot -Tsvg > imports.svg`).
Build the libraries first: this reads the compiled files, like `check.py`. -/

def dump_imports (xs : List Lean.Import) : IO Unit := do
  match xs with
  | [] => pure ()
  | .cons x tail =>
    IO.println x.module;
    dump_imports tail

def main : IO Unit := do
  let path := System.mkFilePath [".lake", "build", "lib", "lean", "Algebra.olean"];
  let (mod, _mod_owner) ← Lean.readModuleData path;
  let imports := mod.imports;
  dump_imports imports.toList;
  IO.println "Ok"
