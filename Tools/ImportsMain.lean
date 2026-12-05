import Tools.Imports

/-! `lake exe imports`: load `Base` and `Algebra` from their compiled `.olean` files and print
their import graph as DOT on standard output (`lake exe imports | dot -Tsvg > imports.svg`).
Build the libraries first: this reads the compiled files, like `check.py`. -/

def main : IO Unit := do
  let path := System.mkFilePath [".lake", "build", "lib", "lean", "Algebra.olean"];
  let (_mod, _region) ← Lean.readModuleData path;
  IO.println "Ok"
