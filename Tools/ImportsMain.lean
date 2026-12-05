import Lean

def fs_root := System.mkFilePath [".lake", "build", "lib", "lean"]

def dfs (node : Lean.ModuleData) (visited : Std.HashSet Lean.Name) : IO (Std.HashSet Lean.Name) := do
  sorry

def traverse (root : Lean.ModuleData) : IO (Std.HashSet Lean.Name) :=
  dfs root ∅

def main : IO Unit := do
  let algebra_root := fs_root / "Algebra.lean"
  let (mod, _mod_owner) ← Lean.readModuleData algebra_root;
  let visited ← traverse mod
  IO.println s!"{visited.size} modules"
