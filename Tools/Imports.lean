import Lean

/-! # The import graph

The first piece of the dependency-graph side quest (`ROADMAP.md`): which module imports which.
Read from a loaded `Environment`, not from the source: `env.allImportedModuleNames` lists every
module (directly or indirectly imported), and `env.header.moduleData`, in the same order, holds
each one's direct `imports`.

Reference: *Metaprogramming in Lean 4* (`Paulino2024metaprogramming` in `references.bib`). -/

open Lean

namespace Tools

/-- Each module of the environment with the modules it imports directly. -/
def importGraph (env : Environment) : Array (Name × Array Name) :=
  sorry

/-- Only the edges between modules of the given libraries (`Base`, `Algebra`): core's modules
and the `Lean` internals stay out. -/
def restrictTo (roots : List Name) (g : Array (Name × Array Name)) : Array (Name × Array Name) :=
  sorry

/-- The graph in Graphviz's DOT language: `"A" -> "B";` for "`A` imports `B`". -/
def toDot (g : Array (Name × Array Name)) : String :=
  sorry

end Tools
