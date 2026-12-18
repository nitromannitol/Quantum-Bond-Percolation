import Lake
open Lake DSL

package «quantum-percolation» where

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "b617769368d5cd11b5b2b43a16e72ff674da0a06"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

@[default_target]
lean_lib QuantumPercolation where
  globs := #[.andSubmodules `QuantumPercolation]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The comparator pair: a Mathlib-only restatement of the main theorems
(`QuantumPercolationAudit/*/Challenge.lean`) and its solution. Not a default target. -/
lean_lib QuantumPercolationAudit where
  globs := #[.submodules `QuantumPercolationAudit]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
