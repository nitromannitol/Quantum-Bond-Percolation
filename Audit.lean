import QuantumPercolation
import Lean.Util.CollectAxioms

/-! The axiom audit. Run `lake env lean Audit.lean` after `lake build`.
It visits every declaration of the library `QuantumPercolation`, including private and
generated ones, by module of origin, and reports any axiom other than `propext`,
`Classical.choice` and `Quot.sound`. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut seen : NameSet := {}
  for modName in env.header.moduleNames do
    unless (`QuantumPercolation).isPrefixOf modName do continue
    let some idx := env.getModuleIdx? modName | throwError "No module index for {modName}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      if seen.contains name then
        logInfo m!"Repeated import entry {name} in {modName}"
      else
        seen := seen.insert name
        names := names.push name
  let mut nThm : Nat := 0
  let mut nPublic : Nat := 0
  let mut unexpected : Nat := 0
  for n in names do
    let some ci := env.find? n | throwError "Unresolved declaration {n}"
    let axs ← collectAxioms n
    let extra := axs.filter fun a => !([ ``propext, ``Classical.choice, ``Quot.sound ].contains a)
    if !extra.isEmpty then
      unexpected := unexpected + 1
      logError m!"Unexpected axioms for {n} {extra}"
    if ci.isTheorem then
      nThm := nThm + 1
      unless isPrivateName n || n.isInternal do
        nPublic := nPublic + 1
        logInfo m!"Checked {n} {axs}"
  logInfo m!"Declarations {names.size}, theorem constants {nThm}, public noninternal theorem constants {nPublic}, unexpected dependencies {unexpected}"
