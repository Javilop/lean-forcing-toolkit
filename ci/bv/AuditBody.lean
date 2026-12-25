
open Lean Elab Command

-- Collect the axioms of every declaration of the BV package and fail on anything
-- other than propext, Classical.choice and Quot.sound.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `ForcingToolkit do continue
    if n.isInternal then continue
    count := count + 1
    let axs ← collectAxioms n
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      bad := bad.push s!"{mod}: {n} uses {extra}"
  logInfo m!"audited {count} declarations of ForcingToolkit.BV; {bad.size} violations"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
