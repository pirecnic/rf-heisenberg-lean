import Lean.Replay
import Lean.Util.Path

/-! Recheck the logical declarations used by continuous (T.2) against a fresh
kernel environment. Run from the repository root with
`lake env lean --run ReplayT2.lean` after building the project.
The Lean and mathlib modules are the base of the check. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let target := `RFHeisenberg.ContinuousT2
  let theoremName := `RFHeisenberg.continuousT2
  let full ← importModules #[{module := target}] {}
  let modules := full.header.moduleNames
  let external := modules.filter fun name => !(`RFHeisenberg).isPrefixOf name
  let base ← importModules (external.map fun name => {module := name}) {}
  if base.contains theoremName then
    throw (IO.userError "The starting environment already contains the theorem")
  let mut groups : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  for (name, info) in full.constants do
    if let some index := full.getModuleIdxFor? name then
      let owner := modules[index.toNat]!
      if (`RFHeisenberg).isPrefixOf owner && !info.isUnsafe && !info.isPartial then
        if info matches .axiomInfo _ then
          throw (IO.userError s!"Unexpected project axiom {name}")
        groups := groups.insert owner ((groups.getD owner {}).insert name info)
  let mut checked := base
  let mut declarationCount := 0
  let mut moduleCount := 0
  for owner in modules do
    if let some declarations := groups[owner]? then
      -- Retain the checked kernel declarations while giving private auxiliary
      -- names a fresh elaborator scope in each original module.
      checked ← Environment.replay declarations (Environment.ofKernelEnv checked.toKernelEnv)
      declarationCount := declarationCount + declarations.size
      moduleCount := moduleCount + 1
      if moduleCount % 25 == 0 then
        IO.eprintln s!"Checked {moduleCount} modules and {declarationCount} declarations"
  unless (checked.find? theoremName).any (fun info => info matches .thmInfo _) do
    throw (IO.userError s!"The reconstructed environment has no theorem {theoremName}")
  IO.println s!"Lean kernel replay passed for {theoremName}: {moduleCount} modules, {declarationCount} logical declarations."
