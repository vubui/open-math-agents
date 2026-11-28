import Lemmata.FockCircuits.BasisAction
import Lemmata.FockCircuits.Duality
import Lemmata.FockCircuits.SignedKernel
import Lemmata.FockCircuits.FiniteIdentity
import Lemmata.FockCircuits.PartitionAnalysis
import Lemmata.FockCircuits.Families
import FixedPointTheorems.brouwer
import Lean.Util.CollectAxioms

/-! Audit the transitive axioms of imported declarations from the two external packages. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  let mut modules : NameSet := {}
  let moduleNames := env.header.moduleNames
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := moduleNames[idx.toNat]!
    if !(`Lemmata).isPrefixOf mod && !(`FixedPointTheorems).isPrefixOf mod then continue
    modules := modules.insert mod
    let deps ← collectAxioms name
    unless deps.all allowed.contains do throwError "unexpected axioms in {name}: {deps}"
    count := count + 1
    if info.isTheorem then theorems := theorems + 1
  unless modules.size == 42 && theorems == 1754 do
    throwError "expected 42 modules and 1754 theorems, found {modules.size} and {theorems}"
  logInfo m!"Checked {count} imported declarations, including {theorems} theorems, in {modules.size} source modules."
