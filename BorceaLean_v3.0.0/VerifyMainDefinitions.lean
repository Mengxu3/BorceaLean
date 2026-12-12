import Borcea.MainStatements
import Lean

/-! Check the complete project import graph visible from the public statements. -/
open Lean in
run_cmd do
  let env ← getEnv
  let expected := #[`Borcea.MainDefinitions, `Borcea.MainStatements]
  let actual := env.header.moduleNames.filter (fun m => (`Borcea).isPrefixOf m)
  unless actual.size == 2 && expected.all actual.contains do
    throwError "Unexpected imports in the mathematical interface {actual}"
  for n in #[``Borcea.rootBudget, ``Borcea.rootMean, ``Borcea.sigmaOne, ``Borcea.rootSet,
             ``Borcea.rootDistance, ``Borcea.directedHausdorff, ``Borcea.criticalHausdorff] do
    let some i := env.getModuleIdxFor? n | throwError "Missing definition {n}"
    unless env.header.moduleNames[i.toNat]! == `Borcea.MainDefinitions do
      throwError "Definition outside MainDefinitions {n}"
  logInfo m!"PASS — project imports {actual}"

#print Borcea.FirstVariance
#print Borcea.FirstVarianceExplicit
#print Borcea.EqualityAtRoot
