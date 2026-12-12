import Borcea.Consequences
import Lean.Util.CollectAxioms

/-! Verify the exact public theorem types and their transitive axiom dependencies. -/
#print Borcea.FirstVariance
#print Borcea.FirstVarianceExplicit
#print Borcea.EqualityAtRoot

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let pairs := [(``Borcea.borcea_first_variance, ``Borcea.FirstVariance),
    (``Borcea.borcea_first_variance_explicit, ``Borcea.FirstVarianceExplicit),
    (``Borcea.equality_at_root, ``Borcea.EqualityAtRoot)]
  let mut roots := #[]
  for (thm, statement) in pairs do
    let some ci := env.find? thm | throwError "Missing theorem {thm}"
    unless ci.isTheorem && ci.type == mkConst statement do
      throwError "Unexpected type for {thm}"
    roots := roots.push thm
    logInfo m!"PASS — {thm} proves {statement}"
  let (_, st) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected assumption {ax}"
  logInfo m!"Transitive axioms {st.axioms}"

#check Borcea.first_variance_explicit
#check Borcea.first_variance_eq_iff_roots
