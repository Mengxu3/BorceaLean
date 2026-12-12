import Borcea
import Lean.Util.CollectAxioms

/-!
Walk the same kernel dependency graph as #print axioms, with a shared
visited set. Include private declarations and generated auxiliary
declarations from every imported project module.
-/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut mods : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Borcea).isPrefixOf mod then
      mods := mods + 1
      roots := roots ++ data.constNames
      for d in data.constants do
        if let .thmInfo _ := d then thms := thms + 1
  let files ← ("Borcea" : System.FilePath).readDir
  let sources := files.filter (fun p => p.path.extension == some "lean")
  unless mods == sources.size + 1 do
    throwError "Found {mods} modules and {sources.size} component files"
  for p in sources do
    let some base := p.path.fileStem | throwError "Unnamed source"
    let m := Name.str `Borcea base
    unless env.header.moduleNames.contains m do
      throwError "Source file outside the proof closure {m}"
  for n in #[``Borcea.borcea_first_variance, ``Borcea.equality_at_root,
             ``Borcea.borcea_first_variance_explicit, ``Borcea.first_variance_eq_iff_roots,
             ``Borcea.Residual.impossible] do
    unless roots.contains n do throwError "Missing {n}"
  let walk : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, s) := (walk.run env).run {}
  for n in s.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"PASS {mods} modules, {roots.size} declarations, {thms} theorem entries (including auxiliaries)"
  logInfo m!"Axioms in the full dependency graph {s.axioms}"

#print axioms Borcea.borcea_first_variance
#print axioms Borcea.borcea_first_variance_explicit
#print axioms Borcea.equality_at_root
#print axioms Borcea.first_variance_eq_iff_roots
