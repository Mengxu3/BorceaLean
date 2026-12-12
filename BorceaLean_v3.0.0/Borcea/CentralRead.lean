import Borcea.CentralFast
import Lean.Elab.Term

/-! Read a compact list of integer coordinates into a literal subdivision tree.
The reader constructs data only. Lean's kernel subsequently verifies the tree. -/
namespace Borcea.Central
open Lean Elab

private abbrev ReadData := StateT (List Nat) (Except String)

private def readNumber : ReadData Nat := do
  match ← get with
  | [] => throw "missing coordinate"
  | n::ns => set ns; return n

private def number : ReadData Expr := do return mkRawNatLit (← readNumber)

private def listData (ty : Name) (elem : ReadData Expr) : ReadData Expr := do
  let t := mkConst ty
  let mut a := #[]
  for _ in [:← readNumber] do a := a.push (← elem)
  return a.foldr (fun x xs => mkApp3 (mkConst ``List.cons [.zero]) t x xs)
    (mkApp (mkConst ``List.nil [.zero]) t)

private def epData : ReadData Expr := do
  let n ← readNumber
  let t := mkConst ``Affine.Certified
  if n == 0 then return mkApp (mkConst ``Option.none [.zero]) t
  let e := mkConst (Name.str `Borcea.Affine.Table ("row" ++ toString (n-1)))
  return mkApp2 (mkConst ``Option.some [.zero]) t e

private def ruleData : ReadData Expr := do
  let n ← readNumber
  if n == 0 then return mkConst ``Rule.radial
  if n == 1 then return mkConst ``Rule.zero
  let row := mkConst (Name.str `Borcea.Central ("row" ++ toString ((n-2)/2)))
  return mkApp (mkConst (if n%2 == 0 then ``Rule.ratio else ``Rule.shift)) row

private def stepData : ReadData Expr := do
  return mkApp2 (mkConst ``Step.mk) (← number) (← ruleData)

private def bandData : ReadData Expr := do
  return mkApp7 (mkConst ``Band.mk) (← number) (← number) (← number) (← epData)
    (← ruleData) (← listData ``Step stepData) (← listData ``Step stepData)

private def treeData : Nat → ReadData Expr
  | 0 => throw "tree depth exceeded"
  | n+1 => do
    let k ← readNumber
    let w := mkConst ``Witness
    if k < 3 then
      let op := if k == 0 then ``Tree.a else if k == 1 then ``Tree.r else ``Tree.m
      return mkApp4 (mkConst op) w (← number) (← treeData n) (← treeData n)
    if k == 3 then
      return mkApp2 (mkConst ``Tree.leaf) w (mkApp (mkConst ``Witness.tilt) (← epData))
    return mkApp2 (mkConst ``Tree.leaf) w
      (mkApp (mkConst ``Witness.bands) (← listData ``Band bandData))

elab "centralTree " data:str : term => do
  let ns := data.getString.splitOn " " |>.filterMap String.toNat?
  match treeData 256 ns with
  | .error e => throwError "{e}"
  | .ok (e,[]) => return e
  | .ok (_,_) => throwError "leftover coordinates"
end Borcea.Central
