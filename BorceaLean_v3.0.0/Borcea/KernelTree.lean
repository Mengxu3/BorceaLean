import Borcea.SevenRunCode
import Lean.Elab.Command
import Borcea.FastRun

/-! The elaborator supplies a candidate tree of constructors and numerals.
It does not prove any propositions. -/
namespace Borcea.Seven
open Lean Elab

private def termOfRun (s : String) : Except String Expr := do
  let mut stack : List Expr := []
  for line in (s.splitOn ";").reverse do
    let items := line.splitOn " "
    match items with
    | [tag] =>
      if tag == "O" then stack := mkConst ``Run.omit :: stack
      else
        let x::y::rest := stack | throw "short tree"
        let f ← match tag with
          | "A" => pure ``Run.cutA
          | "R" => pure ``Run.cutL
          | "I" => pure ``Run.cutI
          | _ => throw "unknown split"
        stack := mkApp2 (mkConst f) x y :: rest
    | "L" :: b :: e :: u :: ts =>
      let num (a : String) := mkRawNatLit (a.toNat?.getD 0)
      let node (x h : String) := if h == "-1" then mkApp (mkConst ``Node.unit) (num x)
        else mkApp (mkConst ``Node.plane) (mkConst (.str `Borcea.Seven ("ksup"++h)))
      let E := mkConst ``Borcea.Affine.Certified
      let ep := if e == "-1" then mkApp (mkConst ``Option.none [.zero]) E
        else mkApp2 (mkConst ``Option.some [.zero]) E (mkConst (.str `Borcea.Affine.Table ("row"++e)))
      let a := ts.toArray
      let st := mkConst ``Sample
      let mut terms := mkApp (mkConst ``List.nil [.zero]) st
      for i in [:a.size/3] do
        let j := a.size-3*i-3
        let some w := a[j+2]!.toInt? | throw "invalid weight"
        let bal := mkApp2 (mkConst ``Bal.mk) (mkRawNatLit w.toNat) (mkRawNatLit (-w).toNat)
        let t := mkApp2 (mkConst ``Sample.mk) (node a[j]! a[j+1]!) bal
        terms := mkApp3 (mkConst ``List.cons [.zero]) st t terms
      stack := mkApp4 (mkConst ``Run.leaf) (num b) ep (if u.startsWith "+" then node (u.drop 1) "-1" else node "0" u) terms :: stack
    | _ => throw "malformed leaf"
  let [t] := stack | throw "tree length"
  return t


theorem weightedTree (d : Region) (t : Run) (h : Weighted.runcheck d t = true) : Weighted.Solved d :=
  ⟨t,h⟩

open Lean.Elab.Command in
elab "ruleTree " ident:ident method:ident args:str s:str : command => do
  let vals ← (args.getString.splitOn " ").mapM fun t =>
    match t.toNat? with
    | none => throwError "bad region number"
    | some n => pure (mkRawNatLit n)
  let [a,b,l,r,i,j,m] := vals | throwError "bad region"
  let .ok t := termOfRun s.getString | throwError "invalid run"
  let d := mkApp4 (mkConst ``Region.mk) (mkApp6 (mkConst ``Central.Box.mk) a b l r m m) i j (mkRawNatLit 0)
  let refl := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let ns := `Borcea.Seven ++ method.getId
  let f := `Borcea.Seven.Fast ++ Name.mkSimple ("pass"++method.getId.toString)
  let val := mkApp3 (mkConst f) d t refl
  let tp := mkApp (mkConst (ns ++ `Solved)) d
  let name := (← getCurrNamespace) ++ ident.getId
  liftCoreM <| addDecl (.thmDecl { name := name, levelParams := [], type := tp, value := val })

end Borcea.Seven
