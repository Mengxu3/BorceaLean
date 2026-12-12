import Borcea.CentralPlaneCheck
import Lean.Elab.Command

/-! Generate named supports without repeated numeral elaboration. Each
definition carries the proof by reflexivity. The Lean kernel must reduce
the actual plane check to true when it accepts the declaration. -/
namespace Borcea.Seven
open Central

def checkedSupport (p : Plane) (cells : List Nat) (h : p.check cells = true) : Support :=
  ⟨p, ⟨cells,h⟩⟩

open Lean Elab Command in
elab "supportRow " ident:ident payload:str : command => do
  let row ← payload.getString.splitOn " " |>.mapM fun s =>
    match s.toNat? with
    | some n => pure n
    | none => throwError "expected a natural number"
  let a :: y :: u :: c :: v :: cells := row | throwError "missing support fields"
  let signed (n : Nat) : Expr :=
    if n % 2 = 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit (n/2))
    else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (n/2-1))
  let plane := mkApp5 (mkConst ``Plane.mk) (mkRawNatLit a) (mkRawNatLit y) (signed u)
    (signed c) (mkRawNatLit v)
  let nat := mkConst ``Nat
  let cons := mkApp (mkConst ``List.cons [Level.zero]) nat
  let nil := mkApp (mkConst ``List.nil [Level.zero]) nat
  let cert := cells.foldr (fun n t => mkApp2 cons (mkRawNatLit n) t) nil
  let proof := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp3 (mkConst ``checkedSupport) plane cert proof
  let name := (← getCurrNamespace) ++ ident.getId
  liftCoreM <| addDecl (.defnDecl {
    name := name, levelParams := [], type := mkConst ``Support, value := value,
    hints := .regular 2, safety := .safe })

end Borcea.Seven
