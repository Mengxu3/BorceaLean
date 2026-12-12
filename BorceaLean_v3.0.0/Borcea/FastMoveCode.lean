import Borcea.WeightedCode

/-! On suitable boxes the product estimate at the moving endpoint
improves the original derivative estimate. -/
namespace Borcea.Seven.FastMove
open Central

def rate (a : Nat) : Nat :=
  if 20000000000 ≤ a then 80 else if 16000000000 ≤ a then 70 else 55

def width (a : Nat) : Nat :=
  if 20000000000 ≤ a then 2000000000 else if 16000000000 ≤ a then 1000000000 else 500000000

def loss (d : Region) (s : Nat) (u : Node) : Nat :=
  let t := d.b-d.a
  if 14000000000 ≤ d.a ∧ d.a-s = 3500000000 ∧ t ≤ width d.a then
    min (d.loss s u) (t*expUp 0 (d.M*rate d.a*35000000)/S + 1)
  else d.loss s u

def check (d : Region) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  let s := d.a-e.z
  let w := Weighted.total d s ts
  d.toBox.epOK e d.i && decide (e.z ≤ d.a) && decide (u.X ≤ d.a) &&
    ts.all (fun t => decide (t.x.X ≤ d.a)) &&
    decide (Precise.stretch*d.toBox.ep e d.i+(d.M+1)*(w.n+Precise.stretch*loss d s u) < (d.M+1)*w.p)

end Borcea.Seven.FastMove
