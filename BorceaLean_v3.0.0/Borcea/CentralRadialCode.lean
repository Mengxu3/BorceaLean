import Borcea.CentralBoxCode
import Borcea.ExteriorFastRoot

/-! Directed lower estimates for the ratio of the radial logarithm to x².
All divisions here are divisions of natural numbers, with no overflow. -/
namespace Borcea.Central.Box

def weight (d : Box) : Nat :=
  if S < d.a then (S^2*(d.a-S) - 2*d.b*d.r*d.a) / (d.b*(d.a-S)) else 0

def moment (d : Box) : Nat :=
  let t := min S (S^2/d.b)
  let p := t^2/S - 2*(Exterior.fastRoot (d.b*d.r)+1)
  if d.b^2+d.b*S ≤ S^2 then S else max (S/4) (max p d.weight)

def variance (d : Box) : Nat :=
  d.moment - (2*d.r*S/d.a+1)

def q (d : Box) (y : Nat) : Nat :=
  let f := d.l*S/y - S/2
  let g := d.l*(d.a-y)*S^2/(d.a*y*(S+y))
  let h := d.variance*3*S/(6*S+4*y) + d.l*(d.a-y)*S^3/(d.a*y*(S+y)^2)
  max f (max g h)
end Borcea.Central.Box
