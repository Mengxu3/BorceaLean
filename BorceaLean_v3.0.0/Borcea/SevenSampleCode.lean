import Borcea.SevenRegionCode
import Borcea.CentralPlaneBoundCode
import Borcea.CentralEndpointCode

/-! # Sample points and movement of the endpoint -/
namespace Borcea.Seven
open Central

inductive Node
  | unit (j : Nat)
  | plane (p : Support)

def Node.j : Node → Nat
  | .unit j => j
  | .plane p => p.p.Y

def Node.X (n : Node) := n.j*100000000

def Node.M (d : Region) : Node → Nat
  | .unit _ => S
  | .plane p => min S (expUp 0 (d.M * d.toBox.planeBound p 0))

def Region.loss (d : Region) (s : Nat) (u : Node) : Nat :=
  let t := d.b-d.a
  let h := u.M d + d.M*((s-u.X)+(u.X-s))
  min t ((2*t*h+d.M*t^2)/(2*S)+1)

end Borcea.Seven
