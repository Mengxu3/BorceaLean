import Borcea.CentralBoxCode
import Borcea.CentralPlaneCheck
import Borcea.CentralExpCode

/-! # Integer form of the support-plane bounds -/
namespace Borcea.Central

def Plane.expPos (p : Plane) := (p.v + p.u.natAbs + (-p.c).toNat)*100
def Plane.expNeg (p : Plane) := p.c.toNat*100

namespace Box

def offset (d : Box) (p : Plane) :=
  max (d.b-p.A*100000000) (p.A*100000000-d.a)

def credit (d : Box) (p : Plane) :=
  ((-p.c).toNat*S + (-p.u).toNat*d.l)*100

def debit (d : Box) (p : Plane) :=
  (p.c.toNat*S + p.u.toNat*d.r + p.v*d.offset p)*100

def planeBound (d : Box) (p : Support) (δ : Nat) : Nat :=
  let q := p.p
  if δ = 0 then (d.credit q - d.debit q)/S
  else if q.expPos ≤ q.expNeg + 320000000000 then
    (d.credit q - (d.debit q + δ*expUp q.expPos q.expNeg))/S
  else 0

def ratio (d : Box) (p : Support) (X : Nat) : Nat :=
  let T := p.p.Y*100000000
  d.planeBound p 0*S^2/(T*T)-((T-X)*S/(S-T)+1)

end Box
end Borcea.Central
