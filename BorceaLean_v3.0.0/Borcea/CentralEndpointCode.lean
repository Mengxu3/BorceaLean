import Borcea.CentralBoxCode
import Borcea.CentralExpCode
import Borcea.AffineData

/-! # Endpoint and derivative tests

The row parameter is certified separately by the affine checker. The absent row
represents the unshifted arithmetic-geometric mean bound. We keep positive and
negative parts separate until passing to the exponential. -/
namespace Borcea.Central

abbrev Ep := Option Borcea.Affine.Certified

def Ep.z : Ep → Nat
  | none => 0
  | some c => c.row.z₁*1000

namespace Box
open Borcea.Affine

def gain (d : Box) (c : Certified) :=
  (c.row.t+c.row.L)*S + c.row.x*d.r

def loss (d : Box) (c : Certified) (j : Nat) :=
  2*A*S+c.row.x*d.a+c.row.y*j

def deg (d : Box) (c : Certified) (j : Nat) :=
  if d.gain c ≤ d.loss c j then d.M else d.N

def plus (d : Box) (c : Certified) (k : Nat) :=
  ((k+1)*d.gain c + c.row.x*d.a + 3*A*S)/A + 1

def minus (d : Box) (c : Certified) (j k : Nat) :=
  ((k+1)*d.loss c j + c.row.t*d.a + (c.row.L+c.row.u)*S)/A

def cap (d : Box) (c : Certified) (j k : Nat) :=
  expUp (d.plus c k) (d.minus c j k)

def fits (d : Box) (c : Certified) (j k : Nat) : Bool :=
  decide (d.plus c k ≤ d.minus c j k+320000000000)

def admissible (d : Box) (c : Certified) : Bool :=
  decide (c.row.n ≤ d.M+1) && decide (d.b ≤ c.row.B*1000)

def epOK (d : Box) (e : Ep) (j : Nat) : Bool :=
  match e with
  | none => true
  | some c => (d.admissible c && decide (c.row.z₀ ≤ c.row.z₁)) &&
      decide (c.row.z₁*1000 ≤ d.a) && d.fits c j (d.deg c j)

def ep (d : Box) (e : Ep) (j : Nat) : Nat :=
  match e with
  | none => S
  | some c => (d.b-c.row.z₁*1000)*d.cap c j (d.deg c j)/S+1

def dropOK (d : Box) (c : Certified) (k : Nat) : Bool :=
  d.fits c 0 k && decide (d.cap c 0 k < (k+1)*S)

def tilt (d : Box) (e : Ep) : Bool :=
  match e with
  | none => false
  | some c => d.admissible c && decide (c.row.z₀*1000 ≤ d.a) &&
      decide (d.b ≤ c.row.z₁*1000) && d.dropOK c d.M && d.dropOK c d.N

end Box
end Borcea.Central
