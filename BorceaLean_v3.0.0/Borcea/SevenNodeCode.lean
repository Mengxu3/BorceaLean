import Borcea.SevenRegionCode
import Borcea.SevenCosCode
import Borcea.SevenLogCode
import Borcea.CentralExpCode

/-! Lower bounds for a projected product, stored after adding one.
The cosine sign determines which bound on the modulus is needed.
-/
namespace Borcea.Seven.Region
open Borcea.Central

def theta (d : Region) (j : Nat) : Nat :=
  max (d.β-d.M*d.i*arcLo j/S) (d.M*d.j*arcHi j/S+1-d.β) + d.M*radHi j

def expCost (d : Region) (j : Nat) : Nat :=
  d.M*d.r*arcHi j/S+1+d.M*radHi j

def modulusLo (d : Region) (j : Nat) : Nat :=
  if d.expCost j ≤ 320000000000 then S*S/expUp (d.expCost j) 0 else 0

def modulusHi (d : Region) (j M : Nat) : Nat :=
  if d.M*radHi j ≤ 320000000000 then
    min M (expUp (d.M*radHi j) (d.M*d.l*arcLo j/S))
  else M

def signedLower (c L U : Nat) : Nat :=
  if S ≤ c then S+(c-S)*L/S else (S*S-(S-c)*U)/S

def loNode (d : Region) (j M : Nat) : Nat :=
  if j ≤ 90 ∧ j%5 = 0 then
    signedLower (cLo (d.theta j)) (d.modulusLo j) (d.modulusHi j M)
  else S-M

end Borcea.Seven.Region
