import Borcea.SevenRegionCode
import Borcea.SevenCosCode

/-! Bounds for the first three projected coefficients, stored
with an offset of one thousand. The common denominator of the
scaled estimates is 2*S². -/

namespace Borcea.Seven.Region
open Central

def ca (d : Region) := cLo d.β-S
def cb (d : Region) := cHi d.β-S
def sa (d : Region) := sLo d.β-S
def sb (d : Region) := sHi d.β-S

def lowPos (d : Region) (k : Nat) : Nat :=
  if k = 0 then 2*S^2*d.ca
  else if k = 1 then 2*S*d.M*d.i*d.sa
  else d.M*(d.M-1)*d.l^2*d.ca + d.M*(d.l^2+d.i^2)*S

def lowNeg (d : Region) (k : Nat) : Nat :=
  if k = 0 then 0
  else if k = 1 then 2*S*d.M*d.r*d.cb
  else d.M*(d.M-1)*(d.j^2*d.cb+2*d.r*d.j*d.sb) + d.M*S^3

def highPos (d : Region) (k : Nat) : Nat :=
  if k = 0 then 2*S^2*d.cb
  else if k = 1 then 2*S*d.M*d.j*d.sb
  else d.M*(d.M-1)*d.r^2*d.cb + d.M*S^3

def highNeg (d : Region) (k : Nat) : Nat :=
  if k = 0 then 0
  else if k = 1 then 2*S*d.M*d.l*d.ca
  else d.M*(d.M-1)*(d.i^2*d.ca+2*d.l*d.i*d.sa) + d.M*(d.l^2+d.i^2)*S

def lo (d : Region) (k : Nat) : Nat :=
  (2000*S^3+d.lowPos k-d.lowNeg k)/(2*S^2)

def hi (d : Region) (k : Nat) : Nat :=
  (2000*S^3+d.highPos k-d.highNeg k)/(2*S^2)+1

end Borcea.Seven.Region
