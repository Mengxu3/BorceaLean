import Borcea.CentralBoxCode

/-! # Scaled sine and cosine estimates

Every return value is shifted by one before scaling. The integer
polynomials below use the Taylor polynomial through degree eighteen.
The common denominator is 18! times the seventeenth power of the scale.
-/
namespace Borcea.Seven
open Borcea.Central

def trigDen : Nat := 6402373705728000*S^17

def cPos (x : Nat) :=
  S*trigDen +
  6402373705728000*x^0*S^18 +
  266765571072000*x^4*S^14 +
  158789030400*x^8*S^10 +
  13366080*x^12*S^6 +
  306*x^16*S^2

def cNeg (x : Nat) :=
  3201186852864000*x^2*S^16 +
  8892185702400*x^6*S^12 +
  1764322560*x^10*S^8 +
  73440*x^14*S^4 +
  1*x^18*S^0

def sPos (x : Nat) :=
  S*trigDen +
  6402373705728000*x^1*S^17 +
  53353114214400*x^5*S^13 +
  17643225600*x^9*S^9 +
  1028160*x^13*S^5 +
  18*x^17*S^1

def sNeg (x : Nat) :=
  1067062284288000*x^3*S^15 +
  1270312243200*x^7*S^11 +
  160392960*x^11*S^7 +
  4896*x^15*S^3


def cApprox (x : Nat) := (cPos x-cNeg x)/trigDen
def sApprox (x : Nat) := (sPos x-sNeg x)/trigDen

def cLo (x : Nat) := if x ≤ 31400000000 then cApprox x - 500 else 0
def cHi (x : Nat) := cApprox x + 501
def sLo (x : Nat) := sApprox x - 500
def sHi (x : Nat) := sApprox x + 501

end Borcea.Seven
