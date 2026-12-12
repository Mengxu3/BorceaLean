import Borcea.CentralBoxCode

/-! Integer enclosures of the weighted kernels and the Schur disk. -/
namespace Borcea.Central

/-- Every step is an upper estimate for the square root, irrespective of
the positive starting value. -/
def rootSteps (n z : Nat) : Nat → Nat
  | 0 => z
  | k+1 =>
    let u := rootSteps n z k
    (u*u+n)/(2*u)+1

def hyp (x y : Nat) := rootSteps (x*x+y*y) (x+y+1) 4

namespace Box

def imax (d : Box) : Nat :=
  let n := min 81000000000000000000 (2*d.r*S*S/d.a+1) - d.l*d.l
  if n = 0 then 0 else rootSteps n S 20

def tlo (d : Box) : Nat := if S ≤ d.a then S*S/d.b else 0

def thi (d : Box) : Nat := if S ≤ d.a then S*S/d.a+1 else 0

def joint (d : Box) : Nat := if S ≤ d.a then d.thi else S

def ka (d : Box) : Nat :=
  if S ≤ d.a then min S (d.b*d.r/S+1+2*d.thi-S) else d.r

def K (d : Box) (h y : Nat) : Nat :=
  S*S*d.joint*(S*S+y*h+(y+h)*d.ka) / ((S*S-h*h)*(S*S-y*y)) + 1

def den (d : Box) (h₀ h : Nat) : Nat := S*S+h₀*h₀-2*d.r*h

def rad (d : Box) (h₀ h j : Nat) : Nat :=
  S*S*h*(S*S-d.l*d.l-j*j)/((S*S-h*h)*d.den h₀ h)+1

def schur (d : Box) (h₀ h j J : Nat) : Nat :=
  let den := d.den h₀ h
  let rad := d.rad h₀ h j
  let re := max ((h-d.l)*S*S/den+1) ((d.r-h₀)*S*S/den+1+rad)
  let im := J*S*S/den+1
  hyp re im + rad

def simple (d : Box) (h J : Nat) : Nat :=
  min 9000000000 (hyp d.r J) + (h*S/(S-h)+1)

def D (d : Box) (h₀ h j J : Nat) : Nat :=
  let u := min (d.simple h J) (d.schur h₀ h j J)
  (S*S-d.tlo*h₀)*u/(S*S)+1 + (d.thi/d.M+1)

end Box
end Borcea.Central
