import Borcea.CentralPlaneCode

/-! # Pure integer tests for critical support planes

A cell stores the right endpoint in units of 1/6553600 and a tangent
point in units of 1/16777216, followed by the binary exponent of the
tangent numerator. Coefficients are differences of naturals, with
common denominator 16777216 times 10^10.
-/
namespace Borcea.Central.Plane

def M : Nat := 16777216
def D : Nat := 6553600
def N : Nat := 167772160000000000

section
/- Use the kernel's primitive natural-number reductions directly. -/
local infixl:65 (priority := high) "+" => Nat.add
local infixl:70 (priority := high) "*" => Nat.mul
local infixr:80 (priority := high) "^" => Nat.pow

def series (a b : Nat) : Nat :=
   6126120*a*b^16 + 2042040*a^3*b^14 + 1225224*a^5*b^12 + 875160*a^7*b^10 +
    680680*a^9*b^8 + 556920*a^11*b^6 + 471240*a^13*b^4 + 408408*a^15*b^2 + 405405*a^17

def logHi (t k : Nat) : Nat :=
  33644676728 + k*6931471808 +
    series (t-2^k) (t+2^k)*10000000000/(3063060*(t+2^k)^17) + 1

structure Coeff where
  wp : Nat
  wm : Nat
  z : Nat
  bp : Nat
  bm : Nat
  e : Nat

def coeff (p : Plane) (t k : Nat) : Coeff :=
  ⟨t*(200*p.c.toNat + 210000000000),
   t*(200*(-p.c).toNat + 200*p.v + logHi t k) + N,
   200*t*p.v,
   200*t*p.u.toNat + 3355443200000000*p.Y,
   200*t*(-p.u).toNat,
   16777216000000*p.Y^2⟩

def term (a b c x y : Nat) := 3*a*x*x*y + b*x*(x+2*y) + c*(2*x+y)

def mark (ap am bp bm cp cm e x y : Nat) : Bool :=
  Nat.ble (term am bm cm x y + 3*e) (term ap bp cp x y)

def curve (ap am bp bm cp cm e l u : Nat) : Bool :=
  mark ap am bp bm cp cm e l l && mark ap am bp bm cp cm e u u &&
  mark ap am bp bm cp cm e l u && mark ap am bp bm cp cm e u l

def circle (c : Coeff) (a r : Nat) : Bool :=
  Nat.ble (2*a*((c.wm+c.e)*D) + c.bm*(D^2+a^2) + c.bp*r^2)
    (2*a*(c.wp*D+c.z*r) + c.bp*(D^2+a^2) + c.bm*r^2)

def tests (c : Coeff) (a l u : Nat) : Bool :=
  curve c.z 0 (c.wp*D) (c.wm*D+c.z*a) (c.bp*D^2) (c.bm*D^2)
    (c.e*D^3) (a+l) (a+u) &&
  (if u+D ≤ a then
    curve 0 c.z (c.wp*D+c.z*a) (c.wm*D) (c.bp*D^2) (c.bm*D^2)
      (c.e*D^3) (a-u) (a-l)
   else Nat.ble a (l+D) && circle c a l && circle c a u)

def right (z : Nat) := z / 137438953472
def tangent (z : Nat) := z / 32 % 4294967296
def exponent (z : Nat) := z % 32

def cell (p : Plane) (l u t k : Nat) : Bool :=
  Nat.ble l u && Nat.ble (2^k) t && Nat.ble t (2*2^k) &&
    tests (coeff p t k) (p.A*65536) l u

end

def cover (p : Plane) : Nat → List Nat → Bool
  | _, [] => false
  | l, z::zs => cell p l (right z) (tangent z) (exponent z) &&
    (Nat.ble ((p.A+100)*65536) (right z) || cover p (right z) zs)

def check (p : Plane) (cert : List Nat) : Bool :=
  decide (0 < p.A) && (if p.Y = 0 then decide (p.u = 0 ∧ 0 ≤ p.c ∧ p.v = 0)
    else p.cover ((100-p.A)*65536) cert)

def Valid (p : Plane) : Prop := ∃ cert, p.check cert = true

end Borcea.Central.Plane

namespace Borcea.Central
structure Support where
  p : Plane
  valid : p.Valid
end Borcea.Central
