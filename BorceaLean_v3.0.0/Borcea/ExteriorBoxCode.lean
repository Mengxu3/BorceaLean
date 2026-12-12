import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt

/-! Rational upper factors for each exterior box. -/
namespace Borcea.Exterior

def Jbox (y Y h T B : ℚ) : ℚ :=
  1/((1+y)*(1+h)) + ((Y+h)*B+T^2/2)/((1-Y^2)*(1-h^2))

def ceilSqrt (x : ℚ) : ℚ := ((Nat.sqrt ⌈x*10^24⌉₊).succ : ℚ) / 10^12

def Mbox (h T B L : ℚ) : ℚ :=
  let u := T/L
  let d := max (h^2) (u-(1+u)*h^2)
  (ceilSqrt (d^2 + 2*((1+u)*(1-h^2))*B)+h)/(1-h^2)
end Borcea.Exterior
