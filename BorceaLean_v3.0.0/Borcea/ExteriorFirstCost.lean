import Borcea.ExteriorNat

/-! Exact ceiling after clearing the two denominators of the first integrand. -/
namespace Borcea.Exterior.NatRange

def distNum (g : NatGrid) (i : ℕ) : ℕ :=
  max ((i+1)*1000000000-g.h*g.n) (g.h*g.n-i*1000000000)

def leftDen (g : NatGrid) (i : ℕ) : ℕ := (g.n+i)*(1000000000+g.h)

def rightDen (g : NatGrid) (i : ℕ) : ℕ :=
  2*(g.n^2-(i+1)^2)*(1000000000^2-g.h^2)

def rightNum (d : NatRange) (g : NatGrid) (i : ℕ) : ℕ :=
  2*((i+1)*1000000000+g.n*g.h)*d.B+g.n*d.T^2

def firstNum (d : NatRange) (g : NatGrid) (i E : ℕ) : ℕ :=
  distNum g i * E * (1000000000 * rightDen g i + d.rightNum g i * leftDen g i)

def firstDen (g : NatGrid) (i : ℕ) : ℕ :=
  1000000000 * leftDen g i * rightDen g i

def firstCost (d : NatRange) (g : NatGrid) (i E : ℕ) : ℕ :=
  (d.firstNum g i E + firstDen g i - 1) / firstDen g i

end Borcea.Exterior.NatRange
