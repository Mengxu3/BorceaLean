import Mathlib.Data.Rat.Defs
namespace Borcea.Exterior

def bArg (y t : ℚ) : ℚ := y/(1-t*y)*(1+t)

def bZ (y t : ℚ) : ℚ := bArg y t / (bArg y t + 2)

def bSum (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => bSum z n + 2*(1/(2*(n:ℚ)+1))*z^(2*n+1)

def blo (y t : ℚ) : ℚ := bSum (bZ y t) 8 / (1+t)
def bhi (y t : ℚ) : ℚ :=
  let z := bZ y t
  (bSum z 8 + 2*(1/17)*z^17/(1-z^2))/(1+t)

end Borcea.Exterior
