import Borcea.FarSplitError

/-!
# Integer bisection for the interpolation error

All endpoints are on a mesh with denominator 256. The inequalities
are monotone on each cell after replacing the decreasing factor by
its value at the left and the increasing factors by values at the right.
The recursion stops as soon as the parent cell already passes.
-/

namespace Borcea.Far.ErrorCheck

def N (k b : ℕ) := 5120 - (64*(k+2)+5*b)
def Q (a : ℕ) := 20*(256-a)
def K (k b : ℕ) := max k 1 * N k b

def acc (k a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => acc k a b j + k.choose j * (j+2).factorial * Q a ^ j * K k b ^ (k-j)

def test (k a b : ℕ) : Bool :=
  decide (256*60 < 60*a + 256*7*k) ||
  decide (81*b^2*5120^3*acc k a b (k+1) < 32*1024^2*N k b ^3 * K k b ^ k)

def check (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,a,b => test k a b
  | t+1,a,b => test k a b ||
    (check k t a ((a+b)/2) && check k t ((a+b)/2) b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checked : ∀ k : Fin 9, check k.val 8 0 256 = true := by decide +kernel

end Borcea.Far.ErrorCheck
