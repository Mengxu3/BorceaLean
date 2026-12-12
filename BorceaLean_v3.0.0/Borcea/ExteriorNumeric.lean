import Borcea.ExteriorBoxCode
import Borcea.ExteriorGCode
import Borcea.NearEngine

/-!
# Executable exterior integral comparison

The mesh is indexed by its denominator and its last initial interval.
Each rectangle is rounded up separately. All transcendental evaluations
use rational bounds and the integer exponential of the short-radius test.
-/
namespace Borcea.Exterior

def decayUpper (x : ℚ) : ℚ :=
  (Near.exp_hi 0 ⌊x*1000000000⌋₊ : ℚ)/1000000000

def meshTotal (f : ℕ → ℚ) : ℕ → ℕ
  | 0 => 0
  | n+1 => meshTotal f n + ⌈f n * 1000000000⌉₊

def meshCost (n count : ℕ) (f : ℕ → ℚ) : ℚ :=
  (meshTotal f count:ℚ)/1000000000/n

structure Range where
  t : ℚ
  T : ℚ
  b : ℚ
  B : ℚ
  L : ℚ
  U : ℚ

structure Grid where
  h : ℚ
  n : ℕ
  k : ℕ

def Grid.c (g : Grid) : ℚ := g.k/g.n

namespace Range

def E (r : Range) (y Y : ℚ) : ℚ := decayUpper (r.L*G y Y r.t r.T r.b r.B)

def first (r : Range) (g : Grid) (i : ℕ) : ℚ :=
  let y := (i:ℚ)/g.n
  let Y := ((i+1:ℕ):ℚ)/g.n
  max (Y-g.h) (g.h-y) * Jbox y Y g.h r.T r.B * r.E y Y

def last (r : Range) (g : Grid) (i : ℕ) : ℚ :=
  r.E (((g.k+i:ℕ):ℚ)/g.n) (((g.k+(i+1):ℕ):ℚ)/g.n)

def rest (r : Range) : ℚ :=
  if r.T ≤ 3/10 then decayUpper (r.L*(84/100))/(55/100)
  else 4*decayUpper (r.L/2)

def endpoint (r : Range) : ℚ := if r.T ≤ 3/10 then 1/100000 else 4/1000

def score (r : Range) (g : Grid) : ℚ :=
  (1-r.t*g.c)*r.E g.c g.c +
  r.U * meshCost g.n g.k (r.first g) +
  Mbox g.h r.T r.B r.L *
    (r.U * meshCost g.n (2*g.n-g.k) (r.last g) + r.rest + r.endpoint)

def valid (r : Range) (g : Grid) : Bool :=
  decide (0 ≤ r.t ∧ r.T ≤ 1/2 ∧ 0 ≤ r.b ∧ 0 < r.L ∧
    0 ≤ g.h ∧ g.h ≤ 1/4 ∧ 0 < g.n ∧ g.k ≤ 2*g.n ∧ g.c ≤ 9/10)

def accept (r : Range) (g : Grid) : Bool := r.valid g && decide (r.score g < 1)

end Range
end Borcea.Exterior
