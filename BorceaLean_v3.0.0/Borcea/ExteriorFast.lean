import Borcea.ExteriorFastCode
import Borcea.ExteriorFirstCost
import Borcea.ExteriorFastRoot

/-! The score with its two long finite sums performed on naturals. -/
namespace Borcea.Exterior.NatRange

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

def initial (d : NatRange) (g : NatGrid) : ℕ :=
  tally (fun i => d.firstCost g i (d.Exp g.n i)) g.k

def terminal (d : NatRange) (g : NatGrid) : ℕ :=
  tally (fun i => d.Exp g.n (g.k+i)) (2*g.n-g.k)

def roundSqrt (x : ℚ) : ℚ := ((fastRoot ⌈x*10^24⌉₊).succ : ℚ) / 10^12

def Mfast (h T B L : ℚ) : ℚ :=
  let u := T/L
  let d := max (h^2) (u-(1+u)*h^2)
  (roundSqrt (d^2 + 2*((1+u)*(1-h^2))*B)+h)/(1-h^2)

def scoreN (d : NatRange) (g : NatGrid) : ℚ :=
  let h := g.g.h
  let c := g.g.c
  let boundary := (Near.exp_hi 0 (d.arg g.n g.k g.k):ℚ)/1000000000
  (1-d.r.t*c)*boundary + d.r.U*((d.initial g:ℚ)/1000000000/g.n) +
    Mfast h d.r.T d.r.B d.r.L *
      (d.r.U*((d.terminal g:ℚ)/1000000000/g.n)+d.r.rest+d.r.endpoint)

def test (d : NatRange) (g : NatGrid) : Bool :=
  decide (d.t ≤ d.T ∧ 2*d.T ≤ 1000000000 ∧ d.b ≤ d.B) &&
    d.r.valid g.g && decide (d.scoreN g < 1)

end Borcea.Exterior.NatRange
