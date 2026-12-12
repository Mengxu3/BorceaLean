import Borcea.SevenRegionCode
import Borcea.CentralBox

namespace Borcea.Seven
open Central
open Polynomial
noncomputable section

variable {m : ℕ}

structure Region.Fits (d : Region) (r : Residual m) : Prop where
  a : val d.a ≤ r.a
  b : r.a ≤ val d.b
  l : val d.l ≤ (primitiveMean r.a r.w).re
  re : (primitiveMean r.a r.w).re ≤ val d.r
  i : val d.i ≤ |(primitiveMean r.a r.w).im|
  j : |(primitiveMean r.a r.w).im| ≤ val d.j
  M : d.M = m
  N : d.N = m
  β : d.β ≤ 15000000000
  upper : m ≤ 30

def Region.angle (d : Region) (r : Residual m) : ℝ :=
  if 0 ≤ (primitiveMean r.a r.w).im then val d.β else -val d.β

def Region.coeff (d : Region) (r : Residual m) (k : ℕ) : ℝ :=
  (Complex.exp ((d.angle r:ℂ)*Complex.I) *
    (∏ i, (1+Polynomial.X*C (-reciprocal8 r.a r.w i))).coeff k).re

def Region.proj (d : Region) (r : Residual m) (x : ℝ) : ℝ :=
  (Complex.exp ((d.angle r:ℂ)*Complex.I) * endpointF9 r.a r.w x).re

end
end Borcea.Seven
