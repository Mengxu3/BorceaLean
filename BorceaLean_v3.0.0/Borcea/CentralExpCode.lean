/-! Integer exponential and degree-rate upper bounds in units of 10⁻¹⁰. -/
namespace Borcea.Central

def expPoly (D X : Nat) : Nat :=
  X^7+21*D^2*X^5+70*D^3*X^4+315*D^4*X^3+924*D^5*X^2+1855*D^6*X+1854*D^7

def expUp (p n : Nat) : Nat :=
  let D := 320000000000
  let X := D+n-p
  10000000000*(5040*D^7)^32 / (expPoly D X)^32 + 1

def rateUp (M N g : Nat) : Nat :=
  if 10000000000 ≤ M*g then M*expUp 0 (M*g)
  else if 0 < N ∧ N*g ≤ 10000000000 then N*expUp 0 (N*g)
  else 36800000000000000000/g+1

end Borcea.Central
