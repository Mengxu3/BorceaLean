import Borcea.CentralBoxCode
import Borcea.Remaining

namespace Borcea.Central
noncomputable section

abbrev val (n : ℕ) : ℝ := (n:ℝ)/10000000000

structure Box.Inside (d : Box) {m : ℕ} (r : Residual m) : Prop where
  a : val d.a ≤ r.a
  b : r.a ≤ val d.b
  l : val d.l ≤ (primitiveMean r.a r.w).re
  re : (primitiveMean r.a r.w).re ≤ val d.r
  M : d.M ≤ m
  N : m ≤ d.N
  amin : 3600000000 ≤ d.a
  bmax : d.b ≤ 20000000000
  rmax : d.r ≤ 9000000000
  lower : 31 ≤ d.M
  upper : d.N ≤ 99999
  norm : ‖primitiveMean r.a r.w‖ ≤ 9/10

def Box.t (d : Box) {m : ℕ} (r : Residual m) : ℝ :=
  if S ≤ d.a then r.a⁻¹ else 0

end
end Borcea.Central
