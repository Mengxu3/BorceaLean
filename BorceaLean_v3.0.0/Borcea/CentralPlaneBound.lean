import Borcea.CentralPlaneArithmetic
import Borcea.CentralPlaneSound

namespace Borcea.Central.Box
variable {m : ℕ} {r : Residual m} {d : Box}

theorem planeBound_bound (hd : d.Inside r) (p : Support)
    {x : ℝ} (hx : 0 ≤ x) (ha : x ≤ r.a) {δ : ℕ}
    (hδ : |x-(p.p.Y:ℝ)/100| ≤ val δ) : Bound r x (val (d.planeBound p δ)) :=
  planeBound_of hd.encloses p p.valid.good hx ha hδ

theorem ratio_bound (hd : d.Inside r) (p : Support)
    {x : ℝ} {X : ℕ} (hx : val X ≤ x) (hy : x ≤ val (p.p.Y*100000000))
    (hp : 0 < p.p.Y) (hu : p.p.Y ≤ 80) (ha : p.p.Y*100000000 ≤ d.a) :
    Bound r x (val (d.ratio p X)*x^2) :=
  ratioBound_of hd p p.valid.good hx hy hp hu ha

end Borcea.Central.Box
