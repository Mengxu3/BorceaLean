import Borcea.Cubic
import Borcea.Normalize
import Borcea.NearMedian
import Borcea.OuterDisk
import Borcea.RealRoots
import Borcea.Parts

/-! A normalized configuration with every critical distance at least one.
Coincident critical points are excluded. No strict failure is required. -/

open scoped BigOperators
open Polynomial MeasureTheory
namespace Borcea
noncomputable section

structure Residual (m : ℕ) where
  a : ℝ
  y : Fin m → ℂ
  w : Fin m → ℂ
  degree : 3 ≤ m
  pos : 0 < a
  budget : totalBudget (a:ℂ) y 0 = (m:ℝ)+1
  median : IsGeometricMedian (a:ℂ) y 0
  missed : ∀ z, Critical (a:ℂ) y z → 1 ≤ ‖z-(a:ℂ)‖
  nonregular : ¬ ∃ b, CriticalFactorization (a:ℂ) y (fun _ => b)
  outer : 2*a ≤ (m:ℝ)+3
  projected : 6 ≤ m → m ≤ 30 → (if m ≤ 14 then (7/50:ℝ) else 1/100) < a
  factors : CriticalFactorization (a:ℂ) y w
  sum_norm : (∑ j, ‖w j‖) ≤ (m:ℝ)

variable {m : ℕ}

namespace Residual
variable (r : Residual m)
include r

theorem positive_degree : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) r.degree

theorem closed (j : Fin m) : 1 ≤ ‖(r.a:ℂ)-r.w j‖ := by
  rw [norm_sub_rev]
  exact r.missed _ (critical_of_factorization _ _ _ r.factors j)

theorem mean_disk :
    r.a * ((primitiveMean r.a r.w).re ^ 2 + (primitiveMean r.a r.w).im ^ 2) ≤
      2 * (primitiveMean r.a r.w).re :=
  primitive_mean_components r.positive_degree r.pos r.closed r.sum_norm

/-- Sufficient numerical test for the projected integral. -/
theorem exclude_projection {z : ℝ} (hz : z ≤ r.a) (β : ℝ)
    (h : endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ <
      ((m:ℝ)+1) * (∫ x in (0:ℝ)..(r.a-z),
        (Complex.exp ((β:ℂ)*Complex.I) * endpointF9 r.a r.w x).re)) : False :=
  (not_lt_of_ge (primitive_comparison r.factors r.closed hz β)) h

/-- Sufficient numerical test using the shorter initial interval. -/
theorem exclude_parts {c h z : ℝ} (t : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hh : 0 ≤ h) (hh' : h < 1) (ht : t*c ≤ 1) (hz : c ≤ r.a-z)
    (hlt : (1-t*c)*‖endpointF9 r.a r.w c‖ +
      (∫ x in (0:ℝ)..c, |x-h| * partsK r.a r.w t h x * ‖endpointF9 r.a r.w x‖) +
      ‖partsD r.a r.w t h‖ * ((∫ x in c..(r.a-z), ‖endpointF9 r.a r.w x‖) +
        endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ / ((m:ℝ)+1)) < 1) :
    False :=
  (not_lt_of_ge (parts_comparison r.factors r.closed t hc hc' hh hh' ht hz)) hlt

end Residual
end
end Borcea
