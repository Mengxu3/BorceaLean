import Borcea.Exterior
import Borcea.CentralCutoff
import Borcea.NearPolynomial
import Borcea.FarComplete

/-! A concrete cutoff for arbitrary complex polynomials. All numerical
certificates on this path have Lean proofs. -/
namespace Borcea

theorem Residual.radius_lt_two {m : ℕ} (r : Residual m) (hm : 29 ≤ m) :
    r.a < 2 := by
  have hu := r.radius_lt (by omega)
  have he : outerCut m = (m:ℝ)/6 := by unfold outerCut; split_ifs <;> first | omega | rfl
  rw [he] at hu
  by_contra! ha
  exact r.exclude_integral (Exterior.outer_closed m hm r
    (r.primitiveMean_lt (by omega)).le ha hu.le)

theorem residual_degree_lt {m : ℕ} (r : Residual m) : m < 12000 := by
  by_contra! hm
  exact r.exclude_integral (r.cutoff_central hm (r.radius_gt_small (by omega)).le
    (r.radius_lt_two (by omega)).le (r.primitiveMean_lt (by omega)).le)

end Borcea
