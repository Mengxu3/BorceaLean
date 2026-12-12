import Borcea.LargeMean
import Borcea.NearEstimate

/-! Rootwise first variance close to any minimizing center, for all degrees ≥ 32. -/
namespace Borcea

theorem Residual.radius_gt_small {m : ℕ} (r : Residual m) (hm : 31 ≤ m) :
    9/25 < r.a := by
  by_contra! ha
  exact r.exclude_integral (near_estimate m hm r (r.primitiveMean_lt (by omega))
    ha (r.scale_lower hm ha))

end Borcea
