import Borcea.CentralFinite
import Borcea.Explicit

/-! This module completes the first variance inequality for every
degree at least 32, combining the finite and infinite estimates. -/
namespace Borcea

theorem residual_degree_le_thirty {m : ℕ} (r : Residual m) : m ≤ 30 := by
  by_contra! hm
  exact r.exclude_integral (Central.central_finite r hm (by have := residual_degree_lt r;omega)
    (r.radius_gt_small hm).le (r.radius_lt_two (by omega)).le (r.primitiveMean_lt (by omega)).le)

end Borcea
