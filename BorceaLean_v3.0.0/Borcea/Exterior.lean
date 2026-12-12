import Borcea.ExteriorSound
import Borcea.ExteriorReplay

/-!
# Exterior integral estimate

The analytic comparison for degree scale at least 625 and the three
closed subdivision ranges give one result for all degrees at least 30
and all selected radii between two and m/6.
-/

namespace Borcea.Exterior

theorem outer_closed (m : ℕ) (hm : 29 ≤ m) (r : Residual m)
    (hmean : ‖primitiveMean r.a r.w‖ ≤ 9/10) (ha : 2 ≤ r.a) (hu : r.a ≤ (m:ℝ)/6) :
    r.IntegralEstimate :=
  of_checks Replay.block0 Replay.block1 Replay.block2 hm hmean ha hu

theorem outer (m : ℕ) (hm : 31 ≤ m) (r : Residual m)
    (hmean : ‖primitiveMean r.a r.w‖ < 9/10) (ha : 2 ≤ r.a) (hu : r.a < (m:ℝ)/6) :
    r.IntegralEstimate :=
  outer_closed m (by omega) r hmean.le ha hu.le

end Borcea.Exterior
