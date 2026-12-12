import Borcea.CutoffRay
import Borcea.CutoffGaussian

/-! The central comparison above an explicit threshold. -/
namespace Borcea.Residual

theorem cutoff_central {m : ℕ} (r : Residual m) (hm : 12000 ≤ m)
    (ha : 9/25 ≤ r.a) (hb : r.a ≤ 2)
    (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10) : r.IntegralEstimate := by
  rcases le_total (3/5*r.a) (primitiveMean r.a r.w).re with hl | hl
  · exact r.cutoff_ray hm ha hb hu hl
  · exact r.cutoff_gaussian hm ha hb hu hl

end Borcea.Residual
