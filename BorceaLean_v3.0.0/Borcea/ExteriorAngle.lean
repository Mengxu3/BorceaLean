import Borcea.ExteriorAngleSum
import Borcea.ExteriorUnit

/-! The exterior kernel estimate at every allowed radius. -/
namespace Borcea.Exterior
open Real
noncomputable section

theorem K_refined {m : ℕ} (r : Residual m) (ha : 2 ≤ r.a)
    {y h : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4) :
    partsK r.a r.w (1/r.a) h y ≤ ((m:ℝ)/r.a)*
      ((1+y*h+(y+h)*(r.a*(primitiveMean r.a r.w).re-1)+(1/r.a)^2/2)/((1-y^2)*(1-h^2))) := by
  have hp := r.pos
  have ht : 1/r.a ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ha
  refine K_refined_of_unit r ha hy hy' hh hh' ?_
  intro j hj hj'
  have hd := ray_pos (by positivity : 0 ≤ 1/r.a) (by linarith) hj'
  exact unit_angle hy hy' hh hh' (by positivity) ht hj hj'
    (Real.sqrt_nonneg _) (Real.sq_sqrt hd.le)

end
end Borcea.Exterior
