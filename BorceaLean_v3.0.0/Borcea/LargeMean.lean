import Borcea.OffsetTangent
import Borcea.OffsetSetup
import Borcea.MeanCoeffBase
import Borcea.SecondMomentTotal
import Borcea.Coverage

/-! Section 2. No numerical hypotheses occur in the reciprocal mean exclusion. -/
namespace Borcea
noncomputable section
variable {m : ℕ}

/-- There is no transformed failure at large reciprocal mean. -/
theorem Offset.impossible (d : Offset m) (hm : 6 ≤ m) : False := by
  rcases le_total d.loss (1/2) with h|h
  · exact d.low_loss_exclusion hm h (d.base hm).1 (d.base hm).2
  · exact d.high_loss_exclusion hm h (d.high_center hm h (d.base_loss hm h))

theorem Residual.mean_lt_nine_tenths (r : Residual m) (hm : 6 ≤ m) :
    r.R < 9/10 := by
  by_contra! h
  exact (r.offset h).impossible hm

theorem Residual.primitiveMean_lt (r : Residual m) (hm : 6 ≤ m) :
    ‖primitiveMean r.a r.w‖ < 9/10 := r.mean_le_R.trans_lt (r.mean_lt_nine_tenths hm)

end
end Borcea
