import Borcea.FarPolarLower
import Borcea.FarOriginBound
import Borcea.FarOriginAssemble
import Borcea.FarConnectorBound
import Borcea.FarSplitCheck

/-! Section 4 for m ≥ 80, reduced to the diagonal polynomial on a disk. -/
namespace Borcea
open Far
noncomputable section
variable {m : ℕ}

theorem Residual.radius_of_diagonal (s : Residual m) (hm : 80 ≤ m)
    (hd : ∀ k h : ℕ, m = h+k → k ≤ 8 → ∀ z : ℂ, ‖z‖ ≤ (m:ℝ)*r k →
      27/100 ≤ ‖(diag h k).eval z‖) : s.a < (m:ℝ)/6 := by
  by_contra! ha
  obtain ⟨k,h,d,e,hea,hb,hw⟩ := exists_split s ha
  have hk := d.k_le hm
  apply d.contradiction hm (hd k h (by have := d.size; omega) hk)
  · rw [d.Z_eq s e hea hb hw]
    exact s.far_origin_large hm ha
  · exact d.connector_bound hm
  · exact (d.norm_error hm).trans_lt (errorSum_lt hk d.u_nonneg (d.u_le hm))

end
end Borcea
