import Borcea.FarOriginIntegral
import Borcea.FarPairError

/-! The normalized error for replacing the distant critical factors in §4. -/
namespace Borcea.Far.Split
noncomputable section
variable {m k h : ℕ} (d : Split m k h)

theorem norm_error (hm : 80 ≤ m) :
    ((h:ℝ)+1)*(5/4)/((m:ℝ)+1) * ‖d.Z-d.Z0‖ ≤
      81/80*(5/4)*(d.u/4)^2*errorSum k d.u := by
  have hr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh : h ≤ m := by have := d.size; omega
  have hu : d.u ≤ 1 := by linarith [d.u_le hm,Nat.cast_nonneg (α:=ℝ) k]
  have he : (m:ℝ)*d.u = d.U := by rw [u,mul_div_cancel₀ _ hr.ne']
  have hw : d.W ≤ (m:ℝ)*(1-d.u)/max (k:ℝ) 1 := by
    by_cases hk : k = 0
    · rw [W,show (k:ℝ)=0 by exact_mod_cast hk,div_zero]
      exact div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hu)) (by positivity)
    rw [max_eq_left (by exact_mod_cast (show 1 ≤ k by omega) : (1:ℝ) ≤ k), W,
      mul_sub, mul_one, he]
  refine (mul_le_mul_of_nonneg_left (d.interpolation_error hm)
    (show 0 ≤ ((h:ℝ)+1)*(5/4)/((m:ℝ)+1) by positivity)).trans ?_
  exact error_integral_bound hm (d.k_le hm) hh d.u_nonneg hu (by unfold V; positivity)
    (by rw [he]; exact d.V_le hm) d.W_nonneg hw

end
end Borcea.Far.Split
