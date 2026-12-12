import Borcea.FarFinite

/-! The basic size and separation bounds for a variable separator. -/
namespace Borcea.Far.FiniteSplit
noncomputable section
variable {m k h : ℕ} (d : FiniteSplit m k h)

include d
theorem size_real : (k:ℝ)+h = m := by exact_mod_cast d.size

theorem T_gt : 1 < d.T := d.lo_gt.trans_le d.Tlo
theorem T_le : d.T ≤ d.a-1 := d.Thi.trans (d.hi_le.trans (by linarith [d.high]))
theorem T_pos : 0 < d.T := zero_lt_one.trans d.T_gt
theorem a_nonneg : 0 ≤ d.a := by linarith [d.T_le,d.T_gt]

theorem far_cost : (∑ i, ‖d.w i‖) ≤ d.U := by unfold U; linarith [d.budget]

theorem U_nonneg : 0 ≤ d.U := le_trans (by positivity) d.far_cost

theorem near_lower (i : Fin k) : d.a-d.T ≤ ‖d.b i‖ := by
  have h := norm_sub_norm_le (d.a:ℂ) (d.b i)
  rw [Complex.norm_of_nonneg d.a_nonneg] at h
  linarith [(d.near i).2]

theorem U_upper : d.U ≤ (m:ℝ) - k*(d.a-d.T) := by
  unfold U
  apply sub_le_sub_left
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.near_lower i)

theorem rank_budget : (k:ℝ)*(outerCut m-d.hi) ≤ m := by
  have ht := mul_le_mul_of_nonneg_left (show outerCut m-d.hi ≤ d.a-d.T by linarith [d.high,d.Thi])
    (Nat.cast_nonneg (α := ℝ) k)
  linarith only [ht,d.U_upper,d.U_nonneg]

theorem U_le : d.U ≤ h := by
  have ht := mul_le_mul_of_nonneg_left (show 1 ≤ d.a-d.T by linarith [d.T_le])
    (Nat.cast_nonneg (α := ℝ) k)
  linarith only [d.size_real,d.U_upper,ht]

theorem ρ_nonneg : 0 ≤ d.ρ := div_nonneg (div_nonneg d.U_nonneg d.T_pos.le) (by positivity)

theorem ρ_lt_one : d.ρ < 1 := by
  have hh : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from lt_of_lt_of_le (by decide) d.h_three)
  rw [ρ,ω,div_lt_one hh,div_lt_iff₀ d.T_pos]
  exact d.U_le.trans_lt (lt_mul_of_one_lt_right hh d.T_gt)

omit d in
private theorem norm_factor (a : ℝ) {b : ℂ} (hb : 0 < ‖(a:ℂ)-b‖) :
    ‖1-(a:ℂ)*((a:ℂ)-b)⁻¹‖ = ‖b‖/‖(a:ℂ)-b‖ := by
  have h : 1-(a:ℂ)*((a:ℂ)-b)⁻¹ = -b/((a:ℂ)-b) := by
    field_simp [norm_pos_iff.mp hb]
    ring
  rw [h,norm_div,norm_neg]

theorem x_le (i : Fin h) : ‖d.x i‖ ≤ ‖d.w i‖/d.T := by
  have hi := d.far i
  rw [x,reciprocal8,norm_factor _ (d.T_pos.trans_le hi)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) d.T_pos hi

theorem sum_x : ∑ i, ‖d.x i‖ ≤ d.ω := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.x_le i)).trans ?_
  simp only [ω, div_eq_mul_inv,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right d.far_cost (inv_nonneg.mpr d.T_pos.le)

theorem ξ_le : ‖d.ξ‖ ≤ d.ρ := by
  rw [ξ,ρ,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans d.sum_x) (by positivity)

theorem delta_lower : 1-d.ρ ≤ ‖1-d.ξ‖ := by
  have hn := norm_sub_norm_le (1:ℂ) d.ξ
  rw [norm_one] at hn
  exact (sub_le_sub_left d.ξ_le _).trans hn

theorem delta_upper : ‖1-d.ξ‖ ≤ 1+d.ρ := by
  have hn := norm_sub_le (1:ℂ) d.ξ
  rw [norm_one] at hn
  exact hn.trans (add_le_add_left d.ξ_le _)


theorem delta_pos : 0 < ‖1-d.ξ‖ := by
  linarith [d.ρ_lt_one,d.delta_lower]

theorem x_center : ∑ i, d.x i = (h:ℂ)*d.ξ := by
  have hh : 0 < h := lt_of_lt_of_le (by decide : 0 < 3) d.h_three
  rw [ξ,mul_div_cancel₀ _ (by exact_mod_cast hh.ne' : (h:ℂ) ≠ 0)]

end
end Borcea.Far.FiniteSplit
