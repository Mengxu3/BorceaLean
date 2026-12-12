import Borcea.NearGaussian

/-! Numerical Gaussian and exponential bounds for large values of ma². -/
open Real MeasureTheory Set
namespace Borcea
noncomputable section

theorem gaussian_scale {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) :
    (116/100*m) * (∫ x in (0:ℝ)..c, |x-65/100/√m| * exp (-(m*(46/100))*x^2)) ≤
      78/100 := by
  have h := gaussian_shift (u := c) (by positivity : 0 < m*(46/100))
    (by positivity : 0 ≤ 65/100/√m) hc
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hp := Real.sqrt_pos.mpr hm
  have he : 26/10 ≤ √m * √(π/(m*(46/100))) := by
    rw [← Real.sqrt_mul hm.le, ← mul_div_assoc, mul_div_mul_left _ _ hm.ne',
      Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [Real.pi_gt_d2]
  have hd : m * ((2*(m*(46/100)))⁻¹ - 65/100/√m*(√(π/(m*(46/100)))/2) + (65/100/√m)^2) =
      100/92-65/200*(√m * √(π/(m*(46/100)))) + (65/100)^2 := by
    have hh := Real.sq_sqrt hm.le
    field_simp
    rw [hh]
    ring_nf
    rw [hh]
    ring
  rw [mul_assoc,hd]
  linarith only [he]

theorem gaussian_drop {s : ℝ} (hs : 256 ≤ s) :
    s*exp (-(37/1000)*s) ≤ 8/100 ∧ exp (-(37/1000)*s) ≤ 1/1000 := by
  have hh : 26/10 ≤ exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 26/10) hh 8
  rw [← exp_nat_mul] at he
  norm_num at he
  have hd := mul_le_mul he (Real.add_one_le_exp (37/1000*s-8)) (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hd
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _), inv_le_iff_one_le_mul₀ (exp_pos _)]
  constructor <;> linarith only [hd,hs]

theorem gaussian_choice {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (hu : a ≤ 9/25)
    (hs : 256 ≤ m*a^2) : 0 ≤ 65/100/√m ∧ 65/100/√m ≤ a ∧ 65/100/√m ≤ 15/1000 := by
  have hp := Real.sqrt_pos.mpr hm
  have h : 16 ≤ √m*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm.le]
    linarith
  have ht : 65/100/√m ≤ (65/100/16)*a := by
    rw [div_le_iff₀ hp]
    linarith
  exact ⟨by positivity,by linarith,by linarith⟩

end
end Borcea
