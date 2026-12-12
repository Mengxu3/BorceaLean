import Borcea.Kernel

/-!
# Logarithmic estimates up to the first unit of the exterior ray

Tangents to the logarithm at one and at four suffice. In particular,
the proof of the ratio bound does not require differentiating it.
-/

namespace Borcea.Exterior
noncomputable section
open Real
variable {x t : ℝ}

private theorem log_four : 138/100 ≤ log 4 ∧ log 4 ≤ 14/10 := by
  have h : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

private theorem log_lower (hx : 0 ≤ x) : x/(1+x) ≤ log (1+x) := by
  have hp : 0 < 1+x := by positivity
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hh
  have he : x/(1+x) = 1-(1+x)⁻¹ := by field_simp <;> ring
  linarith

theorem short_log (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    x ≤ 2*log (1+x) ∧ t*(log (1+x)-x/(1+x)) ≤ x/(1+x)^2 := by
  have hp : 0 < 1+x := by positivity
  constructor
  · have hh : x/2 ≤ x/(1+x) := div_le_div_of_nonneg_left hx hp (by linarith)
    linarith [log_lower hx]
  · have hg : log (1+x) ≤ x := by linarith [log_le_sub_one_of_pos hp]
    refine (mul_le_mul ht' (sub_le_sub_right hg _) (sub_nonneg.mpr (log_lower hx))
      (by norm_num)).trans ?_
    have hq : 1/2*(x-x/(1+x)) ≤ x/(1+x)^2 := by
      field_simp
      linarith [mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hx' (sq_nonneg x)]
    linarith

theorem long_log (hx : 0 ≤ x) (hx' : x ≤ 3) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    46/100*x ≤ log (1+x) ∧ t*(log (1+x)-x/(1+x)) ≤ 7/4*(x/(1+x)^2) := by
  have hp : 0 < 1+x := by positivity
  constructor
  · rcases le_total x (27/23) with hl|hu
    · refine le_trans ?_ (log_lower hx)
      rw [le_div_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left hl hx]
    · have hh := Real.log_le_sub_one_of_pos (show 0 < 4/(1+x) by positivity)
      rw [Real.log_div (by norm_num) hp.ne'] at hh
      have he : 4/(1+x) ≤ 1+138/100-46/100*x := by
        rw [div_le_iff₀ hp]
        linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx')]
      linarith [log_four.1]
  · rcases le_total x 1 with hl|hu
    · linarith [(short_log hx hl ht ht').2,show 0 ≤ x/(1+x)^2 by positivity]
    have hh := Real.log_le_sub_one_of_pos (show 0 < (1+x)/4 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at hh
    have hg : log (1+x) ≤ 65/100+x/4 := by linarith [log_four.2]
    refine (mul_le_mul ht' (sub_le_sub_right hg _) (sub_nonneg.mpr (log_lower hx))
      (by norm_num)).trans ?_
    have hr : (65/100+x/4)*(1+x)^2 ≤ x*(1+x)+7/2*x := by
      linarith only [hx',mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx'))
        (show 0 ≤ x/4+23/20 by positivity)]
    field_simp
    linarith only [hr]

end
end Borcea.Exterior
