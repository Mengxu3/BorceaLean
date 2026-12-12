import Borcea.CutoffScale

/-! Two ranges of the same radial inequality, with no lower bound
on the real part of the mean other than nonnegativity. -/
namespace Borcea.Residual
open Real Set
noncomputable section
variable {m : ℕ} (r : Residual m)

theorem cutoff_decay {x g : ℝ} (hx : 0 ≤ x) (hx' : x ≤ r.a)
    (hv : g*(2*(1+2*x/3)) ≤ x^2)
    (hl : 2*g*(1+x)^2 ≤ x*(r.a-x)) :
    ‖endpointF9 r.a r.w x‖ ≤ exp (-(r.energy*g)) := by
  have hp := r.pos
  have hv0 : 0 ≤ radialMoment r.a r.w := div_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hl0 : 0 ≤ (primitiveMean r.a r.w).re := by
    linarith only [r.mean_disk,mul_nonneg hp.le (add_nonneg
      (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]
  have h1 : radialMoment r.a r.w*g ≤ radialMoment r.a r.w*x^2 / (2*(1+2*x/3)) := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hv hv0
  have h2 : 2*(primitiveMean r.a r.w).re/r.a*g ≤
      (primitiveMean r.a r.w).re*x*(1-x/r.a)/(1+x)^2 := by
    rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hl hl0]
  refine (radial_third r.positive_degree hp r.closed r.sum_norm hx hx').trans (exp_le_exp.mpr ?_)
  rw [energy,mul_assoc (m:ℝ) _ g,add_mul,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))

theorem cutoff_initial (ha : 9/25 ≤ r.a) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 12/100) :
    ‖endpointF9 r.a r.w x‖ ≤ exp (-(r.energy*(46/100))*x^2) := by
  rw [neg_mul,mul_assoc]
  apply r.cutoff_decay hx (by linarith)
  · linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg x),sq_nonneg x]
  · have h : (1+x)^2 ≤ (112/100)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have he := mul_le_mul (mul_le_mul_of_nonneg_left hx' hx) h (sq_nonneg _) (by positivity)
    nlinarith only [he,mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left ha hx,hx]

theorem cutoff_tail (ha : 9/25 ≤ r.a) (hb : r.a ≤ 2) {x : ℝ}
    (hx : 12/100 ≤ x) (hx' : x ≤ r.a-6/100) :
    ‖endpointF9 r.a r.w x‖ ≤ exp (-(r.energy*(1/200))) := by
  have hx0 : 0 ≤ x := by linarith
  apply r.cutoff_decay hx0 (by linarith)
  · linarith only [mul_le_mul_of_nonneg_left hx hx0,hx]
  · rcases le_total x (3/10) with hu|hu
    · nlinarith only [mul_le_mul_of_nonneg_left ha hx0, hx, hu,
        mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]
    · have hx2 : x ≤ 2 := by linarith
      linarith only [mul_le_mul_of_nonneg_left hx' hx0, hu,
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx2)]

theorem cutoff_small_exp (hb : r.a ≤ 2) (hm : 12000 ≤ m) :
    ((m:ℝ)+1)*exp (-(r.energy*(1/200))) ≤ 1/100 := by
  have ht : (12000:ℝ) ≤ m := by exact_mod_cast hm
  have h0 := r.energy_lower hb
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (by linarith [Real.exp_one_gt_d9] : (27:ℝ)/10 ≤ exp 1) 14
  rw [← exp_nat_mul] at h1
  norm_num at h1
  have he := mul_le_mul h1 (add_one_le_exp (r.energy*(1/200)-14)) (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at he
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [he,h0,ht]
end
end Borcea.Residual
