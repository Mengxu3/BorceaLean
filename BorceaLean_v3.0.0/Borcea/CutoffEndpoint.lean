import Borcea.Translated
import Borcea.TranslatedQuadratic

/-! # A fixed translation for the large-degree estimate on [9/25, 2] -/
namespace Borcea.Residual

private theorem cutoff_support :
    DoubleSupport (6/100) (8/100) 0 (8/100) (192/1000)
      1 (-1+85/10000) (2/100) 0 := by
  intro R d f hR hdf
  have hd : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith [sq_nonneg f]
  have hw : -(6/100) ≤ R-6/100*d := by linarith
  have hs : (6/100)^2*f^2 ≤ (6/100)^2 := by linarith [sq_nonneg d]
  have hh : 0 ≤ (6/100)^2*f^2 := by positivity
  constructor
  · refine (Translation.quadratic (v := 8/100*d) (by linarith) (by linarith)
      hw hh hs).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hdf,sq_nonneg f]
  · refine (Translation.quadratic (v := 8/100+4/100*d) (by linarith) (by linarith)
      hw hh hs).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hdf,sq_nonneg d,hd.1]

theorem cutoff_endpoint {m : ℕ} (r : Residual m) (hm : 12000 ≤ m)
    (ha : 9/25 ≤ r.a) (hb : r.a ≤ 2)
    (hl : (primitiveMean r.a r.w).re ≤ 3/5*r.a) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval ((6/100:ℝ):ℂ)‖ ≤ 1/100 := by
  have hm' : 12000 ≤ (m:ℝ) := by exact_mod_cast hm
  have h6 : 1/2 ≤ Real.log 6 :=
    (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by norm_num))
  have hlog : ((m:ℝ)+1)*(8/100)*(6-(6:ℝ)⁻¹) ≤ m*Real.log 6 := by
    linarith [mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (m:ℝ))]
  refine (r.translated (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hlog cutoff_support).trans ?_
  have hx : 36/250 ≤ r.a-(primitiveMean r.a r.w).re := by linarith
  have he : Real.exp (-(30:ℝ)) ≤ 1/200 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h₂ := mul_le_mul (Real.add_one_le_exp 15) (Real.add_one_le_exp 15)
      (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add,show (15:ℝ)+15=30 by norm_num] at h₂
    linarith
  rw [show (1:ℝ)/100 = 2*(1/200) by norm_num]
  refine mul_le_mul (by linarith) (le_trans (Real.exp_le_exp.mpr ?_) he)
    (Real.exp_pos _).le (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (m:ℝ)+1)]
end Borcea.Residual
