import Borcea.Remaining
import Borcea.Radial
import Borcea.Kernel

/-! The two Gaussian comparison intervals in Section 9. -/
open Real MeasureTheory Set
namespace Borcea.Residual
noncomputable section
variable {m : ℕ} (r : Residual m)

private theorem scale_third (ha : r.a ≤ 9/25) {x V : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ r.a) (hv : 0 ≤ V)
    (hs : V ≤ x^2 / (2*(1+2*x/3)))
    (ht : 2*V ≤ x*(r.a-x)/(1+x)^2) :
    ‖endpointF9 r.a r.w x‖ ≤ exp (-(m:ℝ)*V) := by
  have hp := r.pos
  have hν := radial_moment_lower r.positive_degree hp (by nlinarith) r.closed r.sum_norm
  have hl : 0 ≤ (primitiveMean r.a r.w).re := by
    have hh := r.mean_disk
    linarith only [hh,mul_nonneg hp.le (add_nonneg (sq_nonneg (primitiveMean r.a r.w).re)
      (sq_nonneg (primitiveMean r.a r.w).im))]
  refine (radial_third r.positive_degree hp r.closed r.sum_norm hx hu).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by simp)))
  have h₁ := mul_le_mul_of_nonneg_left hs ((le_max_left _ _).trans hν)
  have h₂ := mul_le_mul_of_nonneg_left ht (div_nonneg hl hp.le)
  have h₃ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hν) hv
  rw [show (primitiveMean r.a r.w).re/r.a * (x*(r.a-x)/(1+x)^2) =
    (primitiveMean r.a r.w).re*x*(1-x/r.a)/(1+x)^2 by field_simp] at h₂
  rw [← mul_div_assoc] at h₁
  linarith only [h₁,h₂,h₃]

theorem near_gaussian_bound (ha : r.a ≤ 9/25) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ r.a/3) :
    ‖endpointF9 r.a r.w x‖ ≤ exp (-(m:ℝ)*(46/100*x^2)) := by
  have hp := r.pos
  apply r.scale_third ha hx (by linarith) (by positivity)
  · rw [le_div_iff₀ (by positivity)]
    have hh : 46/100 * (2*(1+2*x/3)) ≤ 1 := by linarith
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x)]
  · rw [le_div_iff₀ (by positivity)]
    have he : (1+x)^2 ≤ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg x),
      mul_le_mul_of_nonneg_left hu hx,sq_nonneg x]

theorem near_tail_bound (ha : r.a ≤ 9/25) {x : ℝ} (hx : r.a/3 ≤ x)
    (hu : x ≤ 85/100*r.a) :
    ‖endpointF9 r.a r.w x‖ ≤ exp (-(m:ℝ)*(37/1000*r.a^2)) := by
  have hp := r.pos
  have hx' : 0 ≤ x := by linarith
  apply r.scale_third ha hx' (by linarith) (by positivity)
  · rw [le_div_iff₀ (by positivity)]
    have hh : 37/1000 * (2*(1+2*x/3)) ≤ 1/9 := by linarith
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg r.a),
      pow_le_pow_left₀ (by positivity) hx 2]
  · rw [le_div_iff₀ (by positivity)]
    have he : (1+x)^2 ≤ 171/100 := by nlinarith
    have ht : (r.a-x)*x ≥ 1275/10000*r.a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ x-15/100*r.a)]
    linarith only [ht,mul_le_mul_of_nonneg_right he (sq_nonneg r.a),sq_nonneg r.a]

theorem near_kernel_envelope (hmu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    {h x C : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hh : 0 ≤ h) (hh' : h < 1)
    (hc : 1 ≤ C*(1-x)*(1-h)) :
    partsK r.a r.w 0 h x ≤ C*(m:ℝ) := by
  have hs := ((Complex.re_le_norm _).trans hmu).trans (by norm_num : (9:ℝ)/10 ≤ 1)
  have ht : 1+x*h+(x+h)*(primitiveMean r.a r.w).re ≤
      C*((1-x^2)*(1-h^2)) := by
    linarith only [mul_le_mul_of_nonneg_left hs (add_nonneg hx hh),
      mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1+x)*(1+h))]
  have he : 0 < (1-x^2)*(1-h^2) := mul_pos (by nlinarith) (by nlinarith)
  refine (partsK_zero r.positive_degree r.closed hx hx' hh hh').trans ((div_le_iff₀ he).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m)]
end
end Borcea.Residual
