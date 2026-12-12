import Borcea.TranslatedCompression
import Borcea.TranslatedSupport

/-! # The translated product inequality

A single pair of supports applies to all the roots other than the
selection. No lower bound on their distances to the endpoint is required.
-/

namespace Borcea.Residual
noncomputable section
open Translation
variable {m : ℕ} (r : Residual m) {z H x y X C t L u v : ℝ}

private theorem translated_log
    (hH : 2 ≤ H) (hX : 0 ≤ X) (hxy : x^2+y^2 ≤ X^2)
    (hC₀ : X*r.a-x*r.a/2 ≤ C) (hC₁ : C ≤ 3*H*X/2-X*r.a-x*r.a/2)
    (hlog : ((m:ℝ)+1)*X*(H-H⁻¹) ≤ m*Real.log H) :
    ((m:ℝ)+1)*(x*(r.a-(primitiveMean r.a r.w).re)+y*(primitiveMean r.a r.w).im) -
      x*(r.a+(∑ i, r.y i).re) - y*(∑ i, r.y i).im - (∑ i, excess x y X C (r.y i)) ≤
        ∑ j, Real.log ‖(r.a:ℂ)-r.w j‖ := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have he := critical_centroid_mul8 r.positive_degree _ _ _ r.factors
  have hr : ((m:ℝ)+1)*(∑ j, r.w j).re = m*(r.a+(∑ i, r.y i).re) := by
    simpa [Complex.mul_re] using congrArg Complex.re he
  have hi : ((m:ℝ)+1)*(∑ j, r.w j).im = m*(∑ i, r.y i).im := by
    simpa [Complex.mul_im] using congrArg Complex.im he
  have hq : (∑ j, reciprocal8 r.a r.w j) = (m:ℂ)*primitiveMean r.a r.w := by
    rw [primitiveMean, mul_div_cancel₀ _ (by exact_mod_cast r.positive_degree.ne')]
  have hqr : (∑ j, reciprocal8 r.a r.w j).re = m*(primitiveMean r.a r.w).re := by
    simpa [Complex.mul_re] using congrArg Complex.re hq
  have hqi : (∑ j, reciprocal8 r.a r.w j).im = m*(primitiveMean r.a r.w).im := by
    simpa [Complex.mul_im] using congrArg Complex.im hq
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    critical (r.w j) hm.le r.pos.le (r.closed j) hH hX hxy hC₁ hlog)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Complex.re_sum, ← Complex.im_sum] at hc
  have hcomp := compression r (y := y) hX hC₀
  unfold reciprocal8 at hqr hqi
  apply le_of_mul_le_mul_left _ hm
  linear_combination hc + hcomp + x*hr + y*hi + ((m:ℝ)+1)*x*hqr - ((m:ℝ)+1)*y*hqi

/-- A comparison for an arbitrary complex endpoint once the two
supports have been summed in suitable coordinates. -/
theorem translated_of_sum {w : ℂ}
    (hH : 2 ≤ H) (hX : 0 ≤ X) (hxy : x^2+y^2 ≤ X^2)
    (hC₀ : X*r.a-x*r.a/2 ≤ C) (hC₁ : C ≤ 3*H*X/2-X*r.a-x*r.a/2)
    (hlog : ((m:ℝ)+1)*X*(H-H⁻¹) ≤ m*Real.log H)
    (hs : (∏ i, ‖w-r.y i‖) ≤
      Real.exp (t*((m:ℝ)+1-r.a) - (x*(∑ i, r.y i).re+y*(∑ i, r.y i).im) +
        m*L - u - ∑ i, excess x y X C (r.y i))) :
    endpointPi9 r.a r.w * (∏ i, ‖w-r.y i‖) ≤
      Real.exp (t*((m:ℝ)+1-r.a) + r.a*x + m*L - u -
        ((m:ℝ)+1)*(x*(r.a-(primitiveMean r.a r.w).re)+y*(primitiveMean r.a r.w).im)) := by
  have hp : endpointPi9 r.a r.w = Real.exp (-(∑ j, Real.log ‖(r.a:ℂ)-r.w j‖)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, endpointPi9]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le (r.closed j)), reciprocal8, norm_inv]
  rw [hp]
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [r.translated_log hH hX hxy hC₀ hC₁ hlog]

/-- Without the selected factor. This also applies at z = a. -/
theorem translated_other
    (hH : 2 ≤ H) (hX : 0 ≤ X) (hxy : x^2+y^2 ≤ X^2)
    (hC₀ : X*r.a-x*r.a/2 ≤ C) (hC₁ : C ≤ 3*H*X/2-X*r.a-x*r.a/2)
    (hlog : ((m:ℝ)+1)*X*(H-H⁻¹) ≤ m*Real.log H)
    (hs : DoubleSupport z x y X C t L u v) :
    endpointPi9 r.a r.w * (∏ i, ‖(z:ℂ)-r.y i‖) ≤
      Real.exp (t*((m:ℝ)+1-r.a) + r.a*x + m*L - u -
        ((m:ℝ)+1)*(x*(r.a-(primitiveMean r.a r.w).re)+y*(primitiveMean r.a r.w).im)) :=
  r.translated_of_sum hH hX hxy hC₀ hC₁ hlog (support r hs)

/-- Product estimate at any real endpoint to the left of the selection. -/
theorem translated (hz : z ≤ r.a)
    (hH : 2 ≤ H) (hX : 0 ≤ X) (hxy : x^2+y^2 ≤ X^2)
    (hC₀ : X*r.a-x*r.a/2 ≤ C) (hC₁ : C ≤ 3*H*X/2-X*r.a-x*r.a/2)
    (hlog : ((m:ℝ)+1)*X*(H-H⁻¹) ≤ m*Real.log H)
    (hs : DoubleSupport z x y X C t L u v) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ ≤
      (r.a-z) * Real.exp (t*((m:ℝ)+1-r.a) + r.a*x + m*L - u -
        ((m:ℝ)+1)*(x*(r.a-(primitiveMean r.a r.w).re)+y*(primitiveMean r.a r.w).im)) := by
  rw [target_eval_product9, norm_mul, norm_prod, norm_sub_rev (z:ℂ), ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hz), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (r.translated_other hH hX hxy hC₀ hC₁ hlog hs)
    (sub_nonneg.mpr hz)

end
end Borcea.Residual
