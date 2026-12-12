import Borcea.TurnKernel
import Borcea.Remaining

/-! The primitive comparison along a line in any unit direction. -/
open Polynomial MeasureTheory
namespace Borcea.Seven.Turn
noncomputable section

variable {m : ℕ} (r : Residual m) {b : ℂ}

def factors (r : Residual m) (b : ℂ) (i : Fin m) := b * reciprocal8 r.a r.w i

theorem unit_factors (hb : ‖b‖ = 1) (i : Fin m) : ‖factors r b i‖ ≤ 1 := by
  rw [factors,norm_mul,hb,one_mul]
  exact primitive_reciprocal_le r.closed i

theorem mean_real (b : ℂ) :
    (b*primitiveMean r.a r.w).re = (∑ i, (factors r b i).re) / (m:ℝ) := by
  unfold primitiveMean factors
  rw [← mul_div_assoc,Finset.mul_sum,← Complex.ofReal_natCast,
    Complex.div_ofReal_re,Complex.re_sum]

private theorem line_deriv (b : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ =>
      -(targetPolynomial r.a r.y).eval ((r.a : ℂ) - (t : ℂ)*b) /
        (targetPolynomial r.a r.y).derivative.eval (r.a : ℂ))
      (b*L (factors r b) x) x := by
  let p := targetPolynomial r.a r.y
  have hs : HasDerivAt (fun z : ℂ => (r.a : ℂ) - z*b) (-b) (x : ℂ) := by
    simpa using ((hasDerivAt_id' (x : ℂ)).mul_const b).const_sub (r.a : ℂ)
  have hc := (p.hasDerivAt ((r.a : ℂ) - (x : ℂ)*b)).comp (x : ℂ) hs
  have hr := (hc.fun_neg.mul_const (p.derivative.eval (r.a : ℂ))⁻¹).comp_ofReal
  have he : L (factors r b) x =
      p.derivative.eval ((r.a : ℂ) - (x:ℂ)*b) / p.derivative.eval (r.a:ℂ) := by
    have hne := primitive_difference_ne r.closed
    apply (eq_div_iff (derivative_at_centre_ne9 _ _ _ _ r.factors hne)).mpr
    rw [mul_comm,derivative_eval_product9 _ _ _ r.factors,
      derivative_eval_product9 _ _ _ r.factors,mul_assoc]
    unfold L factors reciprocal8
    simp_rw [← mul_assoc (x:ℂ) b]
    rw [reciprocal_product _ _ _ hne]
  rw [he]
  simp only [div_eq_mul_inv]
  convert hr using 1
  ring

theorem line_norm (hb : ‖b‖ = 1) (X : ℝ) :
    ((m:ℝ)+1)*‖∫ x in (0:ℝ)..X, L (factors r b) x‖ =
      endpointPi9 r.a r.w * ‖(targetPolynomial r.a r.y).eval ((r.a:ℂ)-(X:ℂ)*b)‖ := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=X) (fun x _ => line_deriv r b x)
    ((continuous_const.mul (contL (factors r b))).intervalIntegrable 0 X)
  rw [intervalIntegral.integral_const_mul,Complex.ofReal_zero,zero_mul,sub_zero,
    target_eval_target9,neg_zero,zero_div,sub_zero] at hi
  have he := congrArg norm hi
  rw [norm_mul,hb,one_mul,norm_div,norm_neg,derivative_eval_product9 _ _ _ r.factors,
    degree_norm,norm_prod] at he
  rw [he,endpointPi_eq_inv9]
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹) *
        ((∏ j, ‖(r.a : ℂ) - r.w j‖)⁻¹ *
          ‖(targetPolynomial r.a r.y).eval ((r.a:ℂ)-(X:ℂ)*b)‖) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]

private theorem parts (q : Fin m → ℂ) (X : ℝ) :
    (1:ℂ) = L q X + (∫ x in (0:ℝ)..X, (x:ℂ)*H q x) +
      (∑ i, q i)*(∫ x in (0:ℝ)..X, L q x) := by
  have hi : Continuous (fun x : ℝ => (∑ i, q i)*L q x) := continuous_const.mul (contL q)
  have hj : Continuous (fun x : ℝ => (x:ℂ)*H q x) := Complex.continuous_ofReal.mul (contH q)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=X) (fun x _ => derivL q x) ((hi.add hj).neg.intervalIntegrable 0 X)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add
    (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,show L q 0 = 1 by simp [L]] at he
  linear_combination he

theorem comparison (hb : ‖b‖ = 1) {X : ℝ} (hX : 0 ≤ X) :
    1 ≤ ‖L (factors r b) X‖ +
      (∫ x in (0:ℝ)..X, m*x*(‖H (factors r b) x‖/(m:ℝ))) +
      m*‖primitiveMean r.a r.w‖ *
      (endpointPi9 r.a r.w * ‖(targetPolynomial r.a r.y).eval ((r.a:ℂ)-(X:ℂ)*b)‖) /
      ((m:ℝ)+1) := by
  let q := factors r b
  have hm : (0:ℝ) < m := by exact_mod_cast r.positive_degree
  have hi : ‖∫ x in (0:ℝ)..X, (x:ℂ)*H q x‖ ≤
      ∫ x in (0:ℝ)..X, m*x*(‖H q x‖/(m:ℝ)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hX
    · filter_upwards with x hx
      rw [norm_mul,Complex.norm_of_nonneg hx.1.le]
      apply le_of_eq
      field_simp
    · exact Continuous.intervalIntegrable
        ((continuous_const.mul continuous_id').mul ((contH q).norm.div_const _)) _ _
  have hs : ‖∑ i, q i‖ = m*‖primitiveMean r.a r.w‖ := by
    unfold q factors primitiveMean
    rw [← Finset.mul_sum,norm_mul,hb,one_mul,norm_div,Complex.norm_natCast]
    field_simp
  rw [← line_norm r hb]
  calc
    1 = ‖L q X + (∫ x in (0:ℝ)..X, (x:ℂ)*H q x) +
        (∑ i, q i)*(∫ x in (0:ℝ)..X, L q x)‖ := by rw [← parts,norm_one]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl hi)) ?_)
      rw [norm_mul,hs]
      unfold q
      apply le_of_eq
      field_simp

end
end Borcea.Seven.Turn
