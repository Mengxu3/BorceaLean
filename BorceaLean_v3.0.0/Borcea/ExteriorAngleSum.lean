import Borcea.ExteriorReduce
import Borcea.Remaining

/-! The directional inequality summed with the critical radii. -/
namespace Borcea.Exterior
open Real
noncomputable section

private theorem norm_re_lower (q : ℂ) (x : ℝ) :
    1-x*q.re ≤ ‖1-(x:ℂ)*q‖ := by
  simpa only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using Complex.re_le_norm (1-(x:ℂ)*q)

private theorem angular_point {q : ℂ} (hp : 0 < ‖q‖) (hq : ‖q‖ ≤ 1)
    {y h t W : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hw : 0 ≤ W) (he : ‖q-(t:ℂ)‖ = W*‖q‖)
    (hunit : ∀ j : ℝ, -1 ≤ j → j ≤ 1 →
      (1-y^2)*(1-h^2)/((1-y*j)*(1-h*j)) ≤ 1+y*h+(y+h)*direction j t+t^2/2) :
    ‖q*(q-t)‖ / (‖1-(y:ℂ)*q‖*‖1-(h:ℂ)*q‖) * ((1-y^2)*(1-h^2)) ≤
    W*(1+y*h+t^2/2)+(y+h)*(q.re-t) := by
  have hd : ‖q-(t:ℂ)‖^2 = ‖q‖^2-2*t*q.re+t^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  obtain ⟨hx,hx'⟩ := abs_le.mp (Complex.abs_re_le_norm q)
  have ha := angle_reduction hy hy' hh hh' hp hq ht ht' hx hx' (norm_nonneg _) hd hunit
  have hj : W*‖q‖*((q.re-t)/‖q-(t:ℂ)‖) = q.re-t := by
    rw [← he]
    by_cases hv : ‖q-(t:ℂ)‖ = 0
    · have hq' : q = (t:ℂ) := sub_eq_zero.mp (norm_eq_zero.mp hv)
      rw [hq',Complex.ofReal_re,sub_self]
      simp
    exact mul_div_cancel₀ _ hv
  have hq' := hx'.trans hq
  have h₁ : 0 < 1-y*q.re := by nlinarith
  have h₂ : 0 < 1-h*q.re := by nlinarith
  have hv := mul_le_mul (norm_re_lower q y) (norm_re_lower q h) h₂.le (norm_nonneg _)
  have hw' : 0 ≤ (1-y^2)*(1-h^2) := mul_nonneg (by nlinarith) (by nlinarith)
  rw [div_mul_eq_mul_div]
  refine (div_le_div₀ (mul_nonneg (norm_nonneg _) hw') le_rfl (mul_pos h₁ h₂) hv).trans ?_
  rw [norm_mul, he, show ‖q‖*(W*‖q‖)*((1-y^2)*(1-h^2)) =
    W*(‖q‖^2*((1-y^2)*(1-h^2))) by ring, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ha hw).trans ?_
  linarith only [congrArg (fun x : ℝ => (y+h)*x) hj]

variable {m : ℕ} (r : Residual m)

private theorem radial_shift (i : Fin m) :
    ‖reciprocal8 r.a r.w i - ((1/r.a:ℝ):ℂ)‖ =
      1/r.a * ‖r.w i‖ * ‖reciprocal8 r.a r.w i‖ := by
  have hp := r.pos
  have hn : (r.a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : reciprocal8 r.a r.w i - ((1/r.a:ℝ):ℂ) =
      -((1/r.a:ℝ):ℂ)*(1-(r.a:ℂ)*reciprocal8 r.a r.w i) := by
    push_cast
    field_simp
    ring
  rw [he,norm_mul,norm_neg,Complex.norm_of_nonneg (by positivity),
    primitive_far_factor r.closed i,mul_assoc]

theorem K_refined_of_unit (ha : 2 ≤ r.a) {y h : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 9/10)
    (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hunit : ∀ j : ℝ, -1 ≤ j → j ≤ 1 →
      (1-y^2)*(1-h^2)/((1-y*j)*(1-h*j)) ≤ 1+y*h+(y+h)*direction j (1/r.a)+(1/r.a)^2/2) :
    partsK r.a r.w (1/r.a) h y ≤ ((m:ℝ)/r.a)*
      ((1+y*h+(y+h)*(r.a*(primitiveMean r.a r.w).re-1)+(1/r.a)^2/2)/((1-y^2)*(1-h^2))) := by
  have hp := r.pos
  have hs : 0 < (1-y^2)*(1-h^2) := mul_pos (by nlinarith) (by nlinarith)
  have ht : 1/r.a ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ha
  have hb (i : Fin m) : 0 < ‖reciprocal8 r.a r.w i‖ :=
    norm_pos_iff.mpr (inv_ne_zero (primitive_difference_ne r.closed i))
  have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    angular_point (hb i) (primitive_reciprocal_le r.closed i) hy hy' hh hh'
      (by positivity) ht (by positivity) (radial_shift r i) hunit)
  rw [← mul_div_assoc,le_div_iff₀ hs,partsK,Finset.sum_mul]
  refine hk.trans ?_
  have hmean : (∑ i, (reciprocal8 r.a r.w i).re) = (m:ℝ)*(primitiveMean r.a r.w).re := by
    have hm : (m:ℂ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
    rw [← Complex.re_sum, primitiveMean]
    have he := congrArg Complex.re (mul_div_cancel₀ (∑ i, reciprocal8 r.a r.w i) hm)
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at he
    exact he.symm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,hmean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    r.sum_norm (show 0 ≤ 1/r.a by positivity)) (by positivity)) le_rfl).trans ?_
  apply le_of_eq
  field_simp
  ring

end
end Borcea.Exterior
