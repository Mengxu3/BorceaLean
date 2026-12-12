import Borcea.Remaining

/-!
# Lower bound for the second moment beyond radius one

Multiplying through by the weight ‖w i‖ lets us treat a critical point
at the origin without dividing by zero. Here r = ‖q‖ and x = Re q,
where q is a critical reciprocal. The terms a*x-1 and a*r²-x are
the two weighted real parts in the second estimate of §10.
-/

open Finset
namespace Borcea.Residual
noncomputable section

private theorem weighted_real {a r x Z : ℝ} (ha : 1 < a) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hx : |x| ≤ r) (hZ : 0 ≤ Z)
    (hp : 1-a*r ≤ Z*r) (he : 1-a*x ≤ Z*r) :
    (1-1/a)*(Z-(a*r^2-x)) ≤ 2*(Z+(a*x-1)) := by
  have ha' : 0 < a := by linarith
  have ht : 0 < 1-1/a := sub_pos.mpr ((div_lt_one ha').mpr ha)
  have hv : 0 ≤ Z+(a*x-1) := by
    linarith only [he,mul_le_of_le_one_right hZ hr']
  rcases le_total r (1/a) with h | h
  · have hb : Z-(a*r^2-x) ≤ 2*Z := by
      linarith only [(abs_le.mp hx).2,mul_le_mul_of_nonneg_left hp hr,
        mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr' (n:=2)) hZ]
    have hc : (1-1/a)*Z ≤ Z+(a*x-1) := by
      linarith only [he,mul_le_mul_of_nonneg_left h hZ]
    linarith only [hc,mul_le_mul_of_nonneg_left hb ht.le]
  · have hb : 0 ≤ a*r-1 := by
      rw [div_le_iff₀ ha'] at h
      linarith
    have hc : 0 ≤ r+x := by linarith only [(abs_le.mp hx).1]
    have hd : Z-(a*r^2-x) ≤ 2*(Z+(a*x-1)) := by
      linarith only [mul_nonneg hb hc,mul_le_mul_of_nonneg_left he
        (by linarith : 0 ≤ 2-r),mul_nonneg hZ (sq_nonneg (1-r))]
    apply (mul_le_mul_of_nonneg_left hd ht.le).trans
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

variable {m : ℕ} (r : Residual m)

private theorem weighted_reciprocal (ha : 1 < r.a) (i : Fin m) :
    let q := reciprocal8 r.a r.w i
    (1-1/r.a)*(‖r.w i‖-(r.a*‖q‖^2-q.re)) ≤ 2*(‖r.w i‖+(r.a*q.re-1)) := by
  intro q
  apply weighted_real ha (norm_nonneg _) (primitive_reciprocal_le r.closed i)
    (Complex.abs_re_le_norm _) (norm_nonneg _)
  · have h := norm_sub_norm_le (1:ℂ) ((r.a:ℂ)*reciprocal8 r.a r.w i)
    rw [norm_one,norm_mul,Complex.norm_of_nonneg r.pos.le,primitive_far_factor r.closed] at h
    exact h
  · have h := Complex.re_le_norm (1-(r.a:ℂ)*reciprocal8 r.a r.w i)
    rw [Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul,primitive_far_factor r.closed] at h
    exact h

/-- Keeping the real part of the mean gives a slightly stronger bound. -/
theorem radial_lower_large' (ha : 1 < r.a) :
    (1+(primitiveMean r.a r.w).re-2*r.a*(primitiveMean r.a r.w).re/(1-1/r.a))/r.a ≤
      (∑ i, ‖reciprocal8 r.a r.w i‖^2)/(m:ℝ) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
  have he : (∑ i,(reciprocal8 r.a r.w i).re) = (m:ℝ)*(primitiveMean r.a r.w).re := by
    have h : ∑ i, reciprocal8 r.a r.w i = (m:ℂ)*primitiveMean r.a r.w := by
      rw [primitiveMean,mul_div_cancel₀ _ hm']
    rw [← Complex.re_sum,h,Complex.mul_re]
    simp
  have hs := sum_le_sum (s:=univ) fun i _ => r.weighted_reciprocal ha i
  simp only [← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,he] at hs
  have ht : 0 < 1-1/r.a := sub_pos.mpr ((div_lt_one r.pos).mpr ha)
  have hw := mul_le_mul_of_nonneg_left r.sum_norm
    (show 0 ≤ 1+1/r.a by have := r.pos; positivity)
  rw [div_le_div_iff₀ r.pos hm,sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add',
    ← sub_le_iff_le_add,le_div_iff₀ ht]
  linarith only [hs,hw]

theorem radial_lower_large (ha : 1 < r.a) :
    (1-2*r.a*(primitiveMean r.a r.w).re/(1-1/r.a))/r.a ≤
      (∑ i, ‖reciprocal8 r.a r.w i‖^2)/(m:ℝ) := by
  have h : 0 ≤ (primitiveMean r.a r.w).re := by
    linarith only [r.mean_disk,mul_nonneg r.pos.le
      (add_nonneg (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]
  exact (div_le_div_of_nonneg_right (sub_le_sub (le_add_of_nonneg_right h) le_rfl) r.pos.le).trans
    (r.radial_lower_large' ha)

end
end Borcea.Residual
