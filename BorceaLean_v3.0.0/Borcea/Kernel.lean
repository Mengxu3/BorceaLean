import Borcea.Parts

/-!
# Bounds for the kernels in the integration by parts

The quantities in `Borcea.Parts` are sums. These inequalities include
the corresponding factor m. The weighted estimate uses the reverse
triangle inequality directly and permits a zero critical point.
-/

namespace Borcea
noncomputable section

variable {m : ℕ} {a h x t : ℝ} {w : Fin m → ℂ}

private theorem kernel_mean (hm : 0 < m) (a : ℝ) (w : Fin m → ℂ) :
    (∑ j, reciprocal8 a w j) = (m : ℂ) * primitiveMean a w := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [primitiveMean, mul_div_cancel₀ _ hm']

private theorem kernel_mean_re (hm : 0 < m) (a : ℝ) (w : Fin m → ℂ) :
    (∑ j, (reciprocal8 a w j).re) = (m : ℝ) * (primitiveMean a w).re := by
  rw [← Complex.re_sum, kernel_mean hm, Complex.mul_re]
  simp

private theorem factor_lower {q : ℂ} (hq : ‖q‖ ≤ 1) (hx : 0 ≤ x) :
    1-x ≤ ‖1-(x : ℂ)*q‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((x : ℂ)*q)
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hx] at h
  linarith only [h, mul_le_of_le_one_right hx hq]

private theorem factor_bound {q : ℂ} (hq : ‖q‖ ≤ 1) (hx : 0 ≤ x) (hx' : x < 1) :
    1-x^2 ≤ (1+x*q.re) * ‖1-(x : ℂ)*q‖ := by
  have hrs := (Complex.abs_re_le_norm q).trans hq
  have hp : 0 ≤ 1+x*q.re := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hrs).1 hx]
  have he := Complex.re_le_norm (1-(x : ℂ)*q)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at he
  have hs : q.re^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hrs 2
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg x)])
    (mul_le_mul_of_nonneg_left he hp)

private theorem kernel_point {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hx : 0 ≤ x) (hx' : x < 1) (hh : 0 ≤ h) (hh' : h < 1)
    {U : ℝ} (hu : ‖q*(q-t)‖ ≤ U) :
    ‖q*(q-t)‖ / (‖1-(x : ℂ)*q‖ * ‖1-(h : ℂ)*q‖) *
      ((1-x^2)*(1-h^2)) ≤ U*(1+x*h+(x+h)*q.re) := by
  have fx := factor_bound hq hx hx'
  have fh := factor_bound hq hh hh'
  have px : 0 < 1-x^2 := by nlinarith
  have ph : 0 < 1-h^2 := by nlinarith
  have den := mul_pos ((sub_pos.mpr hx').trans_le (factor_lower hq hx))
    ((sub_pos.mpr hh').trans_le (factor_lower hq hh))
  have hs : q.re^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm q).trans hq) 2
  have e : (1+x*q.re)*(1+h*q.re) ≤ 1+x*h+(x+h)*q.re := by
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hx hh)]
  rw [div_mul_eq_mul_div, div_le_iff₀ den]
  calc
    _ ≤ U*((1+x*q.re)*‖1-(x:ℂ)*q‖ * ((1+h*q.re)*‖1-(h:ℂ)*q‖)) :=
      mul_le_mul hu (mul_le_mul fx fh ph.le (px.le.trans fx))
        (mul_pos px ph).le ((norm_nonneg _).trans hu)
    _ = U*((1+x*q.re)*(1+h*q.re)) * (‖1-(x:ℂ)*q‖*‖1-(h:ℂ)*q‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e ((norm_nonneg _).trans hu)) den.le

private theorem kernel_sum (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖)
    (hx : 0 ≤ x) (hx' : x < 1) (hh : 0 ≤ h) (hh' : h < 1)
    {R B : ℝ} {U : Fin m → ℝ}
    (hu : ∀ i, ‖reciprocal8 a w i*(reciprocal8 a w i-t)‖ ≤ U i)
    (hr : ∑ i, U i ≤ R) (hb : ∑ i, U i*(reciprocal8 a w i).re ≤ R*B) :
    partsK a w t h x ≤ R*(1+x*h+(x+h)*B) / ((1-x^2)*(1-h^2)) := by
  have px : 0 < 1-x^2 := by nlinarith
  have ph : 0 < 1-h^2 := by nlinarith
  rw [le_div_iff₀ (mul_pos px ph), partsK, Finset.sum_mul]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    kernel_point (primitive_reciprocal_le hd i) hx hx' hh hh' (hu i))
  refine hs.trans ?_
  calc
    _ = (∑ i, U i)*(1+x*h) + (x+h)*(∑ i, U i*(reciprocal8 a w i).re) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ R*(1+x*h) + (x+h)*(R*B) := add_le_add
      (mul_le_mul_of_nonneg_right hr (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

/-- The unweighted kernel estimate of §8, using t = 0. -/
theorem partsK_zero (hm : 0 < m) (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖)
    (hx : 0 ≤ x) (hx' : x < 1) (hh : 0 ≤ h) (hh' : h < 1) :
    partsK a w 0 h x ≤ (m : ℝ)*(1+x*h+(x+h)*(primitiveMean a w).re) /
      ((1-x^2)*(1-h^2)) := by
  apply kernel_sum hd hx hx' hh hh' (U := fun _ => 1)
  · intro i
    rw [Complex.ofReal_zero, sub_zero, norm_mul]
    exact mul_le_one₀ (primitive_reciprocal_le hd i) (norm_nonneg _)
      (primitive_reciprocal_le hd i)
  · simp
  · simpa only [one_mul] using (kernel_mean_re hm a w).le

private theorem weighted_shift (ha : 0 < a)
    (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖) (i : Fin m) :
    ‖reciprocal8 a w i - (↑a⁻¹ : ℂ)‖ =
      a⁻¹ * ‖w i‖ * ‖reciprocal8 a w i‖ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have id : reciprocal8 a w i - (↑a⁻¹ : ℂ) =
      -(↑a⁻¹ : ℂ) * (1 - (a : ℂ)*reciprocal8 a w i) := by
    push_cast
    field_simp
    ring
  rw [id, norm_mul, norm_neg, Complex.norm_of_nonneg (inv_nonneg.mpr ha.le),
    primitive_far_factor hd i, mul_assoc]

/-- The weighted coordinate comparison in §10, without dividing by ‖w i‖.
    The difference from a Re q - 1 is
    (‖w i‖ - a)(Re q - 1/a) + ‖w i‖/a. -/
theorem parts_weighted_point (ha : 0 < a) (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖)
    (i : Fin m) :
    ‖w i‖ * (reciprocal8 a w i).re ≤
      a*(reciprocal8 a w i).re - 1 + 2*a⁻¹ * ‖w i‖ := by
  let q := reciprocal8 a w i
  have he : |‖w i‖-a| ≤ ‖(a : ℂ)-w i‖ := by
    have h := abs_norm_sub_norm_le (a : ℂ) (w i)
    rw [Complex.norm_of_nonneg ha.le, abs_sub_comm] at h
    exact h
  have hp : |q.re - a⁻¹| ≤ a⁻¹ * ‖w i‖ * ‖q‖ := by
    have h := Complex.abs_re_le_norm (q - (↑a⁻¹ : ℂ))
    simpa only [q, Complex.sub_re, Complex.ofReal_re, weighted_shift ha hd i] using h
  have hq : ‖(a : ℂ)-w i‖ * ‖q‖ = 1 := by
    rw [← norm_mul, show ((a : ℂ)-w i)*q = 1 from
      mul_inv_cancel₀ (primitive_difference_ne hd i), norm_one]
  have h : (‖w i‖-a)*(q.re-a⁻¹) ≤ a⁻¹ * ‖w i‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul he hp (abs_nonneg _) (norm_nonneg _)).trans ?_
    rw [mul_left_comm, hq, mul_one]
  change ‖w i‖*q.re ≤ a*q.re - 1 + 2*a⁻¹ * ‖w i‖
  linarith only [h, mul_inv_cancel₀ ha.ne']

private theorem kernel_weighted_re (hm : 0 < m) (ha : 0 < a)
    (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖) (hw : ∑ i, ‖w i‖ ≤ (m : ℝ)) :
    ∑ i, ‖w i‖*(reciprocal8 a w i).re ≤
      (m : ℝ)*min 1 (a*(primitiveMean a w).re - 1 + 2*a⁻¹) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg m), mul_one]
  refine le_min ?_ ?_
  · refine le_trans ?_ hw
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (norm_nonneg _)
      ((Complex.re_le_norm _).trans (primitive_reciprocal_le hd i))
  · have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => parts_weighted_point ha hd i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, kernel_mean_re hm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*a⁻¹ by positivity)]

/-- The §10 kernel estimate with t = 1/a. No upper cutoff on a
    is needed for this pointwise estimate. -/
theorem partsK_inv (hm : 0 < m) (ha : 0 < a)
    (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖) (hw : ∑ i, ‖w i‖ ≤ (m : ℝ))
    (hx : 0 ≤ x) (hx' : x < 1) (hh : 0 ≤ h) (hh' : h < 1) :
    partsK a w a⁻¹ h x ≤ (a⁻¹*(m : ℝ)) *
      (1+x*h+(x+h)*min 1 (a*(primitiveMean a w).re - 1 + 2*a⁻¹)) /
      ((1-x^2)*(1-h^2)) := by
  apply kernel_sum hd hx hx' hh hh' (U := fun i => a⁻¹ * ‖w i‖)
  · intro i
    rw [norm_mul, weighted_shift ha hd i, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (primitive_reciprocal_le hd i)
      (norm_nonneg _) (primitive_reciprocal_le hd i))
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (kernel_weighted_re hm ha hd hw) (by positivity)

private theorem kernel_derivative_point {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hh : 0 ≤ h) (hh' : h < 1) :
    ‖q/(1-(h : ℂ)*q)-q‖ ≤ h/(1-h) := by
  have hl := factor_lower hq hh
  have he := norm_pos_iff.mp ((sub_pos.mpr hh').trans_le hl)
  have hid : q/(1-(h : ℂ)*q)-q = (h : ℂ)*q^2/(1-(h : ℂ)*q) := by
    rw [eq_div_iff he, sub_mul, div_mul_cancel₀ _ he]
    ring
  have hs : ‖q‖^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [hid, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hh]
  exact div_le_div₀ hh (mul_le_of_le_one_right hh hs) (sub_pos.mpr hh') hl

/-- The elementary bound on m times the logarithmic derivative V(h). -/
theorem partsV_bound (hm : 0 < m) (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖)
    (hh : 0 ≤ h) (hh' : h < 1) :
    ‖∑ i, reciprocal8 a w i / (1-(h : ℂ)*reciprocal8 a w i)‖ ≤
      (m : ℝ)*(‖primitiveMean a w‖ + h/(1-h)) := by
  let q := reciprocal8 a w
  let f (i : Fin m) := q i / (1-(h : ℂ)*q i)
  have e : ‖(∑ i, f i) - (∑ i, q i)‖ ≤ (m : ℝ)*(h/(1-h)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => kernel_derivative_point (primitive_reciprocal_le hd i) hh hh')
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs
  have he : ‖∑ i, q i‖ = (m : ℝ)*‖primitiveMean a w‖ := by
    unfold q
    rw [kernel_mean hm, norm_mul, Complex.norm_natCast]
  have hsub := (norm_sub_norm_le (∑ i, f i) (∑ i, q i)).trans e
  rw [he] at hsub
  change ‖∑ i, f i‖ ≤ _
  linarith only [hsub]

/-- Bound on the full prefactor, valid for both shifts used in the paper. -/
theorem partsD_bound (hm : 0 < m) (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖)
    (hh : 0 ≤ h) (hh' : h < 1) (ht : 0 ≤ t) (hth : t*h ≤ 1) :
    ‖partsD a w t h‖ ≤ t + (1-t*h)*((m : ℝ)*(‖primitiveMean a w‖ + h/(1-h))) := by
  unfold partsD
  refine (norm_add_le _ _).trans ?_
  have hn : ‖1 - (t : ℂ)*h‖ = 1-t*h := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hth)]
  rw [Complex.norm_of_nonneg ht, norm_mul, hn]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (partsV_bound hm hd hh hh')
    (sub_nonneg.mpr hth))

end
end Borcea
