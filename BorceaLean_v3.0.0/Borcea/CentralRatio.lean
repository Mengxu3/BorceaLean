import Borcea.CentralChord

/-! # A lower ratio from a single right node

Scale both segments to the unit interval. After subtracting the linear
term, the difference of resolvents has a cubic numerator. The remaining
rational majorant has a simple primitive, so no series estimate at the
origin is needed.
-/

open Set
namespace Borcea.Central
noncomputable section

variable {m : ℕ} (r : Residual m) {u y t : ℝ}

private theorem one_factor {q : ℂ} (hq : ‖q‖ ≤ 1) (hu : 0 ≤ u) (huy : u ≤ y)
    (hy : y < 1) (ht : t ∈ Icc 0 1) :
    (y-u)*q.re - (y-u)*u*y/(1-y*t)^2 ≤
      y*(q/(1-((u*t:ℝ):ℂ)*q)).re-u*(q/(1-((y*t:ℝ):ℂ)*q)).re := by
  have hy₀ := hu.trans huy
  have ht₀ := ht.1
  have hyt := (mul_le_of_le_one_right hy₀ ht.2).trans_lt hy
  have hut := mul_le_mul_of_nonneg_right huy ht₀
  have hp := sub_pos.mpr hyt
  have h₁ := factor_lower hq (mul_nonneg hu ht₀)
  have h₂ := factor_lower hq (mul_nonneg hy₀ ht₀)
  have hd₁ := (sub_le_sub le_rfl hut).trans h₁
  have hn₁ := norm_pos_iff.mp (hp.trans_le hd₁)
  have hn₂ := norm_pos_iff.mp (hp.trans_le h₂)
  let z := ((↑((y-u)*u*y*t^2:ℝ):ℂ) * q^3) /
    ((1-((u*t:ℝ):ℂ)*q)*(1-((y*t:ℝ):ℂ)*q))
  have he : ((y-u:ℝ):ℂ)*q - z =
      (y:ℂ)*(q/(1-((u*t:ℝ):ℂ)*q))-(u:ℂ)*(q/(1-((y*t:ℝ):ℂ)*q)) := by
    unfold z
    rw [← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ hn₁ hn₂, sub_eq_iff_eq_add,
      ← add_div, eq_div_iff (mul_ne_zero hn₁ hn₂)]
    push_cast
    ring
  have he' : (y-u)*q.re-z.re =
      y*(q/(1-((u*t:ℝ):ℂ)*q)).re-u*(q/(1-((y*t:ℝ):ℂ)*q)).re := by
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using congrArg Complex.re he
  rw [← he']
  apply sub_le_sub_left
  refine (Complex.re_le_norm z).trans ?_
  have hyu := sub_nonneg.mpr huy
  unfold z
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hq)).trans ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht₀ ht.2)
  · rw [sq]
    exact mul_le_mul hd₁ h₂ hp.le (norm_nonneg _)

theorem mean_nonneg : 0 ≤ (primitiveMean r.a r.w).re := by
  linarith only [r.mean_disk, mul_nonneg r.pos.le
    (add_nonneg (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]

private theorem scaled_slope (hu : 0 ≤ u) (huy : u ≤ y) (hy : y < 1) (ht : t ∈ Icc 0 1) :
    -(m:ℝ)*((y-u)*u*y/(1-y*t)^2) ≤
      y*(partsD r.a r.w 0 (u*t)).re-u*(partsD r.a r.w 0 (y*t)).re := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have hq : 0 ≤ (∑ j, reciprocal8 r.a r.w j).re := by
    have h := mean_nonneg r
    rw [primitiveMean, ← Complex.ofReal_natCast, Complex.div_ofReal_re] at h
    rw [le_div_iff₀ hm, zero_mul] at h
    exact h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    one_factor (primitive_reciprocal_le r.closed i) hu huy hy ht)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [partsD, Complex.ofReal_zero, zero_mul, sub_zero, one_mul, zero_add]
  linarith only [hs, mul_nonneg (sub_nonneg.mpr huy) hq]

theorem right_ratio (hu : 0 ≤ u) (huy : u ≤ y) (hy : y < 1) :
    u^2*g r y - (y-u)*u^2*y^2/(1-y) ≤ y^2*g r u := by
  have hy₀ := hu.trans huy
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  let c := (y-u)*u^2*y^2
  let f (t : ℝ) := y^2*g r (u*t) - u^2*g r (y*t) + c*(t/(1-y*t))
  let h (t : ℝ) := y^2*((partsD r.a r.w 0 (u*t)).re/m*u) -
    u^2*((partsD r.a r.w 0 (y*t)).re/m*y) + c*(1/(1-y*t)^2)
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f (h t) t := by
    have ht₀ := ht.1
    have hyt := (mul_le_of_le_one_right hy₀ ht.2).trans_lt hy
    have hut := (mul_le_mul_of_nonneg_right huy ht₀).trans_lt hyt
    have dp : HasDerivAt (fun t => t/(1-y*t)) (1/(1-y*t)^2) t := by
      convert (hasDerivAt_id' t).div (((hasDerivAt_id' t).const_mul y).const_sub 1)
        (sub_pos.mpr hyt).ne' using 1
      dsimp
      ring
    have du := (g_deriv r (by positivity) hut).comp t ((hasDerivAt_id' t).const_mul u)
    have dy := (g_deriv r (by positivity) hyt).comp t ((hasDerivAt_id' t).const_mul y)
    simpa [f,h,Function.comp_def] using
      ((du.const_mul (y^2)).sub (dy.const_mul (u^2))).add (dp.const_mul c)
  have hc : ContinuousOn f (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f h zero_lt_one hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hh := mul_le_mul_of_nonneg_left (scaled_slope r hu huy hy (Ioo_subset_Icc_self ht))
    (mul_nonneg hu hy₀)
  have hn : 0 ≤ h t := by
    apply le_of_mul_le_mul_left _ hm
    unfold h c
    rw [mul_add, mul_sub, mul_zero]
    have e (q z a : ℝ) : (m:ℝ)*(q^2*(z/m*a)) = q^2*(z*a) := by field_simp
    rw [e,e]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  rw [he] at hn
  have hz : g r 0 = 0 := by simp [g, primitiveLog]
  simp only [f,c,mul_zero,mul_one,hz,sub_self,add_zero,sub_zero,div_one] at hn
  simp only [div_eq_mul_inv] at hn ⊢
  linarith only [hn]

end
end Borcea.Central
