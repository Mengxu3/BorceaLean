import Borcea.Parts

/-!
# The resolvent disk from the critical radii

This is the pointwise identity underlying the second logarithm disk.
We keep the weight attached to the numerator. Thus no division by
the modulus of a critical point is necessary. As in `Borcea.Parts`,
the derivative and the error term are sums.
-/

namespace Borcea
noncomputable section

variable {m : ℕ} {a x : ℝ} {w : Fin m → ℂ}

/-- The numerator of the disk error, before multiplication by x.
It equals m times U(x) in the paper. -/
def weightedError (a : ℝ) (w : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ i, ((a : ℂ) * reciprocal8 a w i - 1) *
    ((reciprocal8 a w i - x) / (1 - (x : ℂ) * reciprocal8 a w i))

private theorem disk_automorphism {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hx : 0 ≤ x) (hx' : x < 1) (hne : 1 - (x : ℂ)*q ≠ 0) :
    ‖(q - (x : ℂ))/(1 - (x : ℂ)*q)‖ ≤ 1 := by
  have e : ‖1 - (x : ℂ)*q‖^2 - ‖q - (x : ℂ)‖^2 =
      (1-x^2)*(1-‖q‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hr : ‖q‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg q) hq 2
  have hpos : 0 ≤ 1-x^2 := by nlinarith
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  exact le_of_sq_le_sq (sub_nonneg.mp (e.symm ▸
    mul_nonneg hpos (sub_nonneg.mpr hr))) (norm_nonneg _)

/-- The sum has modulus at most the sum of the critical radii. -/
theorem weighted_error_le (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖)
    (hx : 0 ≤ x) (hx' : x < 1) : ‖weightedError a w x‖ ≤ ∑ i, ‖w i‖ := by
  unfold weightedError
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hq := primitive_reciprocal_le hd i
  have hχ := disk_automorphism hq hx hx' (parts_factor_ne hd hx hx' i)
  rw [norm_mul, norm_sub_rev, primitive_far_factor hd i]
  exact (mul_le_of_le_one_right (by positivity) hχ).trans
    (mul_le_of_le_one_right (norm_nonneg _) hq)

/-- The weighted identity at the level of the logarithmic derivative. -/
theorem weighted_identity (hm : 0 < m) (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖)
    (hx : 0 ≤ x) (hx' : x < 1) :
    ((a : ℂ)-x)*(1-(x : ℂ)^2)*partsD a w 0 x -
      (m : ℂ)*((a : ℂ)*primitiveMean a w - (x : ℂ)^2) =
        (x : ℂ)*weightedError a w x := by
  let q := reciprocal8 a w
  have hmean : (∑ i, q i) = (m : ℂ)*primitiveMean a w := by
    have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [primitiveMean, mul_div_cancel₀ _ hn]
  have centers : (m : ℂ)*((a : ℂ)*primitiveMean a w - (x : ℂ)^2) =
      ∑ i, ((a : ℂ)*q i - (x : ℂ)^2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [centers]
  simp only [partsD, Complex.ofReal_zero, zero_mul, sub_zero, one_mul, zero_add]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, weightedError, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold q
  have hne := parts_factor_ne hd hx hx' i
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
  ring

/-- The pointwise weighted disk, with the factor m built into partsD. -/
theorem weighted_disk (hm : 0 < m) (ha : 1 < a)
    (hd : ∀ i, 1 ≤ ‖(a : ℂ)-w i‖) (hw : (∑ i, ‖w i‖) ≤ (m : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ‖partsD a w 0 x - (((m : ℂ)*((a : ℂ)*primitiveMean a w-(x : ℂ)^2)) /
      (((a : ℂ)-x)*(1-(x : ℂ)^2)))‖ ≤ (m : ℝ)*x / ((a-x)*(1-x^2)) := by
  let B : ℂ := ((a : ℂ)-x)*(1-(x : ℂ)^2)
  have hp : 0 < (a-x)*(1-x^2) :=
    mul_pos (sub_pos.mpr (hx'.trans ha)) (by nlinarith)
  have hnorm : ‖B‖ = (a-x)*(1-x^2) := by
    have he : B = (((a-x)*(1-x^2) : ℝ) : ℂ) := by unfold B; push_cast; rfl
    rw [he, Complex.norm_of_nonneg hp.le]
  have hn : B ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hp)
  have e : partsD a w 0 x - ((m : ℂ)*((a : ℂ)*primitiveMean a w-(x : ℂ)^2))/B =
      (x : ℂ)*weightedError a w x / B := by
    rw [eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn, mul_comm]
    exact weighted_identity hm hd hx hx'
  rw [e, norm_div, hnorm, norm_mul, Complex.norm_of_nonneg hx, mul_comm (m : ℝ)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((weighted_error_le hd hx hx').trans hw) hx) hp.le

end
end Borcea
