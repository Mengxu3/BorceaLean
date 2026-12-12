import Borcea.Step9

open scoped BigOperators
open Polynomial MeasureTheory

namespace Borcea
noncomputable section

/-! ## The primitive at the distinguished root

Here the total sum of distances from zero is m+1. The critical points are
listed with multiplicity. The hypothesis on their distances is non-strict,
so points on the unit circle about a are allowed. We reuse `reciprocal8`,
`endpointF9` and `endpointPi9` for the paper's q, L and P respectively.
-/

variable {m : ℕ} {a : ℝ} {y w : Fin m → ℂ}

theorem primitive_difference_ne (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (j : Fin m) :
    (a : ℂ) - w j ≠ 0 := by
  intro hz
  have h := hd j
  rw [hz, norm_zero] at h
  norm_num at h

theorem primitive_reciprocal_le (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (j : Fin m) :
    ‖reciprocal8 a w j‖ ≤ 1 := by
  rw [reciprocal8, norm_inv]
  exact inv_le_one_of_one_le₀ (hd j)

theorem primitive_product_le (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) :
    endpointPi9 a w ≤ 1 :=
  Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => primitive_reciprocal_le hd j)

/-- Evaluate the complex primitive directly, allowing either order of endpoints. -/
theorem primitive_integral (hf : CriticalFactorization (a : ℂ) y w)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (z : ℝ) :
    (∫ x in (0 : ℝ)..(a-z), endpointF9 a w x) =
      -(targetPolynomial (a : ℂ) y).eval (z : ℂ) /
        (targetPolynomial (a : ℂ) y).derivative.eval (a : ℂ) := by
  simpa only [sub_self] using endpoint_integral9 a y w a z hf (primitive_difference_ne hd)

/-- The equality in the primitive comparison. -/
theorem primitive_norm (hf : CriticalFactorization (a : ℂ) y w)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (z : ℝ) :
    ((m : ℝ) + 1) * ‖∫ x in (0 : ℝ)..(a-z), endpointF9 a w x‖ =
      endpointPi9 a w * ‖(targetPolynomial (a : ℂ) y).eval (z : ℂ)‖ := by
  rw [primitive_integral hf hd, norm_div, norm_neg, derivative_eval_product9 (a : ℂ) y w hf,
    degree_norm, norm_prod, endpointPi_eq_inv9]
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹) *
        ((∏ j, ‖(a : ℂ) - w j‖)⁻¹ * ‖(targetPolynomial (a : ℂ) y).eval (z : ℂ)‖) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

/-- Projection on an arbitrary direction gives a lower bound on the modulus. -/
theorem primitive_projection (a : ℝ) (w : Fin m → ℂ) {z : ℝ} (hz : z ≤ a) (β : ℝ) :
    (∫ x in (0 : ℝ)..(a-z), (Complex.exp ((β : ℂ) * Complex.I) * endpointF9 a w x).re) ≤
      ‖∫ x in (0 : ℝ)..(a-z), endpointF9 a w x‖ := by
  let c := Complex.exp ((β : ℂ) * Complex.I)
  have hc : Continuous (fun x => c * endpointF9 a w x) :=
    continuous_const.mul (endpointF_continuous9 a w)
  have hr : (∫ x in (0 : ℝ)..(a-z), (c * endpointF9 a w x).re) =
      (∫ x in (0 : ℝ)..(a-z), c * endpointF9 a w x).re := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hz),
      intervalIntegral.integral_of_le (sub_nonneg.mpr hz)]
    exact integral_re ((hc.intervalIntegrable 0 (a-z)).1)
  rw [hr, intervalIntegral.integral_const_mul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, show ‖c‖ = 1 from Complex.norm_exp_ofReal_mul_I β, one_mul]

/-- The projected primitive bound at a translated real endpoint. -/
theorem primitive_comparison (hf : CriticalFactorization (a : ℂ) y w)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) {z : ℝ} (hz : z ≤ a) (β : ℝ) :
    ((m : ℝ) + 1) *
      (∫ x in (0 : ℝ)..(a-z), (Complex.exp ((β : ℂ) * Complex.I) * endpointF9 a w x).re) ≤
      endpointPi9 a w * ‖(targetPolynomial (a : ℂ) y).eval (z : ℂ)‖ := by
  rw [← primitive_norm hf hd z]
  exact mul_le_mul_of_nonneg_left (primitive_projection a w hz β) (by positivity)

/-- The two arithmetic-geometric mean estimates at the origin use all roots
and all roots except the distinguished copy, respectively. -/
theorem primitive_origin_bound (hm : 0 < m) (ha : 0 ≤ a)
    (hb : totalBudget (a : ℂ) y 0 = (m : ℝ) + 1)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) :
    endpointPi9 a w * ‖(targetPolynomial (a : ℂ) y).eval 0‖ ≤
      min 1 (a * ((((m : ℝ) + 1) - a) / (m : ℝ)) ^ m) := by
  refine (mul_le_of_le_one_left (norm_nonneg _) (primitive_product_le hd)).trans ?_
  have hfull : ‖(a : ℂ)‖ + otherBudget y 0 = (m : ℝ) + 1 := by
    simpa only [totalBudget, sub_zero] using hb
  apply le_min
  · have hg := amgm_fin_pow (Nat.succ_pos m)
      (fun i => ‖allRoots8 (a : ℂ) y i‖) (fun _ => norm_nonneg _)
    have hn : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [allRoots8_norm_sum, hfull, Nat.cast_succ, div_self hn, one_pow] at hg
    simpa only [target_as_full_product8, Polynomial.eval_prod, eval_sub, eval_X, eval_C,
      zero_sub, norm_prod, norm_neg] using hg
  · have hs : (∑ i, ‖y i‖) = (m : ℝ) + 1 - a := by
      simp only [Complex.norm_of_nonneg ha, otherBudget, sub_zero] at hfull
      linarith
    have hg := amgm_fin_pow hm (fun i => ‖y i‖) (fun _ => norm_nonneg _)
    rw [hs] at hg
    simpa only [target_eval_product9, zero_sub, norm_mul, norm_prod, norm_neg,
      Complex.norm_of_nonneg ha] using mul_le_mul_of_nonneg_left hg ha

/-- The estimate used when the endpoint is zero. -/
theorem primitive_origin_comparison (hm : 0 < m) (ha : 0 ≤ a)
    (hb : totalBudget (a : ℂ) y 0 = (m : ℝ) + 1)
    (hf : CriticalFactorization (a : ℂ) y w)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (β : ℝ) :
    ((m : ℝ) + 1) *
      (∫ x in (0 : ℝ)..a, (Complex.exp ((β : ℂ) * Complex.I) * endpointF9 a w x).re) ≤
      min 1 (a * ((((m : ℝ) + 1) - a) / (m : ℝ)) ^ m) := by
  have h := primitive_comparison hf hd ha β
  rw [sub_zero, Complex.ofReal_zero] at h
  exact h.trans (primitive_origin_bound hm ha hb hd)

/-! ## Critical-point compression and the reciprocal mean -/

/-- Apply the compression theorem with the total, rather than the
non-distinguished, sum of root distances normalized to m+1. -/
theorem primitive_critical_budget (hb : totalBudget (a : ℂ) y 0 = (m : ℝ) + 1) :
    ∃ w : Fin m → ℂ, CriticalFactorization (a : ℂ) y w ∧
      (∑ j, ‖w j‖) ≤ (m : ℝ) := by
  obtain ⟨w, hf, ⟨S⟩⟩ := malamud_pereira8C (a : ℂ) y
  refine ⟨w, hf, ?_⟩
  have hs := schurWeights_norm_budget8 S
  have hfull : ‖(a : ℂ)‖ + otherBudget y 0 = (m : ℝ) + 1 := by
    simpa only [totalBudget, sub_zero] using hb
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  rwa [allRoots8_norm_sum, hfull, div_mul_cancel₀ _ hn] at hs

/-- Pointwise identity at the far end of the segment. -/
theorem primitive_far_factor (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (j : Fin m) :
    ‖1 - (a : ℂ) * reciprocal8 a w j‖ = ‖w j‖ * ‖reciprocal8 a w j‖ := by
  have he : ((a : ℂ) - w j) * reciprocal8 a w j = 1 :=
    mul_inv_cancel₀ (primitive_difference_ne hd j)
  have h : 1 - (a : ℂ) * reciprocal8 a w j = -(w j * reciprocal8 a w j) := by
    linear_combination -he
  rw [h, norm_neg, norm_mul]

theorem primitive_factor_sum (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) :
    (∑ j, ‖1 - (a : ℂ) * reciprocal8 a w j‖) ≤ (m : ℝ) := by
  apply le_trans _ hw
  refine Finset.sum_le_sum fun j _ => ?_
  rw [primitive_far_factor hd]
  exact mul_le_of_le_one_right (norm_nonneg _) (primitive_reciprocal_le hd j)

/-- Arithmetic mean μ of the reciprocals at a. -/
def primitiveMean (a : ℝ) (w : Fin m → ℂ) : ℂ :=
  (∑ j, reciprocal8 a w j) / (m : ℂ)

/-- The disk containing the mean. -/
theorem primitive_mean_disk (hm : 0 < m) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) :
    ‖1 - (a : ℂ) * primitiveMean a w‖ ≤ 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : 1 - (a : ℂ) * primitiveMean a w =
      (∑ j, (1 - (a : ℂ) * reciprocal8 a w j)) / (m : ℂ) := by
    unfold primitiveMean
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
    simp [hmC]
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ hmR, one_mul]
  exact (norm_sum_le _ _).trans (primitive_factor_sum hd hw)

private theorem primitive_sq (x : ℝ) (q : ℂ) :
    ‖1 - (x : ℂ) * q‖ ^ 2 = 1 - 2 * x * q.re + x ^ 2 * ‖q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

/-- Component form of the disk bound, a(l²+I²) ≤ 2l. -/
theorem primitive_mean_components (hm : 0 < m) (ha : 0 < a)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) :
    a * ((primitiveMean a w).re ^ 2 + (primitiveMean a w).im ^ 2) ≤
      2 * (primitiveMean a w).re := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (primitive_mean_disk hm hd hw) 2
  rw [primitive_sq, Complex.sq_norm, Complex.normSq_apply] at h
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith

/-- Each segment factor interpolates between 1 and its value at a. -/
theorem primitive_segment_sum (ha : 0 < a) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) :
    (∑ j, ‖1 - (x : ℂ) * reciprocal8 a w j‖) ≤ (m : ℝ) := by
  have hp (q : ℂ) : a * ‖1 - (x : ℂ) * q‖ ≤ a - x + x * ‖1 - (a : ℂ) * q‖ := by
    have he : (a : ℂ) * (1 - (x : ℂ) * q) =
        ((a - x : ℝ) : ℂ) + (x : ℂ) * (1 - (a : ℂ) * q) := by push_cast; ring
    have hn := norm_add_le ((a - x : ℝ) : ℂ) ((x : ℂ) * (1 - (a : ℂ) * q))
    rw [← he, norm_mul, norm_mul, Complex.norm_of_nonneg ha.le,
      Complex.norm_of_nonneg (sub_nonneg.mpr hxa), Complex.norm_of_nonneg hx] at hn
    exact hn
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [Finset.mul_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp (reciprocal8 a w j))
  refine hs.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (primitive_factor_sum hd hw) hx]

/-- The k=0 modulus estimate on the segment. -/
theorem primitive_segment_norm (hm : 0 < m) (ha : 0 < a)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hw : (∑ j, ‖w j‖) ≤ (m : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) : ‖endpointF9 a w x‖ ≤ 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [endpointF9, norm_prod]
  refine (amgm_fin_pow hm _ (fun _ => norm_nonneg _)).trans ?_
  apply pow_le_one₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hmR.le)
  exact (div_le_one hmR).mpr (primitive_segment_sum ha hd hw hx hxa)

/-- Squaring avoids half-integral powers. This estimate holds on the entire real axis. -/
theorem primitive_norm_sq (hm : 0 < m) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (x : ℝ) :
    ‖endpointF9 a w x‖ ^ 2 ≤ (1 - 2 * x * (primitiveMean a w).re + x ^ 2) ^ m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp (j : Fin m) : ‖1 - (x : ℂ) * reciprocal8 a w j‖ ^ 2 ≤
      1 - 2 * x * (reciprocal8 a w j).re + x ^ 2 := by
    rw [primitive_sq]
    exact add_le_add_left (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (primitive_reciprocal_le hd j))) _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  rw [endpointF9, norm_prod, ← Finset.prod_pow]
  refine (amgm_fin_pow hm _ (fun _ => sq_nonneg _)).trans ?_
  apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hmR.le)
  refine (div_le_div_of_nonneg_right hs hmR.le).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  have he : (primitiveMean a w).re = (∑ j, (reciprocal8 a w j).re) / (m : ℝ) := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  rw [he]
  field_simp

/-- To find a critical point strictly inside the disk it suffices to beat
the primitive comparison at a single endpoint and phase chosen after the
critical factorization, with the normalized critical budget available. -/
theorem primitive_strict_reduction (hb : totalBudget (a : ℂ) y 0 = (m : ℝ) + 1)
    (h : ∀ w : Fin m → ℂ, CriticalFactorization (a : ℂ) y w →
      (∑ j, ‖w j‖) ≤ (m : ℝ) → (∀ j, 1 ≤ ‖(a : ℂ) - w j‖) →
      ∃ z β : ℝ, z ≤ a ∧
        endpointPi9 a w * ‖(targetPolynomial (a : ℂ) y).eval (z : ℂ)‖ <
          ((m : ℝ) + 1) * (∫ x in (0 : ℝ)..(a-z),
            (Complex.exp ((β : ℂ) * Complex.I) * endpointF9 a w x).re)) :
    ∃ u : ℂ, Critical (a : ℂ) y u ∧ ‖u - (a : ℂ)‖ < 1 := by
  obtain ⟨w, hf, hw⟩ := primitive_critical_budget hb
  by_contra! hn
  have hd (j : Fin m) : 1 ≤ ‖(a : ℂ) - w j‖ := by
    rw [norm_sub_rev]
    exact hn _ (critical_of_factorization (a : ℂ) y w hf j)
  obtain ⟨z, β, hz, hbad⟩ := h w hf hw hd
  exact (not_lt_of_ge (primitive_comparison hf hd hz β)) hbad

end
end Borcea
