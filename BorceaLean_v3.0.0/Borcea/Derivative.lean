import Borcea.Primitive

open scoped BigOperators
open Polynomial

namespace Borcea
noncomputable section

/-! ## All derivative estimates for the primitive

For an evaluation point x, put cⱼ = 1 - x qⱼ. Compare the coefficients
of ∏ (cⱼ - T qⱼ) with those of ∏ (|cⱼ| + T). The latter polynomial has
mean root modulus at most one. Repeated critical-point compression
preserves this bound for each successive derivative. Applying AM–GM to
its remaining roots bounds its value at zero, with the falling factorial
as leading coefficient. This argument permits any number of cⱼ to vanish.
-/

variable {m k : ℕ}

private theorem mean_one_product (u : Fin m → ℂ) (hu : (∑ i, ‖u i‖) ≤ (m : ℝ)) :
    (∏ i, ‖u i‖) ≤ 1 := by
  by_cases hm : m = 0
  · subst m
    simp
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm'
  refine (amgm_fin_pow hm' _ (fun _ => norm_nonneg _)).trans ?_
  exact pow_le_one₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hmR.le)
    ((div_le_one hmR).mpr hu)

/-- One compression step keeps the mean modulus of the roots at most one. -/
private theorem mean_one_step (u : Fin (m+1) → ℂ)
    (hu : (∑ i, ‖u i‖) ≤ (m : ℝ) + 1) :
    ∃ w : Fin m → ℂ, derivative (∏ i, (X - C (u i))) =
      C ((m : ℂ) + 1) * ∏ j, (X - C (w j)) ∧ (∑ j, ‖w j‖) ≤ (m : ℝ) := by
  let v : Fin m → ℂ := fun i => u i.succ
  obtain ⟨w, hf, ⟨S⟩⟩ := malamud_pereira8C (u 0) v
  refine ⟨w, ?_, ?_⟩
  · rw [Fin.prod_univ_succ]
    exact hf
  · have hs := schurWeights_norm_budget8 S
    have hr : allRoots8 (u 0) v = u := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact allRoots8_zero _ _
      · exact allRoots8_succ _ _ _
    rw [hr] at hs
    refine hs.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
    exact div_mul_cancel₀ _ (by positivity)

/-- For a monic polynomial of degree m with mean root modulus at most
one, the k-th derivative at zero is bounded by m!/(m-k)!. -/
theorem mean_one_derivative (u : Fin m → ℂ) (hu : (∑ i, ‖u i‖) ≤ (m : ℝ))
    (hk : k ≤ m) :
    ‖(derivative^[k] (∏ i, (X - C (u i)))).eval 0‖ ≤ (m.descFactorial k : ℝ) := by
  induction k generalizing m with
  | zero =>
    simpa only [Function.iterate_zero_apply, Polynomial.eval_prod, eval_sub, eval_X, eval_C,
      zero_sub, norm_prod, norm_neg, Nat.descFactorial_zero, Nat.cast_one] using
      mean_one_product u hu
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.cast_succ] at hu
      obtain ⟨w, hf, hw⟩ := mean_one_step u hu
      rw [Function.iterate_succ_apply, hf, iterate_derivative_C_mul,
        eval_mul, eval_C, degree_norm, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left (ih w hw (Nat.le_of_succ_le_succ hk)) (by positivity)

/-- Coefficient majorization is preserved when appending one affine factor. -/
private theorem affine_coeff_majorant {p q : ℂ[X]}
    (h : ∀ n, ‖p.coeff n‖ ≤ (q.coeff n).re) (c d : ℂ) (hd : ‖d‖ ≤ 1) (n : ℕ) :
    ‖((C c + C d * X) * p).coeff n‖ ≤
      (((C (‖c‖ : ℂ) + X) * q).coeff n).re := by
  have hx : ‖(X * p).coeff n‖ ≤ ((X * q).coeff n).re := by
    cases n with
    | zero => simp
    | succ j => simpa only [coeff_X_mul] using h j
  rw [add_mul, add_mul, mul_assoc (C d), coeff_add, coeff_add,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, Complex.add_re]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans hx

private theorem product_coeff_majorant (c d : Fin m → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1)
    (s : Finset (Fin m)) (k : ℕ) :
    ‖(∏ i ∈ s, (C (c i) + C (d i) * X)).coeff k‖ ≤
      ((∏ i ∈ s, (C (‖c i‖ : ℂ) + X)).coeff k).re := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact affine_coeff_majorant ih _ _ (hd i) k

private theorem derivative_majorant {p q : ℂ[X]} (k : ℕ)
    (h : ‖p.coeff k‖ ≤ (q.coeff k).re) :
    ‖(derivative^[k] p).eval 0‖ ≤ ‖(derivative^[k] q).eval 0‖ := by
  simp only [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    nsmul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (Complex.re_le_norm _)) (norm_nonneg _)

/-- A general affine product bound, including zero constant factors. -/
theorem affine_product_derivative (c d : Fin m → ℂ)
    (hc : (∑ i, ‖c i‖) ≤ (m : ℝ)) (hd : ∀ i, ‖d i‖ ≤ 1) (hk : k ≤ m) :
    ‖(derivative^[k] (∏ i, (C (c i) + C (d i) * X))).eval 0‖ ≤
      (m.descFactorial k : ℝ) := by
  refine (derivative_majorant k (product_coeff_majorant c d hd Finset.univ k)).trans ?_
  have hu : (∑ i, ‖-(‖c i‖ : ℂ)‖) ≤ (m : ℝ) := by
    simpa only [norm_neg, Complex.norm_of_nonneg (norm_nonneg _)] using hc
  have he (i : Fin m) : C (‖c i‖ : ℂ) + X = X - C (-(‖c i‖ : ℂ)) := by
    rw [map_neg, sub_neg_eq_add, add_comm]
  simp_rw [he]
  exact mean_one_derivative _ hu hk

/-- Real differentiation of a complex polynomial restricted to the real axis. -/
theorem iteratedDeriv_real_polynomial (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => p.eval (t : ℂ)) =
      fun t : ℝ => (derivative^[k] p).eval (t : ℂ) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    exact ((derivative^[k] p).hasDerivAt (t : ℂ)).comp_ofReal.deriv

/-- For 0 ≤ x ≤ a all real derivatives of L up to order m are bounded by
the falling factorial, equivalently m!/(m-k)!. -/
theorem primitive_derivative_bound {a x : ℝ} {w : Fin m → ℂ}
    (ha : 0 < a) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) (hx : 0 ≤ x) (hxa : x ≤ a) (hk : k ≤ m) :
    ‖iteratedDeriv k (endpointF9 a w) x‖ ≤ (m.descFactorial k : ℝ) := by
  let c := fun j => 1 - (x : ℂ) * reciprocal8 a w j
  let d := fun j => -reciprocal8 a w j
  let p := ∏ j, (C (c j) + C (d j) * X)
  have hc : (∑ j, ‖c j‖) ≤ (m : ℝ) := primitive_segment_sum ha hd hw hx hxa
  have hd' (j : Fin m) : ‖d j‖ ≤ 1 := by
    rw [show d j = -reciprocal8 a w j by rfl, norm_neg]
    exact primitive_reciprocal_le hd j
  have hp : (fun t : ℝ => endpointF9 a w (x + t)) = fun t : ℝ => p.eval (t : ℂ) := by
    funext t
    unfold p endpointF9
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [c, d, eval_add, eval_C, eval_mul, eval_X, Complex.ofReal_add]
    ring
  have h := congrFun (iteratedDeriv_comp_const_add k (endpointF9 a w) x) 0
  simp only [hp, iteratedDeriv_real_polynomial, add_zero, Complex.ofReal_zero] at h
  rw [← h]
  exact affine_product_derivative c d hc hd' hk

end
end Borcea
