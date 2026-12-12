import Borcea.Offset

/-!
# Transfer from a putative failure to the offset coordinates

Our primitive mean is the average of 1/(a-w), so the new coordinate
is 1 + μ(z-a). The scalar U of Section 2 is -dμ. In this representation
the center bound follows directly from the primitive mean disk.
-/
open Polynomial
namespace Borcea
noncomputable section
variable {m : ℕ}

/-- Transport a critical factorization through an affine similarity,
retaining all multiplicities. -/
theorem critical_factorization_affine {a : ℂ} {y w : Fin m → ℂ}
    (hf : CriticalFactorization a y w) (s t : ℂ) (hs : s ≠ 0) :
    CriticalFactorization (affinePoint s t a) (fun i => affinePoint s t (y i))
      (fun j => affinePoint s t (w j)) := by
  let q := targetPolynomial (affinePoint s t a) (fun i => affinePoint s t (y i))
  have hd := congrArg (fun f : Polynomial ℂ => f.derivative) (target_comp_affine a y s t)
  change (q.comp (affinePolynomial s t)).derivative =
    (C (s ^ (m + 1)) * targetPolynomial a y).derivative at hd
  rw [Polynomial.derivative_comp, affine_derivative] at hd
  unfold CriticalFactorization at hf
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, hf] at hd
  unfold CriticalFactorization
  apply Polynomial.funext
  intro z
  obtain ⟨v, rfl⟩ : ∃ v, z = affinePoint s t v :=
    ⟨(z-t)/s, by rw [affinePoint, mul_div_cancel₀ _ hs]; ring⟩
  have he := congrArg (Polynomial.eval v) hd
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, affine_eval,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at he
  apply mul_left_cancel₀ hs
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, affine_difference, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [show targetPolynomial _ _ = q from rfl, he, pow_succ]
  ring

private theorem transformed_derivative {b : ℂ} {y w ε : Fin m → ℂ}
    (hf : CriticalFactorization b y w) (he : ∀ j, (1 + ε j)*w j = ε j) :
    (C (∏ j, (1+ε j)) * targetPolynomial b y).derivative =
      C ((m:ℂ)+1) * ∏ j, (X + (X-1)*C (ε j)) := by
  have hh (j) : X + (X-1)*C (ε j) = C (1 + ε j)*(X - C (w j)) := by
    rw [mul_sub (C _), ← map_mul, he, map_add, map_one]
    ring
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, hf, map_prod]
  simp_rw [hh]
  rw [Finset.prod_mul_distrib, mul_left_comm]

namespace Residual
variable (r : Residual m)

/-- With μ nonzero, the transformed critical points are ε/(1+ε). -/
private theorem offset_critical {s : ℂ} (hs : s ≠ 0) (j : Fin m) :
    (1+(reciprocal8 r.a r.w j / s - 1))*affinePoint s (1-(r.a:ℂ)*s) (r.w j) =
      reciprocal8 r.a r.w j / s - 1 := by
  have hne := primitive_difference_ne r.closed j
  unfold reciprocal8 affinePoint
  field_simp
  ring

/-- The polynomial and coordinates at the start of Section 2. -/
def offset (hR : 9/10 ≤ r.R) : Offset m := by
  let s := primitiveMean r.a r.w
  let z := 1-(r.a:ℂ)*s
  let q := reciprocal8 r.a r.w
  let Q := fun j => -(r.distance:ℂ)*q j
  let ε := fun j => q j / s - 1
  let y := fun i => affinePoint s z (r.y i)
  let w := fun j => affinePoint s z (r.w j)
  let b := affinePoint s z (r.a:ℂ)
  let A := ∏ j, (1+ε j)
  have hd : 0 < r.distance := zero_lt_one.trans_le r.distance_ge
  have hs : s ≠ 0 := by
    have hh : 9/10 ≤ r.distance * ‖s‖ := hR
    intro h
    rw [h,norm_zero,mul_zero] at hh
    norm_num at hh
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
  have hn (j : Fin m) : q j ≠ 0 := inv_ne_zero (primitive_difference_ne r.closed j)
  have hε (j) : 1+ε j = q j / s := by dsimp only [ε]; ring
  have hf : CriticalFactorization b y w := critical_factorization_affine r.factors s z hs
  have hb : b = 1 := by unfold b z affinePoint; ring
  have hw (j) : (1+ε j)*w j = ε j := r.offset_critical hs j
  refine ⟨r.R,Q,ε,allRoots8 b y,z,A,C A * targetPolynomial b y,hR,r.R_lt_one,?_,?_,?_,?_,
    rfl,?_,transformed_derivative hf hw,?_,?_,primitive_mean_disk r.positive_degree r.closed r.sum_norm,?_⟩
  · exact fun j => mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hd.ne')) (hn j)
  · intro j
    have hle : r.distance ≤ ‖(r.a:ℂ)-r.w j‖ := by
      rw [norm_sub_rev]
      exact minDistance7_le _ _ _ j
    dsimp only [Q,q,reciprocal8]
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg hd.le, norm_inv, ← div_eq_mul_inv,
      div_le_one (hd.trans_le hle)]
    exact hle
  · intro j
    change ‖-(r.distance:ℂ)*q j‖ = r.distance * ‖s‖ * ‖1+ε j‖
    rw [hε, norm_mul, norm_neg, Complex.norm_of_nonneg hd.le, norm_div,
      mul_assoc, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hs)]
  · dsimp only [ε]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_eq_zero, div_eq_iff hs]
    exact (mul_div_cancel₀ (∑ j, q j) hm).symm
  · rw [target_as_full_product8]
  · simp [targetPolynomial, hb]
  · have he : affinePoint s z 0 = z := by simp [affinePoint]
    have ha : (∑ i, ‖allRoots8 b y i-z‖) = ‖s‖*((m:ℝ)+1) := by
      rw [Fin.sum_univ_succ, allRoots8_zero]
      simp only [allRoots8_succ]
      change totalBudget b y z = _
      have ht := totalBudget_affine (r.a:ℂ) r.y 0 s z
      rw [he, r.budget] at ht
      exact ht
    rw [ha, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg s) r.distance_ge)
      (by positivity)
  · have he (j) : ε j/(1+ε j) = w j := by
      rw [div_eq_iff (show 1+ε j ≠ 0 by rw [hε]; exact div_ne_zero (hn j) hs), mul_comm]
      exact (hw j).symm
    simp_rw [he]
    rw [allRoots8_sum]
    exact (critical_centroid_mul8 r.positive_degree b y w hf).symm

end Residual
end
end Borcea
