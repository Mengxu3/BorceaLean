import Borcea.TranslatedScalar

/-! # Comparing the positive parts by the Schur weights -/

namespace Borcea.Translation
noncomputable section

variable {m : ℕ}

private theorem excess_average {x y X C : ℝ} (hX : 0 ≤ X)
    {z : Fin (m+1) → ℂ} {w : Fin m → ℂ} (d : SchurWeights8 z w) (j : Fin m) :
    excess x y X C (w j) ≤ ∑ i, d.p j i * excess x y X C (z i) := by
  have hb := d.barycentre j
  have hn : ‖w j‖ ≤ ∑ i, d.p j i * ‖z i‖ := by
    rw [hb]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [norm_mul, Complex.norm_of_nonneg (d.nonneg _ _)]
  have hr : (w j).re = ∑ i, d.p j i * (z i).re := by
    rw [hb, Complex.re_sum]
    simp
  have hi : (w j).im = ∑ i, d.p j i * (z i).im := by
    rw [hb, Complex.im_sum]
    simp
  apply max_le
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (d.nonneg _ _) (le_max_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (show X*‖z i‖-(x*(z i).re+y*(z i).im)/2-C ≤
      excess x y X C (z i) from le_max_right _ _) (d.nonneg j i)))
  have he (i) : d.p j i * (X*‖z i‖-(x*(z i).re+y*(z i).im)/2-C) =
      X*(d.p j i * ‖z i‖)-(x*(d.p j i * (z i).re)+y*(d.p j i * (z i).im))/2-
        d.p j i * C := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, d.row_sum, one_mul, ← hr, ← hi]
  linarith only [mul_le_mul_of_nonneg_left hn hX]

open Polynomial in
private theorem critical_sum {a : ℂ} {z w : Fin m → ℂ} (F : ℂ → ℝ)
    (hf : CriticalFactorization a z w) :
    ((targetPolynomial a z).derivative.roots.map F).sum = ∑ j, F (w j) := by
  rw [hf, Polynomial.roots_C_mul _ (degree_complex_ne_zero m),
    Polynomial.roots_prod _ _ (Polynomial.monic_prod_X_sub_C _ _).ne_zero]
  simp_rw [Polynomial.roots_X_sub_C]
  rw [Multiset.bind_singleton, Multiset.map_map]
  rfl

theorem compression (r : Residual m) {x y X C : ℝ} (hX : 0 ≤ X)
    (hC : X*r.a - x*r.a/2 ≤ C) :
    ((m:ℝ)+1) * (∑ j, excess x y X C (r.w j)) ≤
      m * (∑ i, excess x y X C (r.y i)) := by
  obtain ⟨w,hf,⟨d⟩⟩ := malamud_pereira8C r.a r.y
  let Z := excess x y X C
  have hzero : Z (r.a:ℂ) = 0 := by
    simp only [Z, excess, Complex.norm_of_nonneg r.pos.le, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero, max_eq_left (sub_nonpos.mpr hC)]
  dsimp only [Z] at hzero
  have hs : ∑ j, Z (w j) ≤ (m:ℝ)/((m:ℝ)+1) * ∑ i, Z (r.y i) := by
    refine le_trans (Finset.sum_le_sum (fun j _ => excess_average hX d j)) ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, d.col_sum, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, allRoots8_zero, hzero, zero_add]
    simp only [allRoots8_succ, Z, le_refl]
  rw [← critical_sum Z r.factors, critical_sum Z hf]
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [← mul_assoc, mul_div_cancel₀ _ (show (m:ℝ)+1 ≠ 0 by positivity)]

end
end Borcea.Translation
