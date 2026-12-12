import Borcea.Step8B

/-!
# Polar differentiation in the unit disk

If a polynomial of degree at most k has no zero in the open unit disk,
then fixing one argument of its polarization anywhere in the disk again
gives a zero-free diagonal of degree at most k - 1. The proof uses only
finite sums of reciprocal distances and an elementary disk identity.
-/

open Polynomial Finset
namespace Borcea.Small
noncomputable section

private theorem disk_identity (z b : ℂ) :
    ‖1 - star z * b‖ ^ 2 - ‖z - b‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem in_disk {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z]

private theorem reciprocal_in_disk (z b : ℂ) (hz : ‖z‖ < 1) (hb : 1 ≤ ‖b‖) :
    ‖(1 - star z * z) * (z - b)⁻¹ + star z‖ ≤ 1 := by
  have hn : z - b ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; exact hz.not_ge hb)
  have h : ‖1 - star z * b‖ ≤ ‖z - b‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← sub_nonpos, disk_identity]
    exact mul_nonpos_of_nonneg_of_nonpos (in_disk hz).le (by nlinarith)
  have he : (1 - star z * z) * (z - b)⁻¹ + star z = (1 - star z * b) / (z - b) := by
    field_simp
    ring
  rw [he, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn), one_mul]
  exact h

/-- The finite logarithmic derivative, with a factor for each labelled root. -/
private theorem log_deriv {m : ℕ} {b : Fin m → ℂ} {f : ℂ[X]} {d z : ℂ}
    (hfac : f = C d * ∏ i, (X - C (b i))) (hn : ∀ i, z - b i ≠ 0) :
    f.derivative.eval z = f.eval z * ∑ i, (z - b i)⁻¹ := by
  rw [hfac, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_finset_linear8B]
  simp only [eval_mul, eval_C, eval_finset_sum, eval_prod, eval_sub, eval_X]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have he := prod_erase_mul univ (fun j => z - b j) hi
  rw [← he, mul_assoc, mul_inv_cancel₀ (hn i), mul_one]

/-- One polar step preserves zero-freeness in the open unit disk.
When the degree is below k, the missing terms in the logarithmic
derivative are zeros and each contributes star z to the disk sum. -/
theorem polar_step {f : Polynomial ℂ} {k : ℕ} (hk : 0 < k) (hd : f.natDegree ≤ k)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → f.eval z ≠ 0) (u : ℂ) (hu : ‖u‖ < 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    (k : ℂ) * f.eval z + (u - z) * f.derivative.eval z ≠ 0 := by
  classical
  have hcard : f.roots.card = f.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits f)
  obtain ⟨b, hb⟩ := enumerate_multiset_product f.roots
  have hfac : f = C f.leadingCoeff * ∏ i, (X - C (b i)) := by
    rw [← hb]
    exact (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have hout (i : Fin f.roots.card) : 1 ≤ ‖b i‖ := by
    by_contra! h
    apply hf (b i) h
    have e := congrArg (Polynomial.eval (b i)) hfac
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at e
    rw [e, prod_eq_zero (mem_univ i) (by simp), mul_zero]
  have hn (i : Fin f.roots.card) : z - b i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    rw [h] at hz
    exact hz.not_ge (hout i)
  let S := ∑ i, (z - b i)⁻¹
  have hs : ‖(1 - star z * z) * S + (k : ℂ) * star z‖ ≤ k := by
    let v i := (1 - star z * z) * (z - b i)⁻¹ + star z
    have hv : ‖∑ i, v i‖ ≤ (f.roots.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have h := sum_le_sum (s := univ) (fun i _ => reciprocal_in_disk z (b i) hz (hout i))
      simpa [v] using h
    have hm : f.roots.card ≤ k := hcard.trans_le hd
    have he : (1 - star z * z) * S + (k : ℂ) * star z =
        ∑ i, v i + ((k - f.roots.card : ℕ) : ℂ) * star z := by
      unfold v S
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hm]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_star, Complex.norm_natCast]
    have h := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (k - f.roots.card)) hz.le
    rw [Nat.cast_sub hm] at h ⊢
    linarith only [hv, h]
  intro hp
  rw [log_deriv hfac hn] at hp
  have he : (z - u) * S = (k : ℂ) := by
    apply mul_left_cancel₀ (hf z hz)
    unfold S
    linear_combination -hp
  have hstrict : ‖z - u‖ < ‖1 - star z * u‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← sub_pos, disk_identity]
    exact mul_pos (in_disk hz) (in_disk hu)
  have hmul : (z - u) * ((1 - star z * z) * S + (k : ℂ) * star z) =
      (k : ℂ) * (1 - star z * u) := by
    linear_combination (1 - star z * z) * he
  have hnrm := congrArg norm hmul
  rw [norm_mul, norm_mul, Complex.norm_natCast] at hnrm
  have h := mul_le_mul_of_nonneg_left hs (norm_nonneg (z - u))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  linarith only [hnrm, h, mul_lt_mul_of_pos_left hstrict hk']

/-- The top-degree term cancels, also when the input has degree below k. -/
theorem polar_degree {f : Polynomial ℂ} {k : ℕ} (hk : 0 < k)
    (hd : f.natDegree ≤ k) (u : ℂ) :
    (C (k : ℂ) * f + (C u - X) * derivative f).natDegree ≤ k - 1 := by
  let g := C (k : ℂ) * f + (C u - X) * derivative f
  have hc (j : ℕ) (hj : k ≤ j) : g.coeff j = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    unfold g
    rw [sub_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      coeff_derivative, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < i.succ + 1 by omega)]
    rcases hj.eq_or_lt with rfl | hlt
    · push_cast
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i.succ by omega)]
      ring
  change g.natDegree ≤ k - 1
  by_contra! h
  have hn : g ≠ 0 := by intro he; simp [he] at h
  exact (leadingCoeff_ne_zero.mpr hn) ((coeff_natDegree (p := g)).symm.trans (hc _ (by omega)))

end
end Borcea.Small
