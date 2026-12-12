import Borcea.Step8C
import Mathlib.Algebra.Polynomial.Reverse

/-!
# An elementary symmetric function bound by compression

Section 2 requires uniform bounds for the normalized elementary symmetric
functions of a centered list. Schoenberg's inequality gives a convenient
alternative to Cauchy estimates. Each differentiation reduces the size of
the list and preserves the normalized coefficients. The squared norm
budget for a centered list of length m, divided by m(m−1), never increases.
-/
namespace Borcea
open Polynomial Matrix
noncomputable section
namespace TailCoeff

variable {m : ℕ}
private theorem row_norm (M : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    (∑ j, ‖M i j‖^2) = ((M * M.conjTranspose) i i).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem row (z : Fin (m+1) → ℂ) (U : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (hV : U.conjTranspose * U = 1) (i : Fin (m+1)) :
    (∑ j, ‖(U * Matrix.diagonal z * U.conjTranspose) i j‖^2) =
      ∑ j, Complex.normSq (U i j) * ‖z j‖^2 := by
  rw [row_norm, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ U.conjTranspose U, hV, Matrix.mul_one, ← row_norm]
  simp [Matrix.mul_diagonal, mul_pow, Complex.normSq_eq_norm_sq]

private theorem schoenberg (z : Fin (m+1) → ℂ) (hz : ∑ i, z i = 0)
    (U : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (hV : U.conjTranspose * U = 1)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1)) :
    (∑ j : Fin m, ‖(U * Matrix.diagonal z * U.conjTranspose) j.succ j.succ‖^2) ≤
      ((m : ℝ)-1) / ((m : ℝ)+1) * ∑ i, ‖z i‖^2 := by
  let M := U * Matrix.diagonal z * U.conjTranspose
  have h₀ : M 0 0 = 0 := by
    unfold M
    rw [Matrix.mul_apply]
    calc
      _ = ∑ i, (Complex.normSq (U 0 i) : ℂ) * z i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
          Complex.normSq_eq_conj_mul_self]
        ring
      _ = 0 := by simp only [hflat, ← Finset.mul_sum, hz, mul_zero]
  have hrow : (∑ j, ‖M 0 j‖^2) = 1 / ((m : ℝ)+1) * ∑ i, ‖z i‖^2 := by
    unfold M
    rw [row z U hV]
    simp only [hflat, Finset.mul_sum]
  have hcol : (∑ i, ‖M i 0‖^2) = 1 / ((m : ℝ)+1) * ∑ i, ‖z i‖^2 := by
    have h := row (fun i => star (z i)) U hV 0
    have he : M.conjTranspose = U * Matrix.diagonal (fun i => star (z i)) * U.conjTranspose := by
      simp [M, Matrix.mul_assoc]; rfl
    rw [← he] at h
    simpa [hflat, Finset.mul_sum] using h
  have htotal : (∑ i, ∑ j, ‖M i j‖^2) = ∑ i, ‖z i‖^2 := by
    unfold M
    simp_rw [row z U hV]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, unitary_col_normSq8 U hV, one_mul]
  have hbound : (∑ i : Fin m, ‖M i.succ i.succ‖^2) ≤
      ∑ i : Fin m, ∑ j : Fin m, ‖M i.succ j.succ‖^2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (f := fun j : Fin m => ‖M i.succ j.succ‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Fin.sum_univ_succ, hrow] at htotal
  simp_rw [Fin.sum_univ_succ (f := fun j => ‖M (Fin.succ _) j‖^2), Finset.sum_add_distrib] at htotal
  rw [Fin.sum_univ_succ, h₀, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hcol
  rw [hcol] at htotal
  rw [show ((m : ℝ)-1) / ((m : ℝ)+1) = 1-2*(1/((m:ℝ)+1)) by field_simp; ring]
  exact hbound.trans (by linarith only [htotal])


private theorem contract (hm : 0 < m) (z : Fin (m+1) → ℂ) (hz : ∑ i, z i = 0) :
    ∃ w : Fin m → ℂ, (∑ j, w j) = 0 ∧
      (∑ j, ‖w j‖^2) ≤ ((m : ℝ)-1) / ((m : ℝ)+1) * ∑ i, ‖z i‖^2 ∧
      (∏ i, (X-C (w i))) = C (((m:ℂ)+1)⁻¹) * derivative (∏ i, (X-C (z i))) := by
  obtain ⟨U,hU,hV,hflat,htri⟩ := exists_flat_triangular8C z
  let w := fun j : Fin m => (U * Matrix.diagonal z * U.conjTranspose) j.succ j.succ
  have hc := compression_charpoly8B z U hU hV hflat
  rw [Matrix.charpoly_of_upperTriangular _ htri] at hc
  refine ⟨w,?_,schoenberg z hz U hV hflat,hc⟩
  have hw : (∏ i, (X-C (w i))).coeff (m-1) = -(∑ j, w j) := by
    simpa using prod_X_sub_C_coeff_card_pred Finset.univ w (by simpa using hm)
  have hz' : (∏ i, (X-C (z i))).coeff m = 0 := by
    simpa [hz] using prod_X_sub_C_coeff_card_pred Finset.univ z (by simp)
  change (∏ i, (X-C (w i))) = _ at hc
  rw [hc, coeff_C_mul, coeff_derivative, Nat.sub_add_cancel hm, hz', zero_mul, mul_zero] at hw
  exact neg_eq_zero.mp hw.symm

/-- One normalized coefficient, read at distance j from the leading term. -/
private def N (z : Fin m → ℂ) (j : ℕ) :=
  (∏ i, (X-C (z i))).coeff (m-j) / (m.choose j : ℂ)

private theorem normalize {j : ℕ} (hj : j ≤ m) {z : Fin (m+1) → ℂ} {w : Fin m → ℂ}
    (hw : (∏ i, (X-C (w i))) = C (((m:ℂ)+1)⁻¹) * derivative (∏ i, (X-C (z i)))) :
    N z j = N w j := by
  have hm : (m : ℂ)+1 ≠ 0 := degree_complex_ne_zero m
  have hc : (m.choose j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hd : ((m+1).choose j : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show j ≤ m+1 by omega)).ne'
  have he : (m.choose j : ℂ)*((m:ℂ)+1) = ((m+1).choose j : ℂ)*((↑(m-j):ℂ)+1) := by
    exact_mod_cast (show m.choose j * (m+1) = (m+1).choose j * (m-j+1) by
      rw [Nat.choose_mul_succ_eq, show m + 1 - j = m-j+1 by omega])
  unfold N
  rw [hw, coeff_C_mul, coeff_derivative, show m + 1 - j = m-j+1 by omega]
  field_simp
  linear_combination (∏ i, (X-C (z i))).coeff (m-j+1) * he

private theorem estimate {j : ℕ} (hj : 1 ≤ j) (hm : j ≤ m) {u : ℝ}
    (z : Fin m → ℂ) (hz : ∑ i, z i = 0) (ht : (∑ i, ‖z i‖^2) ≤ (m:ℝ)*((m:ℝ)-1)*u) :
    ‖N z j‖^2 ≤ (((j:ℝ)-1)*u)^j := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : N z j = ∏ i, -z i := by
      simp [N, coeff_zero_eq_eval_zero, eval_prod]
    have hp : 0 < (j:ℝ) := by exact_mod_cast hj
    rw [h,norm_prod,← Finset.prod_pow]
    simp_rw [norm_neg]
    apply (amgm_fin_pow hj (fun i => ‖z i‖^2) (fun _ => sq_nonneg _)).trans
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hp]
    linarith only [ht]
  | succ m hm ih =>
    obtain ⟨w,hz',ht',hw⟩ := contract (by omega) z hz
    rw [normalize hm hw]
    apply ih w hz'
    have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    apply ht'.trans
    rw [Nat.cast_succ] at ht
    apply (mul_le_mul_of_nonneg_left ht (div_nonneg (by linarith) (by positivity) :
      0 ≤ ((m:ℝ)-1) / ((m:ℝ)+1))).trans
    exact le_of_eq (by field_simp; ring)

private theorem reflect_product (ε : Fin m → ℂ) (s : Finset (Fin m)) :
    reflect s.card (∏ i ∈ s, (X-C (-ε i))) = ∏ i ∈ s, (1+X*C (ε i)) := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_comm, Finset.prod_insert hi,
      Finset.prod_insert hi, reflect_mul _ _ (by simp : (X-C (-ε i)).natDegree ≤ 1)
       (by simp only [natDegree_finset_prod_X_sub_C_eq_card, le_refl] : (∏ j ∈ s, (X-C (-ε j))).natDegree ≤ s.card), ih,
      reflect_sub, reflect_one_X, reflect_C]
    rw [map_neg,pow_one,neg_mul,sub_neg_eq_add,mul_comm (C (ε i))]

theorem schoenberg_coeff {j : ℕ} (hj : 1 ≤ j) (hm : j ≤ m) (h : 2 ≤ m)
    (ε : Fin m → ℂ) (hz : ∑ i, ε i = 0) {t : ℝ} (ht : (∑ i, ‖ε i‖^2) ≤ (m:ℝ)*t) :
    ‖(∏ i, (1+X*C (ε i))).coeff j / (m.choose j : ℂ)‖^2 ≤
      ((((j:ℝ)-1)/((m:ℝ)-1))*t)^j := by
  have h' : 2 ≤ (m:ℝ) := by exact_mod_cast h
  rw [← reflect_product ε Finset.univ, Finset.card_univ, Fintype.card_fin, coeff_reflect,
    revAt_le hm, div_mul_eq_mul_div, mul_div_assoc]
  apply estimate hj hm (u := t/((m:ℝ)-1)) (fun i => -ε i) (by simp [hz])
  simp_rw [norm_neg]
  exact ht.trans_eq (by have : (m:ℝ)-1 ≠ 0 := by linarith
                        field_simp)
end TailCoeff
end
end Borcea
