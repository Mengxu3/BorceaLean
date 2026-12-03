import Borcea.Step7

open scoped BigOperators
open Polynomial

namespace Borcea
noncomputable section

/-! # Step 8A: Schur-weight algebra and an unconditional centroid identity

The spectral existence theorem is deliberately NOT assumed as an axiom.
The structure `SchurWeights8` records the conclusion that the later
compression/Schur construction must establish. All uses of it are explicit.
The centroid identity is independently proved from polynomial coefficients.
-/

/-- All roots, including the distinguished root at index zero. -/
def allRoots8 {m : ℕ} (a : ℂ) (y : Fin m → ℂ) : Fin (m + 1) → ℂ :=
  Fin.cons a y

theorem allRoots8_zero {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    allRoots8 a y 0 = a := by simp [allRoots8]

theorem allRoots8_succ {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (i : Fin m) :
    allRoots8 a y i.succ = y i := by simp [allRoots8]

theorem allRoots8_sum {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    (∑ i, allRoots8 a y i) = a + ∑ i, y i := by
  simp only [Fin.sum_univ_succ, allRoots8_zero, allRoots8_succ]

theorem allRoots8_norm_sum {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    (∑ i, ‖allRoots8 a y i‖) = ‖a‖ + otherBudget y 0 := by
  rw [Fin.sum_univ_succ, allRoots8_zero] <;> simp [allRoots8_succ, otherBudget]

theorem target_as_full_product8 {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    targetPolynomial a y = ∏ i, (X - C (allRoots8 a y i)) := by
  rw [Fin.prod_univ_succ, allRoots8_zero] <;> simp only [allRoots8_succ, targetPolynomial]

/-- Vieta's formula for the coefficient just below the leading term. -/
theorem target_penultimate_coeff8 {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).coeff m = -(a + ∑ i, y i) := by
  classical
  have hp := Polynomial.prod_X_sub_C_coeff_card_pred
    (Finset.univ : Finset (Fin (m + 1))) (allRoots8 a y)
    (by simp)
  rw [target_as_full_product8]
  have hp' : (∏ i, (X - C (allRoots8 a y i))).coeff m =
      -(∑ i, allRoots8 a y i) := by simpa using hp
  rw [hp', allRoots8_sum]

/-- The centroid identity does not need the Schur decomposition. -/
theorem critical_centroid_mul8 {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y w : Fin m → ℂ) (hf : CriticalFactorization a y w) :
    ((m : ℂ) + 1) * (∑ j, w j) = (m : ℂ) * (a + ∑ i, y i) := by
  classical
  have hp := Polynomial.prod_X_sub_C_coeff_card_pred
    (Finset.univ : Finset (Fin m)) w (by simpa using hm)
  have hp' : (∏ j, (X - C (w j))).coeff (m - 1) = -(∑ j, w j) := by
    simpa using hp
  have hi : m - 1 + 1 = m := by omega
  unfold CriticalFactorization at hf
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff (m - 1)) hf
  dsimp only at hc
  rw [Polynomial.coeff_derivative, hi, target_penultimate_coeff8,
    Polynomial.coeff_C_mul, hp'] at hc
  have hiC : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
    exact_mod_cast hi
  rw [hiC] at hc
  linear_combination hc

/-- Equality of the arithmetic means, counting multiplicity. -/
theorem critical_centroid8 {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y w : Fin m → ℂ) (hf : CriticalFactorization a y w) :
    (∑ j, w j) / (m : ℂ) = (a + ∑ i, y i) / ((m : ℂ) + 1) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  apply (div_eq_div_iff hmC (degree_complex_ne_zero m)).2
  have hc := critical_centroid_mul8 hm a y w hf
  calc
    (∑ j, w j) * ((m : ℂ) + 1) = ((m : ℂ) + 1) * (∑ j, w j) := mul_comm _ _
    _ = (m : ℂ) * (a + ∑ i, y i) := hc
    _ = (a + ∑ i, y i) * (m : ℂ) := mul_comm _ _

/-- Rectangular stochastic weights of the manuscript, with n=m+1. -/
structure SchurWeights8 {m : ℕ} (z : Fin (m + 1) → ℂ)
    (w : Fin m → ℂ) where
  p : Fin m → Fin (m + 1) → ℝ
  nonneg : ∀ j i, 0 ≤ p j i
  row_sum : ∀ j, (∑ i, p j i) = 1
  col_sum : ∀ i, (∑ j, p j i) = (m : ℝ) / ((m : ℝ) + 1)
  barycentre : ∀ j, w j = ∑ i, (p j i : ℂ) * z i

/-- Squared moduli of a full orthonormal frame give rectangular weights.
    This is the coordinate form of the step following unitary Schur
    triangularization. The first row is the flat unit vector.
    The existence of such a frame with these diagonal entries is a separate
    spectral theorem, not proved by this lemma. -/
theorem schurWeights_of_frame8 {m : ℕ}
    (z : Fin (m + 1) → ℂ) (w : Fin m → ℂ)
    (U : Fin (m + 1) → Fin (m + 1) → ℂ)
    (hrow : ∀ j, (∑ i, Complex.normSq (U j i)) = 1)
    (hcol : ∀ i, (∑ j, Complex.normSq (U j i)) = 1)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1))
    (hdiag : ∀ j, w j = ∑ i, U j.succ i * z i * star (U j.succ i)) :
    Nonempty (SchurWeights8 z w) := by
  refine ⟨{ p := fun j i => Complex.normSq (U j.succ i)
            nonneg := fun j i => Complex.normSq_nonneg _
            row_sum := fun j => hrow j.succ
            col_sum := ?_
            barycentre := ?_ }⟩
  · intro i
    have hc := hcol i
    rw [Fin.sum_univ_succ, hflat] at hc
    have hn : (m : ℝ) + 1 ≠ 0 := by positivity
    have he : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
      field_simp [hn] <;> ring
    calc
      (∑ j : Fin m, Complex.normSq (U j.succ i)) = 1 - 1 / ((m : ℝ) + 1) := by linarith
      _ = _ := he
  · intro j
    rw [hdiag j]
    apply Finset.sum_congr rfl
    intro i _
    calc
      U j.succ i * z i * star (U j.succ i) =
          (star (U j.succ i) * U j.succ i) * z i := by ring
      _ = _ := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

/-- The row normalization follows from the matrix unitary identity. -/
theorem unitary_row_normSq8 {m : ℕ}
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U * U.conjTranspose = 1) (j : Fin (m + 1)) :
    (∑ i, Complex.normSq (U j i)) = 1 := by
  have hc : (∑ i, U j i * star (U j i)) = 1 := by
    have he := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => M j j) hU
    simpa [Matrix.mul_apply] using he
  calc
    (∑ i, Complex.normSq (U j i)) = (∑ i, U j i * star (U j i)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    _ = 1 := by rw [hc] <;> rfl

/-- The column normalization follows from the other unitary identity. -/
theorem unitary_col_normSq8 {m : ℕ}
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U.conjTranspose * U = 1) (i : Fin (m + 1)) :
    (∑ j, Complex.normSq (U j i)) = 1 := by
  have hc : (∑ j, star (U j i) * U j i) = 1 := by
    have he := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => M i i) hU
    simpa [Matrix.mul_apply] using he
  calc
    (∑ j, Complex.normSq (U j i)) = (∑ j, star (U j i) * U j i).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    _ = 1 := by rw [hc] <;> rfl

/-- Matrix interface: it suffices to construct a unitary Schur basis with
    flat first row and the prescribed diagonal in the compressed block. -/
theorem schurWeights_of_unitary8 {m : ℕ}
    (z : Fin (m + 1) → ℂ) (w : Fin m → ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U * U.conjTranspose = 1)
    (hV : U.conjTranspose * U = 1)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1))
    (hdiag : ∀ j : Fin m,
      w j = (U * Matrix.diagonal z * U.conjTranspose) j.succ j.succ) :
    Nonempty (SchurWeights8 z w) := by
  apply schurWeights_of_frame8 z w U
    (unitary_row_normSq8 U hU) (unitary_col_normSq8 U hV) hflat
  intro j
  rw [hdiag j, Matrix.mul_apply] <;> simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

/-- Row normalization makes the barycentric formula translation invariant. -/
def schurWeights_translate8 {m : ℕ} {z : Fin (m + 1) → ℂ}
    {w : Fin m → ℂ} (S : SchurWeights8 z w) (c : ℂ) :
    SchurWeights8 (fun i => z i - c) (fun j => w j - c) := by
  refine { p := S.p, nonneg := S.nonneg, row_sum := S.row_sum,
           col_sum := S.col_sum, barycentre := ?_ }
  intro j
  have hr : (∑ i, (S.p j i : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, S.row_sum] <;> simp
  rw [S.barycentre j]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr, one_mul]

/-- One row of the stochastic matrix bounds the norm of one critical point. -/
theorem schurWeights_row_norm8 {m : ℕ} {z : Fin (m + 1) → ℂ}
    {w : Fin m → ℂ} (S : SchurWeights8 z w) (j : Fin m) :
    ‖w j‖ ≤ ∑ i, S.p j i * ‖z i‖ := by
  rw [S.barycentre j]
  calc
    ‖∑ i, (S.p j i : ℂ) * z i‖ ≤ ∑ i, ‖(S.p j i : ℂ) * z i‖ :=
      norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, Complex.norm_of_nonneg (S.nonneg j i)]

/-- Sum of the row estimates, using the column normalization. -/
theorem schurWeights_norm_budget8 {m : ℕ} {z : Fin (m + 1) → ℂ}
    {w : Fin m → ℂ} (S : SchurWeights8 z w) :
    (∑ j, ‖w j‖) ≤ ((m : ℝ) / ((m : ℝ) + 1)) * ∑ i, ‖z i‖ := by
  calc
    (∑ j, ‖w j‖) ≤ ∑ j, ∑ i, S.p j i * ‖z i‖ :=
      Finset.sum_le_sum (fun j _ => schurWeights_row_norm8 S j)
    _ = ∑ i, ∑ j, S.p j i * ‖z i‖ := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_mul, S.col_sum, Finset.mul_sum]

/-- The same norm budget with an arbitrary translated origin. -/
theorem schurWeights_translated_budget8 {m : ℕ} {z : Fin (m + 1) → ℂ}
    {w : Fin m → ℂ} (S : SchurWeights8 z w) (c : ℂ) :
    (∑ j, ‖w j - c‖) ≤ ((m : ℝ) / ((m : ℝ) + 1)) * ∑ i, ‖z i - c‖ := by
  exact schurWeights_norm_budget8 (schurWeights_translate8 S c)

/-- A real version of the centre h = ma/(m+1). -/
def realCentre8 (m : ℕ) (a : ℝ) : ℝ := (m : ℝ) * a / ((m : ℝ) + 1)

theorem realCentre8_cast (m : ℕ) (a : ℝ) :
    (realCentre8 m a : ℂ) = gcCentre m (a : ℂ) := by
  unfold realCentre8 gcCentre
  push_cast <;> rfl

theorem realCentre8_nonneg (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ realCentre8 m a := by
  unfold realCentre8
  positivity

/-- The manuscript's inequality sum |w_j| ≤ m+h follows from the weights
    and the normalized root budget. -/
theorem normalized_critical_budget8 {m : ℕ} (a : ℝ)
    (y w : Fin m → ℂ) (ha : 0 ≤ a)
    (hb : otherBudget y 0 = (m : ℝ) + 1)
    (S : SchurWeights8 (allRoots8 (a : ℂ) y) w) :
    (∑ j, ‖w j‖) ≤ (m : ℝ) + realCentre8 m a := by
  have hw := schurWeights_norm_budget8 S
  rw [allRoots8_norm_sum, Complex.norm_of_nonneg ha, hb] at hw
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  calc
    (∑ j, ‖w j‖) ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (a + ((m : ℝ) + 1)) := hw
    _ = _ := by
      unfold realCentre8
      field_simp [hn] <;> ring

/-- The inverse distances in the normalized excluded disc. -/
def reciprocal8 (h : ℝ) {m : ℕ} (w : Fin m → ℂ) (j : Fin m) : ℂ :=
  ((h : ℂ) - w j)⁻¹

theorem reciprocal_norm_lt_one8 {m : ℕ} (h : ℝ) (w : Fin m → ℂ)
    (hex : ∀ j, 1 < ‖(h : ℂ) - w j‖) (j : Fin m) :
    ‖reciprocal8 h w j‖ < 1 := by
  rw [reciprocal8, norm_inv]
  have hp : 0 < ‖(h : ℂ) - w j‖ := by linarith [hex j]
  rw [← one_div]
  apply (div_lt_iff₀ hp).2
  simpa using hex j

theorem reciprocal_linear_identity8 {m : ℕ} (h : ℝ) (w : Fin m → ℂ)
    (hex : ∀ j, 1 < ‖(h : ℂ) - w j‖) (j : Fin m) :
    (h : ℂ) * reciprocal8 h w j = 1 + w j * reciprocal8 h w j := by
  have hz : (h : ℂ) - w j ≠ 0 := by
    intro hz
    have hh := hex j
    rw [hz, norm_zero] at hh
    norm_num at hh
  unfold reciprocal8
  have hi : ((h : ℂ) - w j) * ((h : ℂ) - w j)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc
    (h : ℂ) * ((h : ℂ) - w j)⁻¹ =
        ((h : ℂ) - w j) * ((h : ℂ) - w j)⁻¹ + w j * ((h : ℂ) - w j)⁻¹ := by ring
    _ = _ := by rw [hi]

/-- A pointwise real-part bound, avoiding division by the real centre. -/
theorem reciprocal_re_bound8 {m : ℕ} (h : ℝ) (w : Fin m → ℂ)
    (hex : ∀ j, 1 < ‖(h : ℂ) - w j‖) (j : Fin m) :
    1 - ‖w j‖ ≤ h * (reciprocal8 h w j).re := by
  have hq := reciprocal_norm_lt_one8 h w hex j
  have he := congrArg Complex.re (reciprocal_linear_identity8 h w hex j)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re, Complex.one_re] at he
  have hl : -(‖w j * reciprocal8 h w j‖) ≤ (w j * reciprocal8 h w j).re := by
    have hAbs := Complex.abs_re_le_norm (w j * reciprocal8 h w j)
    have hNeg : -(w j * reciprocal8 h w j).re ≤ |(w j * reciprocal8 h w j).re| := by
      simpa only [abs_neg] using le_abs_self (-(w j * reciprocal8 h w j).re)
    linarith only [hAbs, hNeg]
  have hn : ‖w j * reciprocal8 h w j‖ ≤ ‖w j‖ := by
    rw [norm_mul]
    calc
      ‖w j‖ * ‖reciprocal8 h w j‖ ≤ ‖w j‖ * 1 :=
        mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
      _ = _ := mul_one _
  simp only [Complex.mul_re] at hl
  linarith

/-- Endpoint lemma prerequisite: Re A ≥ -1 from the spectral budget.
    The spectral budget is explicit; no Schur existence claim is hidden. -/
theorem reciprocal_sum_re_lower8 {m : ℕ} (h : ℝ) (w : Fin m → ℂ)
    (hh : 0 < h)
    (hex : ∀ j, 1 < ‖(h : ℂ) - w j‖)
    (hb : (∑ j, ‖w j‖) ≤ (m : ℝ) + h) :
    -1 ≤ (∑ j, reciprocal8 h w j).re := by
  have hs : (∑ j : Fin m, (1 - ‖w j‖)) ≤ ∑ j, h * (reciprocal8 h w j).re :=
    Finset.sum_le_sum (fun j _ => reciprocal_re_bound8 h w hex j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hc : (∑ _j : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
  rw [hc] at hs
  have hre : (∑ j, reciprocal8 h w j).re = ∑ j, (reciprocal8 h w j).re := by
    exact Complex.re_sum _ _
  rw [← hre] at hs
  by_contra! hn
  have hbad := mul_lt_mul_of_pos_left hn hh
  linarith

/-- Apply the endpoint prerequisite directly to the normalized data, given
    the explicit Schur weight witness. -/
theorem normalized_reciprocal_sum_lower8 {m : ℕ} (hm : 0 < m)
    (a : ℝ) (y w : Fin m → ℂ) (ha : 0 < a)
    (hb : otherBudget y 0 = (m : ℝ) + 1)
    (hf : CriticalFactorization (a : ℂ) y w)
    (hex : ∀ q : ℂ, Critical (a : ℂ) y q →
      1 < ‖gcCentre m (a : ℂ) - q‖)
    (S : SchurWeights8 (allRoots8 (a : ℂ) y) w) :
    -1 ≤ (∑ j, reciprocal8 (realCentre8 m a) w j).re := by
  apply reciprocal_sum_re_lower8
  · unfold realCentre8
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    positivity
  · intro j
    rw [realCentre8_cast]
    exact hex (w j) (critical_of_factorization (a : ℂ) y w hf j)
  · exact normalized_critical_budget8 a y w ha.le hb S

end
end Borcea

#print axioms Borcea.allRoots8_zero
#print axioms Borcea.allRoots8_succ
#print axioms Borcea.allRoots8_sum
#print axioms Borcea.allRoots8_norm_sum
#print axioms Borcea.target_as_full_product8
#print axioms Borcea.target_penultimate_coeff8
#print axioms Borcea.critical_centroid_mul8
#print axioms Borcea.critical_centroid8
#print axioms Borcea.schurWeights_of_frame8
#print axioms Borcea.unitary_row_normSq8
#print axioms Borcea.unitary_col_normSq8
#print axioms Borcea.schurWeights_of_unitary8
#print axioms Borcea.schurWeights_translate8
#print axioms Borcea.schurWeights_row_norm8
#print axioms Borcea.schurWeights_norm_budget8
#print axioms Borcea.schurWeights_translated_budget8
#print axioms Borcea.realCentre8_cast
#print axioms Borcea.realCentre8_nonneg
#print axioms Borcea.normalized_critical_budget8
#print axioms Borcea.reciprocal_norm_lt_one8
#print axioms Borcea.reciprocal_linear_identity8
#print axioms Borcea.reciprocal_re_bound8
#print axioms Borcea.reciprocal_sum_re_lower8
#print axioms Borcea.normalized_reciprocal_sum_lower8
