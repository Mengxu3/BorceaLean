import Borcea.Step8

open scoped BigOperators
open Polynomial

namespace Borcea
noncomputable section

/-! # Step 8B: the differentiator identity via adjugates

The compression identity is established for every unitary matrix with a flat
first row. No Schur existence theorem is assumed as an axiom. The last theorem
is a conditional bridge: a unitary with triangular compressed block suffices
for the Malamud–Pereira weights. Existence of that unitary is a separate task.
-/

/-- The product rule written as a finite sum of deleted factors. -/
theorem derivative_finset_linear8B {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) :
    derivative (∏ i ∈ s, (X - C (z i))) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (z j)) := by
  have h := Polynomial.derivative_prod (s := s.val)
    (f := fun i => X - C (z i))
  simp only [Polynomial.derivative_X_sub_C, mul_one] at h
  exact h

/-- Adjugate of a matrix with a specified two-sided inverse. -/
theorem adjugate_of_inverse8B {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (U V : Matrix ι ι R) (hUV : U * V = 1) :
    U.adjugate = U.det • V := by
  calc
    U.adjugate = U.adjugate * (U * V) := by rw [hUV, mul_one]
    _ = (U.adjugate * U) * V := by rw [mul_assoc]
    _ = U.det • V := by
      rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]

/-- Similarity covariance of the adjugate, even over a commutative ring. -/
theorem adjugate_similarity8B {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (U V A : Matrix ι ι R)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    (U * A * V).adjugate = U * A.adjugate * V := by
  have hd : V.det * U.det = 1 := by
    rw [← Matrix.det_mul, hVU, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    adjugate_of_inverse8B V U hVU, adjugate_of_inverse8B U V hUV]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, hd, one_smul, mul_assoc]

/-- A scalar characteristic-matrix term is a scalar multiple of the identity. -/
theorem scalar_as_smul8B {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (r : R) :
    Matrix.scalar ι r = r • (1 : Matrix ι ι R) := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [Matrix.scalar_apply, Matrix.smul_apply]
  · simp [Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply, h]

/-- The polynomial characteristic matrix respects similarity. -/
theorem charmatrix_similarity8B {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V A : Matrix ι ι ℂ) (hUV : U * V = 1) :
    (U * A * V).charmatrix =
      (C : ℂ →+* Polynomial ℂ).mapMatrix U * A.charmatrix *
        (C : ℂ →+* Polynomial ℂ).mapMatrix V := by
  let F : Matrix ι ι ℂ →+* Matrix ι ι (Polynomial ℂ) :=
    (C : ℂ →+* Polynomial ℂ).mapMatrix
  have hF : F U * F V = 1 := by rw [← map_mul, hUV, map_one]
  change Matrix.scalar ι X - F (U * A * V) =
    F U * (Matrix.scalar ι X - F A) * F V
  rw [map_mul, map_mul, scalar_as_smul8B, mul_sub, sub_mul]
  have hs : F U * ((X : Polynomial ℂ) • (1 : Matrix ι ι (Polynomial ℂ))) * F V =
      (X : Polynomial ℂ) • (1 : Matrix ι ι (Polynomial ℂ)) := by
    rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hF]
  rw [hs]

/-- The bottom-right principal submatrix of a matrix indexed by Fin (m+1). -/
def trailingBlock8B {m : ℕ} {R : Type*}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) R :=
  A.submatrix Fin.succ Fin.succ

/-- The (0,0) cofactor is the determinant of the trailing block. -/
theorem adjugate_zero_zero8B {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    A.adjugate 0 0 = (trailingBlock8B A).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have he : (0 : Fin (m + 1)).succAbove = (Fin.succ : Fin m → Fin (m + 1)) :=
    funext Fin.zero_succAbove
  rw [he]
  simp [trailingBlock8B]

/-- Taking the characteristic matrix commutes with taking the trailing block. -/
theorem charmatrix_trailing8B {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    trailingBlock8B A.charmatrix = (trailingBlock8B A).charmatrix := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [trailingBlock8B]
  · have hs : i.succ ≠ j.succ := by
      intro he
      exact h (Fin.succ_injective _ he)
    simp [trailingBlock8B, Matrix.charmatrix_apply_ne, h, hs]

/-- The characteristic polynomial of the compression is its parent cofactor. -/
theorem charpoly_trailing8B {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (trailingBlock8B A).charpoly = A.charmatrix.adjugate 0 0 := by
  rw [adjugate_zero_zero8B, charmatrix_trailing8B, Matrix.charpoly]

/-- Each diagonal entry of the adjugate of a diagonal characteristic matrix
    is the product obtained by deleting the corresponding root. -/
theorem adjugate_charmatrix_diagonal8B {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) :
    (Matrix.diagonal z).charmatrix.adjugate =
      Matrix.diagonal (fun i => ∏ j ∈ Finset.univ.erase i, (X - C (z j))) := by
  rw [Matrix.charmatrix_diagonal, Matrix.adjugate_diagonal]

/-- A flat unitary first row supplies equal weights in the cofactor sum. -/
theorem flat_cofactor_sum8B {m : ℕ}
    (z : Fin (m + 1) → ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1)) :
    ((C : ℂ →+* Polynomial ℂ).mapMatrix U *
      (Matrix.diagonal z).charmatrix.adjugate *
      (C : ℂ →+* Polynomial ℂ).mapMatrix U.conjTranspose) 0 0 =
      C (((m : ℂ) + 1)⁻¹) * derivative (∏ i, (X - C (z i))) := by
  rw [adjugate_charmatrix_diagonal8B, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply]
  rw [derivative_finset_linear8B, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hnorm : U 0 i * star (U 0 i) = ((m : ℂ) + 1)⁻¹ := by
    rw [Complex.star_def, Complex.mul_conj, hflat i]
    push_cast <;> simp [one_div]
  calc
    C (U 0 i) * (∏ j ∈ Finset.univ.erase i, (X - C (z j))) *
        C (star (U 0 i)) =
        (C (U 0 i) * C (star (U 0 i))) *
          (∏ j ∈ Finset.univ.erase i, (X - C (z j))) := by ring
    _ = _ := by rw [← map_mul, hnorm]

/-- Differentiator identity for any flat unitary first row.
    The formula is polynomial-valued, so repeated roots cause no difficulty. -/
theorem compression_charpoly8B {m : ℕ}
    (z : Fin (m + 1) → ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U * U.conjTranspose = 1)
    (hV : U.conjTranspose * U = 1)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1)) :
    (trailingBlock8B (U * Matrix.diagonal z * U.conjTranspose)).charpoly =
      C (((m : ℂ) + 1)⁻¹) * derivative (∏ i, (X - C (z i))) := by
  let F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ →+*
      Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ) :=
    (C : ℂ →+* Polynomial ℂ).mapMatrix
  have hUF : F U * F U.conjTranspose = 1 := by rw [← map_mul, hU, map_one]
  have hVF : F U.conjTranspose * F U = 1 := by rw [← map_mul, hV, map_one]
  rw [charpoly_trailing8B, charmatrix_similarity8B U U.conjTranspose _ hU]
  change (F U * (Matrix.diagonal z).charmatrix * F U.conjTranspose).adjugate 0 0 = _
  rw [adjugate_similarity8B _ _ _ hUF hVF]
  exact flat_cofactor_sum8B z U hflat

/-- The identity in the project's distinguished-root convention. -/
theorem target_compression_charpoly8B {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U * U.conjTranspose = 1)
    (hV : U.conjTranspose * U = 1)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1)) :
    C ((m : ℂ) + 1) *
      (trailingBlock8B (U * Matrix.diagonal (allRoots8 a y) * U.conjTranspose)).charpoly =
      (targetPolynomial a y).derivative := by
  rw [compression_charpoly8B _ U hU hV hflat, ← target_as_full_product8,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ (degree_complex_ne_zero m), map_one, one_mul]

/-- A triangular compression identifies its diagonal with a full critical
    factorization. This requires no distinct-root assumption. -/
theorem triangular_compression_factorization8B {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U * U.conjTranspose = 1)
    (hV : U.conjTranspose * U = 1)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1))
    (htri : (trailingBlock8B
      (U * Matrix.diagonal (allRoots8 a y) * U.conjTranspose)).BlockTriangular id) :
    CriticalFactorization a y
      (fun j => (U * Matrix.diagonal (allRoots8 a y) * U.conjTranspose) j.succ j.succ) := by
  have hc := target_compression_charpoly8B a y U hU hV hflat
  rw [Matrix.charpoly_of_upperTriangular _ htri] at hc
  exact hc.symm

/-- Conditional bridge to Step 8A. The existence of a flat unitary with
    triangular trailing block is the remaining spectral construction. -/
theorem weights_and_factorization_of_triangular8B {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U * U.conjTranspose = 1)
    (hV : U.conjTranspose * U = 1)
    (hflat : ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1))
    (htri : (trailingBlock8B
      (U * Matrix.diagonal (allRoots8 a y) * U.conjTranspose)).BlockTriangular id) :
    ∃ w : Fin m → ℂ, CriticalFactorization a y w ∧
      Nonempty (SchurWeights8 (allRoots8 a y) w) := by
  refine ⟨fun j => (U * Matrix.diagonal (allRoots8 a y) * U.conjTranspose) j.succ j.succ,
    triangular_compression_factorization8B a y U hU hV hflat htri, ?_⟩
  exact schurWeights_of_unitary8 _ _ U hU hV hflat (fun _ => rfl)

end
end Borcea

#print axioms Borcea.derivative_finset_linear8B
#print axioms Borcea.adjugate_of_inverse8B
#print axioms Borcea.adjugate_similarity8B
#print axioms Borcea.scalar_as_smul8B
#print axioms Borcea.charmatrix_similarity8B
#print axioms Borcea.adjugate_zero_zero8B
#print axioms Borcea.charmatrix_trailing8B
#print axioms Borcea.charpoly_trailing8B
#print axioms Borcea.adjugate_charmatrix_diagonal8B
#print axioms Borcea.flat_cofactor_sum8B
#print axioms Borcea.compression_charpoly8B
#print axioms Borcea.target_compression_charpoly8B
#print axioms Borcea.triangular_compression_factorization8B
#print axioms Borcea.weights_and_factorization_of_triangular8B
