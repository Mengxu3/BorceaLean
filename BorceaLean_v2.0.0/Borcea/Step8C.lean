import Borcea.Step8B

open scoped BigOperators Matrix

set_option maxHeartbeats 1000000
open Polynomial Matrix

namespace Borcea
noncomputable section

/-! # Step 8C: unitary completion, Schur induction, and Malamud–Pereira

This module proves the existence assumptions in Step8B by dimension induction.
No additional axioms or imported Schur theorem are assumed.
The script is intended for Mathlib v4.24.0; compilation is still required.
-/

/-- Extend a unit vector to a unitary matrix whose first adjoint column is that vector. -/
theorem unitary_completion8C {m : ℕ}
    (x : EuclideanSpace ℂ (Fin (m + 1))) (hx : ‖x‖ = 1) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
      ∀ i, U.conjTranspose i 0 = x i := by
  classical
  let s : Set (Fin (m + 1)) := {0}
  let f : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun _ => x
  have ho : Orthonormal ℂ (s.restrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 :=
      Set.mem_singleton_iff.mp (show i.val ∈ ({0} : Set (Fin (m + 1))) from i.property)
    have hj : j.val = 0 :=
      Set.mem_singleton_iff.mp (show j.val ∈ ({0} : Set (Fin (m + 1))) from j.property)
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp [f, Set.restrict, inner_self_eq_norm_sq_to_K, hx]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) =
      Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = x := by
    simpa [f] using hb 0 (by simp [s])
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of (fun i j => star (b i j))
  have hU : U * U.conjTranspose = 1 := by
    ext i j : 1
    have hh := (orthonormal_iff_ite.mp b.orthonormal) i j
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      PiLp.inner_apply, RCLike.inner_apply', Complex.star_def, mul_comm] using hh
  have hV : U.conjTranspose * U = 1 := by
    first
    | exact Matrix.mul_eq_one_comm.mp hU
    | exact mul_eq_one_comm.mp hU
    | exact (Matrix.mul_eq_one_comm U U.conjTranspose).mp hU
  refine ⟨U, hU, hV, ?_⟩
  intro i
  simp [U, Matrix.conjTranspose_apply, hb0]

/-- A normalized eigenvector exists in every positive complex matrix dimension. -/
theorem exists_unit_eigenvector8C {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ∃ (eig : ℂ) (u : EuclideanSpace ℂ (Fin (m + 1))),
      ‖u‖ = 1 ∧ ∀ i, (∑ j, A i j * u j) = eig * u i := by
  classical
  obtain ⟨eig, heig⟩ := Module.End.exists_eigenvalue A.toLin'
  obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
  have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  let v : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 x
  have hv0 : v ≠ 0 := by
    intro h
    apply hx0
    funext i
    have hi := congrArg (fun p : EuclideanSpace ℂ (Fin (m + 1)) => p i) h
    exact hi
  let r : ℝ := ‖v‖
  have hr : 0 < r := norm_pos_iff.mpr hv0
  let α : ℂ := (r : ℂ)⁻¹
  let u : EuclideanSpace ℂ (Fin (m + 1)) := α • v
  have hu : ‖u‖ = 1 := by
    change ‖α • v‖ = 1
    rw [norm_smul]
    change ‖(r : ℂ)⁻¹‖ * r = 1
    rw [norm_inv, Complex.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  have he := hx.apply_eq_smul
  have he' : A.toLin' (α • x) = eig • (α • x) := by
    rw [map_smul, he, smul_smul, smul_smul, mul_comm α eig]
  refine ⟨eig, u, hu, ?_⟩
  intro i
  have hi := congrFun he' i
  change (∑ j, A i j * (α * x j)) = eig * (α * x i)
  exact hi

/-- A unitary change of basis putting an eigenvector first makes the first
    column zero below the diagonal. -/
theorem first_column_zero8C {m : ℕ}
    (A U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U * U.conjTranspose = 1)
    (eig : ℂ) (u : EuclideanSpace ℂ (Fin (m + 1)))
    (hu : ∀ i, (∑ j, A i j * u j) = eig * u i)
    (hcol : ∀ i, U.conjTranspose i 0 = u i) :
    ∀ i : Fin m, (U * A * U.conjTranspose) i.succ 0 = 0 := by
  have hA : ∀ k, (A * U.conjTranspose) k 0 = eig * U.conjTranspose k 0 := by
    intro k
    simpa only [Matrix.mul_apply, hcol] using hu k
  intro i
  calc
    (U * A * U.conjTranspose) i.succ 0 =
        ∑ k, U i.succ k * (A * U.conjTranspose) k 0 := by
          rw [mul_assoc, Matrix.mul_apply]
    _ = eig * (U * U.conjTranspose) i.succ 0 := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hA]
      ring
    _ = 0 := by simp [hU, Matrix.one_apply]

/-- Embed a matrix as diag(1,V), using the same Fin convention as Step8B. -/
def lift8C {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => V i j)))

@[simp] theorem lift8C_zero_zero {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) :
    lift8C V 0 0 = 1 := by simp [lift8C]
@[simp] theorem lift8C_zero_succ {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    lift8C V 0 j.succ = 0 := by simp [lift8C]
@[simp] theorem lift8C_succ_zero {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    lift8C V i.succ 0 = 0 := by simp [lift8C]
@[simp] theorem lift8C_succ_succ {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    lift8C V i.succ j.succ = V i j := by simp [lift8C]

/-- Block embedding preserves the adjoint. -/
theorem lift_conjTranspose8C {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) :
    (lift8C V).conjTranspose = lift8C V.conjTranspose := by
  ext i j : 1
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.conjTranspose_apply]

/-- Block embedding preserves multiplication. -/
theorem lift_mul8C {m : ℕ} (V W : Matrix (Fin m) (Fin m) ℂ) :
    lift8C V * lift8C W = lift8C (V * W) := by
  ext i j : 1
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The identity embeds to the identity. -/
theorem lift_one8C (m : ℕ) :
    lift8C (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j : 1
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply] <;> exact Ne.symm (Fin.succ_ne_zero _)

/-- The first row is fixed by left multiplication by diag(1,V). -/
theorem lift_first_row8C {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (j : Fin (m + 1)) :
    (lift8C V * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- Conjugation by diag(1,V) acts on the trailing block by conjugation by V. -/
theorem lift_trailing8C {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    trailingBlock8B (lift8C V * A * (lift8C V).conjTranspose) =
      V * trailingBlock8B A * V.conjTranspose := by
  ext i j : 1
  change (lift8C V * A * (lift8C V).conjTranspose) i.succ j.succ = _
  -- Expand both products using the distinguished index zero.
  simp [Matrix.mul_apply, Fin.sum_univ_succ, trailingBlock8B, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply]

/-- A zero lower-left block is preserved under the same conjugation. -/
theorem lift_preserves_first_column8C {m : ℕ}
    (V : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hA : ∀ i : Fin m, A i.succ 0 = 0) :
    ∀ i : Fin m, (lift8C V * A * (lift8C V).conjTranspose) i.succ 0 = 0 := by
  intro i
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, hA]

/-- Combine a unitary change of basis and an embedded unitary change of basis. -/
theorem lift_unitary_product8C {m : ℕ}
    (V : Matrix (Fin m) (Fin m) ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hV : V * V.conjTranspose = 1) (hV' : V.conjTranspose * V = 1)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1) :
    (lift8C V * U) * (lift8C V * U).conjTranspose = 1 ∧
    (lift8C V * U).conjTranspose * (lift8C V * U) = 1 := by
  have hL : lift8C V * (lift8C V).conjTranspose = 1 := by
    rw [lift_conjTranspose8C, lift_mul8C, hV, lift_one8C]
  have hL' : (lift8C V).conjTranspose * lift8C V = 1 := by
    rw [lift_conjTranspose8C, lift_mul8C, hV', lift_one8C]
  constructor
  · calc
      (lift8C V * U) * (lift8C V * U).conjTranspose =
          lift8C V * (U * U.conjTranspose) * (lift8C V).conjTranspose := by
        rw [Matrix.conjTranspose_mul]
        noncomm_ring
      _ = 1 := by rw [hU, mul_one, hL]
  · calc
      (lift8C V * U).conjTranspose * (lift8C V * U) =
          U.conjTranspose * ((lift8C V).conjTranspose * lift8C V) * U := by
        rw [Matrix.conjTranspose_mul]
        noncomm_ring
      _ = 1 := by rw [hL', mul_one, hU']

/-- Associativity of two successive conjugations. -/
theorem lift_conjugation8C {m : ℕ}
    (V : Matrix (Fin m) (Fin m) ℂ)
    (U A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (lift8C V * U) * A * (lift8C V * U).conjTranspose =
      lift8C V * (U * A * U.conjTranspose) * (lift8C V).conjTranspose := by
  rw [Matrix.conjTranspose_mul]
  noncomm_ring

/-- A zero first column below the diagonal and an upper triangular trailing
    block imply upper triangularity of the full matrix. -/
theorem triangular_of_first_column8C {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hcol : ∀ i : Fin m, A i.succ 0 = 0)
    (htri : (trailingBlock8B A).BlockTriangular id) :
    A.BlockTriangular id := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i => ?_) i
  · intro hj
    exact (not_lt_of_ge (Fin.zero_le j) hj).elim
  · refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      exact hcol i
    · intro hj
      exact htri (show id j < id i by exact Fin.succ_lt_succ_iff.mp hj)

/-- Schur triangularization, proved here by induction rather than assumed. -/
theorem exists_unitary_schur8C (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ,
      U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
        (U * A * U.conjTranspose).BlockTriangular id := by
  induction m with
  | zero =>
      refine ⟨1, by simp, by simp, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ m ih =>
      obtain ⟨eig, u, hu, he⟩ := exists_unit_eigenvector8C A
      obtain ⟨U, hU, hU', hcol⟩ := unitary_completion8C u hu
      let B := U * A * U.conjTranspose
      have hb : ∀ i : Fin m, B i.succ 0 = 0 := first_column_zero8C A U hU eig u he hcol
      obtain ⟨V, hV, hV', htri⟩ := ih (trailingBlock8B B)
      obtain ⟨hW, hW'⟩ := lift_unitary_product8C V U hV hV' hU hU'
      refine ⟨lift8C V * U, hW, hW', ?_⟩
      rw [lift_conjugation8C]
      change (lift8C V * B * (lift8C V).conjTranspose).BlockTriangular id
      apply triangular_of_first_column8C _ (lift_preserves_first_column8C V B hb)
      rw [lift_trailing8C]
      exact htri

/-- Complete the flat unit vector to a unitary matrix. -/
theorem exists_flat_unitary8C (m : ℕ) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
      ∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1) := by
  let d : ℝ := (m : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let r : ℝ := Real.sqrt (1 / d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / d := Real.sq_sqrt (by positivity)
  let x : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 (fun _ : Fin (m + 1) => (r : ℂ))
  have hx2 : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ _i : Fin (m + 1), ‖(r : ℂ)‖ ^ 2) = 1
    simp only [Complex.norm_of_nonneg hr, hr2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change d * (1 / d) = 1
    field_simp [hd.ne']
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  obtain ⟨U, hU, hU', hcol⟩ := unitary_completion8C x hx
  refine ⟨U, hU, hU', ?_⟩
  intro i
  have hi := hcol i
  have hi' : U 0 i = (r : ℂ) := by
    change star (U 0 i) = (r : ℂ) at hi
    have hh := congrArg (star : ℂ → ℂ) hi
    simpa using hh
  rw [hi', Complex.normSq_ofReal]
  simpa [d, pow_two] using hr2

/-- A flat unitary can be chosen so that the trailing compression is triangular. -/
theorem exists_flat_triangular8C {m : ℕ} (z : Fin (m + 1) → ℂ) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
      (∀ i, Complex.normSq (U 0 i) = 1 / ((m : ℝ) + 1)) ∧
      (trailingBlock8B (U * Matrix.diagonal z * U.conjTranspose)).BlockTriangular id := by
  obtain ⟨U, hU, hU', hflat⟩ := exists_flat_unitary8C m
  let B := U * Matrix.diagonal z * U.conjTranspose
  obtain ⟨V, hV, hV', htri⟩ := exists_unitary_schur8C m (trailingBlock8B B)
  obtain ⟨hW, hW'⟩ := lift_unitary_product8C V U hV hV' hU hU'
  refine ⟨lift8C V * U, hW, hW', ?_, ?_⟩
  · intro i
    rw [lift_first_row8C, hflat]
  · rw [lift_conjugation8C]
    change (trailingBlock8B (lift8C V * B * (lift8C V).conjTranspose)).BlockTriangular id
    rw [lift_trailing8C]
    exact htri

/-- Malamud–Pereira, in the distinguished-root convention of this project.
    This simultaneously enumerates all critical points with multiplicity and
    supplies the rectangular stochastic weights, without a Schur hypothesis. -/
theorem malamud_pereira8C {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    ∃ w : Fin m → ℂ, CriticalFactorization a y w ∧
      Nonempty (SchurWeights8 (allRoots8 a y) w) := by
  obtain ⟨U, hU, hU', hflat, htri⟩ := exists_flat_triangular8C (allRoots8 a y)
  exact weights_and_factorization_of_triangular8B a y U hU hU' hflat htri

/-- Unconditional translated norm budget with a full critical factorization. -/
theorem exists_critical_norm_budget8C {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (c : ℂ) :
    ∃ w : Fin m → ℂ, CriticalFactorization a y w ∧
      (∑ j, ‖w j - c‖) ≤ (m : ℝ) / ((m : ℝ) + 1) *
        (∑ i, ‖allRoots8 a y i - c‖) := by
  obtain ⟨w, hw, ⟨p⟩⟩ := malamud_pereira8C a y
  refine ⟨w, hw, ?_⟩
  exact schurWeights_translated_budget8 p c

end
end Borcea

#print axioms Borcea.unitary_completion8C
#print axioms Borcea.exists_unit_eigenvector8C
#print axioms Borcea.first_column_zero8C
#print axioms Borcea.lift_conjTranspose8C
#print axioms Borcea.lift_mul8C
#print axioms Borcea.lift_one8C
#print axioms Borcea.lift_first_row8C
#print axioms Borcea.lift_trailing8C
#print axioms Borcea.lift_preserves_first_column8C
#print axioms Borcea.lift_unitary_product8C
#print axioms Borcea.lift_conjugation8C
#print axioms Borcea.triangular_of_first_column8C
#print axioms Borcea.exists_unitary_schur8C
#print axioms Borcea.exists_flat_unitary8C
#print axioms Borcea.exists_flat_triangular8C
#print axioms Borcea.malamud_pereira8C
#print axioms Borcea.exists_critical_norm_budget8C
