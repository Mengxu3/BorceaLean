
import Borcea.Step2

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-- Factorization of the derivative into its critical roots. -/
def CriticalFactorization {m : ℕ}
    (a : ℂ) (y w : Fin m → ℂ) : Prop :=
  (targetPolynomial a y).derivative =
    C ((m : ℂ) + 1) *
      ∏ j : Fin m, (X - C (w j))

/-- Every root in a critical factorization is critical. -/
theorem critical_of_factorization {m : ℕ}
    (a : ℂ) (y w : Fin m → ℂ)
    (hf : CriticalFactorization a y w)
    (j : Fin m) :
    Critical a y (w j) := by
  unfold Critical
  unfold CriticalFactorization at hf
  rw [hf]
  simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  have hz : (∏ i : Fin m, (w j - w i)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp
  rw [hz, mul_zero]


/-- Exact product identity at the target root. -/
theorem critical_product_identity {m : ℕ}
    (a : ℂ) (y w : Fin m → ℂ)
    (hf : CriticalFactorization a y w) :
    ((m : ℝ) + 1) * (∏ j : Fin m, ‖a - w j‖) =
      ∏ i : Fin m, ‖a - y i‖ := by
  unfold CriticalFactorization at hf
  have he :
      (∏ i : Fin m, (a - y i)) =
        ((m : ℂ) + 1) * ∏ j : Fin m, (a - w j) := by
    have h := congrArg (Polynomial.eval a) hf
    rw [derivative_at_target] at h
    simpa [Polynomial.eval_prod] using h
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  dsimp only at hn
  rw [degree_norm] at hn
  simpa only [Complex.norm_prod] using hn.symm


/-- A finite product bounds the minimum factor. -/
theorem exists_norm_pow_le_prod {m : ℕ}
    (hm : 0 < m) (a : ℂ) (w : Fin m → ℂ) :
    ∃ j : Fin m,
      ‖a - w j‖ ^ m ≤ ∏ i : Fin m, ‖a - w i‖ := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_min_image
      (Finset.univ : Finset (Fin m))
      (fun i => ‖a - w i‖)
      Finset.univ_nonempty
  refine ⟨j, ?_⟩
  have hp :
      (∏ i : Fin m, ‖a - w j‖) ≤
        ∏ i : Fin m, ‖a - w i‖ := by
    apply Finset.prod_le_prod
    · intro i hi
      exact norm_nonneg _
    · intro i hi
      exact hj i hi
  simpa using hp

/-- Product bound in power form, conditional on factorization. -/
theorem critical_product_bound {m : ℕ}
    (hm : 0 < m)
    (a : ℂ) (y w : Fin m → ℂ)
    (hf : CriticalFactorization a y w) :
    ∃ q : ℂ, Critical a y q ∧
      ((m : ℝ) + 1) * ‖a - q‖ ^ m ≤
        ∏ i : Fin m, ‖a - y i‖ := by
  obtain ⟨j, hj⟩ := exists_norm_pow_le_prod hm a w
  refine ⟨w j, critical_of_factorization a y w hf j, ?_⟩
  calc
    ((m : ℝ) + 1) * ‖a - w j‖ ^ m ≤
        ((m : ℝ) + 1) * (∏ i : Fin m, ‖a - w i‖) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = ∏ i : Fin m, ‖a - y i‖ :=
      critical_product_identity a y w hf

end
end Borcea

#print axioms Borcea.critical_of_factorization
#print axioms Borcea.critical_product_identity
#print axioms Borcea.exists_norm_pow_le_prod
#print axioms Borcea.critical_product_bound
