import Borcea.EqualityConverse

/-! # The exceptional form with all other roots coincident

The distinguished root is simple because the second site is distinct.
The multiset description keeps the multiplicity of every other root.
-/

open Polynomial
namespace Borcea

theorem coincident_others_iff (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) {a : ℂ} :
    (∃ d : ℂ, d ≠ a ∧ p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1))) ↔
    (∃ d : ℂ, d ≠ a ∧ p.roots = {a} + Multiset.replicate (p.natDegree - 1) d) := by
  constructor
  · rintro ⟨d, hda, h⟩
    refine ⟨d, hda, ?_⟩
    have hlc := leadingCoeff_ne_zero.mpr (polynomial_ne_zero16 p (by omega))
    refine (congrArg Polynomial.roots h).trans ?_
    rw [roots_C_mul _ hlc, roots_mul (mul_ne_zero (X_sub_C_ne_zero a)
      (pow_ne_zero _ (X_sub_C_ne_zero d))), roots_pow, roots_X_sub_C, roots_X_sub_C,
      Multiset.nsmul_singleton]
  · rintro ⟨d, hda, h⟩
    refine ⟨d, hda, ?_⟩
    have he := (C_leadingCoeff_mul_prod_multiset_X_sub_C (complex_roots_card16 p)).symm
    rw [h, Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
      Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_replicate] at he
    exact he

/-- The selected root occurs once in the two-site case. -/
theorem coincident_others_simple (p : Polynomial ℂ) {a d : ℂ} (hda : d ≠ a)
    (h : p.roots = {a} + Multiset.replicate (p.natDegree - 1) d) :
    p.rootMultiplicity a = 1 := by
  classical
  rw [← count_roots, h, Multiset.count_add, Multiset.count_replicate, if_neg hda]
  simp

end Borcea
