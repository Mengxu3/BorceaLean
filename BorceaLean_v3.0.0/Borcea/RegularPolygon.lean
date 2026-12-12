import Borcea.FirstVariance

/-! An affine image of the roots of unity, counted with multiplicity,
is exactly the root multiset of a translated power minus a constant. -/

open Polynomial
namespace Borcea

private theorem polygon_product {n : ℕ} (hn : 0 < n) (b t : ℂ) (ht : t ≠ 0) :
    (((nthRoots n (1 : ℂ)).map (fun u => b + t*u)).map (fun z => X - C z)).prod =
      (X - C b)^n - C (t^n) := by
  let s := nthRoots n (1 : ℂ)
  have hs : s.card = n := (complex_roots_card16 (X^n - C (1:ℂ))).trans natDegree_X_pow_sub_C
  have hf : (s.map (fun u => X - C u)).prod = X^n - C (1:ℂ) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (complex_roots_card16 (X^n - C (1:ℂ)))
    rw [(monic_X_pow_sub_C _ hn.ne').leadingCoeff, map_one, one_mul] at h
    exact h
  -- Substitute (X-b)/t in the factorization of X^n-1.
  let Z := C t⁻¹ * (X-C b)
  have hz : C t * Z = X-C b := by
    unfold Z
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  have hzprod : (s.map (fun u => Z-C u)).prod = Z^n - C (1:ℂ) := by
    have h := congrArg (fun p : Polynomial ℂ => p.comp Z) hf
    simpa only [multiset_prod_comp, Multiset.map_map, Function.comp_def,
      sub_comp, X_comp, X_pow_comp, C_comp] using h
  have he (u : ℂ) : X - C (b+t*u) = C t * (Z-C u) := by
    rw [mul_sub, hz, map_add, map_mul, sub_add_eq_sub_sub]
  rw [Multiset.map_map]
  change (s.map (fun u => X - C (b+t*u))).prod = _
  simp_rw [he]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hs,
    hzprod, mul_sub, ← mul_pow, hz, map_one, mul_one, map_pow]

/-- The selected root determines the scale and rotation of the polygon. -/
theorem regular_polygon_iff (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) :
    (∃ b c : ℂ, c ≠ 0 ∧ p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ↔
    (∃ b : ℂ, a ≠ b ∧ p.roots =
      (Polynomial.nthRoots p.natDegree (1 : ℂ)).map (fun u => b + (a-b)*u)) := by
  have hn : 0 < p.natDegree := by omega
  have hl := Polynomial.leadingCoeff_ne_zero.mpr (polynomial_ne_zero16 p hn)
  constructor
  · rintro ⟨b, c, hc, he⟩
    rw [he, eval_mul, eval_C, eval_sub, eval_pow, eval_sub, eval_X, eval_C, eval_C] at ha
    have hpow := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hl)
    have ht : a-b ≠ 0 := by
      intro h
      rw [h, zero_pow hn.ne'] at hpow
      exact hc hpow.symm
    refine ⟨b, sub_ne_zero.mp ht, ?_⟩
    have hr := congrArg Polynomial.roots he
    rwa [Polynomial.roots_C_mul _ hl, ← hpow, ← polygon_product hn b _ ht,
      roots_multiset_prod_X_sub_C] at hr
  · rintro ⟨b, hab, hr⟩
    refine ⟨b, (a-b)^p.natDegree, pow_ne_zero _ (sub_ne_zero.mpr hab), ?_⟩
    have he := (C_leadingCoeff_mul_prod_multiset_X_sub_C (complex_roots_card16 p)).symm
    rwa [hr, polygon_product hn b _ (sub_ne_zero.mpr hab)] at he

end Borcea
