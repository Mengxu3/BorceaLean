
import Borcea.Step3

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-- The target polynomial is monic. -/
theorem target_monic {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).Monic := by
  unfold targetPolynomial
  exact (Polynomial.monic_X_sub_C a).mul
    (Polynomial.monic_prod_X_sub_C y Finset.univ)

/-- The target polynomial has degree m + 1. -/
theorem target_natDegree {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).natDegree = m + 1 := by
  unfold targetPolynomial
  have hg :
      (∏ i : Fin m, (X - C (y i))).Monic :=
    Polynomial.monic_prod_X_sub_C y Finset.univ
  rw [Polynomial.natDegree_mul
    (Polynomial.monic_X_sub_C a).ne_zero hg.ne_zero]
  simp [Nat.add_comm]

/-- The derivative has degree m. -/
theorem target_derivative_natDegree {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).derivative.natDegree = m := by
  have hp : 0 < (targetPolynomial a y).natDegree := by
    rw [target_natDegree]
    omega
  have hd := Polynomial.degree_derivative_eq
    (targetPolynomial a y) hp
  rw [target_natDegree] at hd
  simp only [Nat.add_sub_cancel] at hd
  have hne : (targetPolynomial a y).derivative ≠ 0 := by
    intro h
    rw [h, Polynomial.degree_zero] at hd
    simp at hd
  rw [Polynomial.degree_eq_natDegree hne] at hd
  exact_mod_cast hd

/-- The derivative has leading coefficient m + 1. -/
theorem target_derivative_leadingCoeff {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).derivative.leadingCoeff =
      (m : ℂ) + 1 := by
  have hp := target_natDegree a y
  have hd := target_derivative_natDegree a y
  have hm : (targetPolynomial a y).leadingCoeff = 1 :=
    target_monic a y
  have hcoeff :
      (targetPolynomial a y).coeff
        (targetPolynomial a y).natDegree =
      (targetPolynomial a y).leadingCoeff :=
    Polynomial.coeff_natDegree
  rw [hp] at hcoeff
  have hc :
      (targetPolynomial a y).coeff (m + 1) = 1 :=
    hcoeff.trans hm
  have hderiv :
      (targetPolynomial a y).derivative.coeff
        (targetPolynomial a y).derivative.natDegree =
      (targetPolynomial a y).derivative.leadingCoeff :=
    Polynomial.coeff_natDegree
  rw [hd] at hderiv
  calc
    (targetPolynomial a y).derivative.leadingCoeff =
        (targetPolynomial a y).derivative.coeff m :=
      hderiv.symm
    _ = (m : ℂ) + 1 := by
      rw [Polynomial.coeff_derivative, hc, one_mul]

/-- A multiset of roots can be represented by a Fin-indexed
    family without discarding multiplicities. -/
theorem enumerate_multiset_product (s : Multiset ℂ) :
    ∃ w : Fin s.card → ℂ,
      (s.map (fun x => X - C x)).prod =
        ∏ i, (X - C (w i)) := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨Fin.elim0, by simp⟩
  | cons x s ih =>
    obtain ⟨w, hw⟩ := ih
    rw [Multiset.card_cons]
    refine ⟨Fin.cons x w, ?_⟩
    simp [Fin.prod_univ_succ, hw]

/-- Every target polynomial admits a critical factorization. -/
theorem exists_critical_factorization {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) :
    ∃ w : Fin m → ℂ,
      CriticalFactorization a y w := by
  classical
  let p := (targetPolynomial a y).derivative
  have hs : p.Splits (RingHom.id ℂ) :=
    IsAlgClosed.splits p
  have hd : p.natDegree = m :=
    target_derivative_natDegree a y
  have hl : p.leadingCoeff = (m : ℂ) + 1 :=
    target_derivative_leadingCoeff a y
  have hc : p.roots.card = m := by
    have hh := Polynomial.natDegree_eq_card_roots hs
    simpa [hd] using hh.symm
  have henAux (s : Multiset ℂ) (k : ℕ)
      (hk : s.card = k) :
      ∃ w : Fin k → ℂ,
        (s.map (fun x => X - C x)).prod =
          ∏ i, (X - C (w i)) := by
    subst k
    exact enumerate_multiset_product s
  obtain ⟨w, hw⟩ := henAux p.roots m hc
  refine ⟨w, ?_⟩
  unfold CriticalFactorization
  change p = C ((m : ℂ) + 1) * ∏ i, (X - C (w i))
  calc
    p = C p.leadingCoeff *
        (p.roots.map (fun x => X - C x)).prod :=
      Polynomial.eq_prod_roots_of_splits_id hs
    _ = _ := by rw [hl, hw]

/-- Unconditional product bound for every degree n ≥ 2. -/
theorem unconditional_product_bound {m : ℕ}
    (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) :
    ∃ q : ℂ, Critical a y q ∧
      ((m : ℝ) + 1) * ‖a - q‖ ^ m ≤
        ∏ i : Fin m, ‖a - y i‖ := by
  obtain ⟨w, hw⟩ := exists_critical_factorization a y
  exact critical_product_bound hm a y w hw

end
end Borcea

#print axioms Borcea.target_monic
#print axioms Borcea.target_natDegree
#print axioms Borcea.target_derivative_natDegree
#print axioms Borcea.target_derivative_leadingCoeff
#print axioms Borcea.enumerate_multiset_product
#print axioms Borcea.exists_critical_factorization
#print axioms Borcea.unconditional_product_bound
