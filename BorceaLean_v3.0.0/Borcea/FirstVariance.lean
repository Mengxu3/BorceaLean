import Borcea.MainStatements
import Borcea.PolynomialRoots
import Borcea.Remaining

/-! # First variance, in intrinsic and labelled form -/

open scoped BigOperators
open Polynomial
namespace Borcea
noncomputable section

/-- Labelled version for all positive numbers of other roots. -/
def FullBorcea : Prop := ∀ m : ℕ, 1 ≤ m → BorceaDegree m

variable {m : ℕ}

/-- Multiplicities in the labelled product agree with the multiset convention. -/
theorem target_budget (a : ℂ) (y : Fin m → ℂ) (c : ℂ) :
    rootBudget (targetPolynomial a y) c = totalBudget a y c := by
  rw [rootBudget, target_as_full_product8,
    Polynomial.roots_prod _ _ (Polynomial.monic_prod_X_sub_C _ _).ne_zero]
  simp_rw [Polynomial.roots_X_sub_C]
  rw [Multiset.bind_singleton, Multiset.map_map]
  change (∑ i : Fin (m+1), ‖allRoots8 a y i - c‖) = _
  rw [Fin.sum_univ_succ, allRoots8_zero]
  simp only [allRoots8_succ, totalBudget, otherBudget]

/-- Apply a result for just one labelled degree to any polynomial of that degree. -/
theorem first_variance_of_degree (hm : 0 < m) (h : BorceaDegree m)
    (p : Polynomial ℂ) (hp : p.natDegree = m+1) :
    criticalHausdorff p ≤ sigmaOne p := by
  apply hausdorff_of_pointwise16 p (by omega)
  intro a c ha
  have har : a ∈ p.roots := (Polynomial.mem_roots (polynomial_ne_zero16 p (by omega))).2 ha
  obtain ⟨k, y, hk, hf, hb⟩ := polynomial_labelled16 p a har
  have he : k = m := by omega
  subst k
  obtain ⟨w, hw, hbound⟩ := borceaAt_mean (h a y c)
  refine ⟨w, critical_transport16 hf hw, ?_⟩
  rw [rootMean, hb c, hp, Nat.cast_add, Nat.cast_one]
  exact hbound

/-- In each fixed positive m the labelled and polynomial formulations agree. -/
theorem degree_iff_first_variance (hm : 0 < m) :
    BorceaDegree m ↔ ∀ p : Polynomial ℂ, p.natDegree = m+1 →
      criticalHausdorff p ≤ sigmaOne p := by
  refine ⟨first_variance_of_degree hm, ?_⟩
  intro h a y c
  let p := targetPolynomial a y
  have he : p.natDegree = m+1 := target_natDegree a y
  have hp : 2 ≤ p.natDegree := by omega
  have ha : a ∈ rootSet p := by
    apply (mem_rootSet16_iff p (target_monic a y).ne_zero _).mpr
    simp [p, targetPolynomial]
  have hd := derivative_pos_degree16 p hp
  obtain ⟨w, hw, hw'⟩ := rootDistance_attained16 _ hd a
  refine ⟨w, (Polynomial.mem_roots (polynomial_ne_zero16 _ hd)).mp hw, ?_⟩
  have hh : ‖w-a‖ ≤ rootMean p c := calc
    _ = rootDistance p.derivative a := hw'.symm
    _ ≤ criticalHausdorff p :=
      le_csSup ((rootSet16_finite p).image (rootDistance p.derivative)).bddAbove
        ⟨a, ha, rfl⟩
    _ ≤ sigmaOne p := h p he
    _ ≤ rootMean p c := csInf_le (rootMean_bddBelow16 p) ⟨c, rfl⟩
  rw [rootMean, he, Nat.cast_add, Nat.cast_one] at hh
  rw [mul_comm, ← target_budget a y c]
  exact (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp hh

theorem first_variance_iff_full : FirstVariance ↔ FullBorcea := by
  constructor
  · intro h m hm
    exact (degree_iff_first_variance hm).mpr fun p hp => h p (by omega)
  · intro h p hp
    exact hausdorff_of_pointwise16 p hp (polynomial_borceaAt16 1 h p hp hp)

/-- Unconditional small-degree theorem. -/
theorem first_variance_through_three (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    (hu : p.natDegree ≤ 3) : criticalHausdorff p ≤ sigmaOne p := by
  rcases (by omega : p.natDegree = 2 ∨ p.natDegree = 3) with h | h
  · exact first_variance_of_degree (by decide) borceaDegree_quadratic p h
  · exact first_variance_of_degree (by decide) borceaDegree_cubic p h

end
end Borcea
