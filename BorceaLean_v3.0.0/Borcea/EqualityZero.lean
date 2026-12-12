import Borcea.FirstVariance

/-! Zero first variance means that all the roots coincide. This case
can be settled directly, including the distance to the critical set. -/

open Polynomial
namespace Borcea

private theorem roots_of_single_power (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    (b : ℂ) (he : p = C p.leadingCoeff * (X - C b)^p.natDegree) :
    p.roots = Multiset.replicate p.natDegree b := by
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr (polynomial_ne_zero16 p (by omega))
  have hr := congrArg Polynomial.roots he
  rwa [Polynomial.roots_C_mul _ hlc, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton] at hr

/-- The first variance vanishes exactly for a scalar multiple of a
power of a monic linear polynomial. -/
theorem sigmaOne_eq_zero_iff (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) :
    sigmaOne p = 0 ↔ ∃ b : ℂ, p = C p.leadingCoeff * (X - C b)^p.natDegree := by
  classical
  constructor
  · intro hz
    obtain ⟨b, hb, _⟩ := sigmaOne_attained16 p (by omega)
    have hn : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzero : rootBudget p b = 0 := by
      rw [hz, rootMean] at hb
      exact (div_eq_zero_iff.mp hb.symm).resolve_right hn
    have hr : p.roots = Multiset.replicate p.natDegree b := by
      refine Multiset.eq_replicate.mpr ⟨complex_roots_card16 p, ?_⟩
      intro a ha
      have h := hzero
      rw [rootBudget, ← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons] at h
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      exact le_antisymm (by linarith only [h, multiset_budget_nonneg16 (p.roots.erase a) b])
        (norm_nonneg _)
    have hf := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (complex_roots_card16 p)).symm
    rw [hr, Multiset.map_replicate, Multiset.prod_replicate] at hf
    exact ⟨b, hf⟩
  · rintro ⟨b, hb⟩
    refine le_antisymm ?_ (sigmaOne_nonneg16 p)
    have h : sigmaOne p ≤ rootMean p b :=
      csInf_le (rootMean_bddBelow16 p) ⟨b, rfl⟩
    simpa [rootMean, rootBudget, roots_of_single_power p hp b hb,
      Multiset.map_replicate, Multiset.sum_replicate] using h

/-- In the zero-variance case every root is a critical point. -/
theorem rootDistance_eq_zero_of_sigmaOne_eq_zero (p : Polynomial ℂ) (a : ℂ)
    (hp : 2 ≤ p.natDegree) (ha : p.eval a = 0) (hz : sigmaOne p = 0) :
    rootDistance p.derivative a = 0 := by
  obtain ⟨b, hb⟩ := (sigmaOne_eq_zero_iff p hp).mp hz
  have har : a ∈ p.roots := (Polynomial.mem_roots (polynomial_ne_zero16 p (by omega))).mpr ha
  rw [roots_of_single_power p hp b hb] at har
  have hab : a = b := Multiset.eq_of_mem_replicate har
  have hd := derivative_pos_degree16 p hp
  have hc : p.derivative.eval a = 0 := by
    rw [hb, derivative_mul, derivative_C, derivative_pow]
    simp [hab, zero_pow (by omega : p.natDegree-1 ≠ 0)]
  have hw := (Polynomial.mem_roots (polynomial_ne_zero16 _ hd)).mpr hc
  refine le_antisymm ?_ (rootDistance_nonneg16 p.derivative hd a)
  simpa using rootDistance_le16 p.derivative (a := a) hw

theorem criticalHausdorff_eq_zero_of_sigmaOne_eq_zero (p : Polynomial ℂ)
    (hp : 2 ≤ p.natDegree) (hz : sigmaOne p = 0) :
    criticalHausdorff p = 0 := by
  obtain ⟨a, ha, he⟩ := directedHausdorff_attained16 p p.derivative (by omega)
  exact he.trans (rootDistance_eq_zero_of_sigmaOne_eq_zero p a hp
    ((Polynomial.mem_roots (polynomial_ne_zero16 p (by omega))).mp ha) hz)

end Borcea
