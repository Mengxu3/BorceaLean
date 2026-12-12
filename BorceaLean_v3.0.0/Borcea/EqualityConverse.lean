import Borcea.PolynomialRoots
import Borcea.Concentration

/-! # Pointwise equality for the two exceptional forms

For a translated power minus a constant, the unique critical site is
the center of a circle containing every root. For the second form the
other roots coincide at a geometric median. Both arguments allow the
case in which all roots coincide.
-/

open Polynomial
namespace Borcea
noncomputable section

/-- For either exceptional form the nearest critical distance from the
specified root attains the first variance. -/
theorem pointwise_equality_of_exceptional (p : Polynomial ℂ) (a : ℂ)
    (hp : 2 ≤ p.natDegree) (ha : p.eval a = 0)
    (h : (∃ b c : ℂ, p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ∨
         (∃ d : ℂ, p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1)))) :
    rootDistance p.derivative a = sigmaOne p := by
  have hp0 := polynomial_ne_zero16 p (by omega)
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hk : C p.leadingCoeff ≠ (0 : Polynomial ℂ) := C_ne_zero.mpr hlc
  obtain ⟨m, y, hn, hf, hb⟩ :=
    polynomial_labelled16 p a ((Polynomial.mem_roots hp0).mpr ha)
  have hm : 0 < m := by omega
  have hd := derivative_pos_degree16 p hp
  have hd0 := polynomial_ne_zero16 p.derivative hd
  obtain ⟨w, hw, he⟩ := rootDistance_attained16 p.derivative hd a
  have hwc : Critical a y w := by
    have ht : p.derivative.eval w = 0 := (Polynomial.mem_roots hd0).mp hw
    rw [hf, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C] at ht
    exact (mul_eq_zero.mp ht).resolve_left hlc
  -- It suffices to identify a minimizing center and its total budget.
  suffices ∃ b, IsGeometricMedian a y b ∧
      ((m : ℝ)+1) * ‖w-a‖ = totalBudget a y b by
    obtain ⟨b, hmin, hbudget⟩ := this
    have hmean (z : ℂ) : rootMean p b ≤ rootMean p z := by
      rw [rootMean, rootMean, hb b, hb z]
      exact div_le_div_of_nonneg_right (hmin z) (Nat.cast_nonneg _)
    rw [he, sigmaOne_eq_minimizer16 p b hmean, rootMean, hb b, ← hn,
      Nat.cast_add, Nat.cast_one]
    exact (eq_div_iff (by positivity : (m:ℝ)+1 ≠ 0)).mpr
      ((mul_comm _ _).trans hbudget)
  rcases h with ⟨b, c, hshape⟩ | ⟨d, hshape⟩
  · rw [← hn] at hshape
    have hmonic := mul_left_cancel₀ hk (hf.symm.trans hshape)
    have hcrit : CriticalFactorization a y (fun _ => b) := by
      unfold CriticalFactorization
      rw [hmonic, map_sub, derivative_C, sub_zero, derivative_X_sub_C_pow]
      simp
    have unique (z : ℂ) (hz : Critical a y z) : b = z := by
      obtain ⟨_, heq⟩ := factorization_covers_critical7 _ _ _ hcrit z hz
      exact heq
    have circle (i : Fin m) : ‖y i - b‖ = ‖a - b‖ := by
      have atRoot (z : ℂ) (hz : (targetPolynomial a y).eval z = 0) :
          (z-b)^(m+1) = c := by
        rw [hmonic, eval_sub, eval_pow, eval_sub, eval_X, eval_C, eval_C] at hz
        exact sub_eq_zero.mp hz
      have hy : (targetPolynomial a y).eval (y i) = 0 := by
        rw [targetPolynomial, eval_mul, eval_prod]
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp
      have heq := congrArg norm ((atRoot _ hy).trans
        (atRoot a (by simp [targetPolynomial])).symm)
      rw [norm_pow, norm_pow] at heq
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : m+1 ≠ 0)).mp heq
    have hbudget : ((m : ℝ)+1) * ‖b-a‖ = totalBudget a y b := by
      rw [norm_sub_rev b a]
      simp only [totalBudget, otherBudget, circle, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine ⟨b, ?_, by rw [← unique w hwc]; exact hbudget⟩
    intro z
    obtain ⟨v, hv, hvb⟩ := borceaAt_one_critical_site hm a b y z hcrit
    rw [← unique v hv] at hvb
    exact hbudget.ge.trans hvb
  · rw [show p.natDegree - 1 = m by omega] at hshape
    have hprod : (∏ i, (X - C (y i))) = (X-C d)^m :=
      mul_left_cancel₀ (X_sub_C_ne_zero a) (mul_left_cancel₀ hk (hf.symm.trans hshape))
    have hy (i : Fin m) : y i = d := by
      have hi := congrArg (fun q : Polynomial ℂ => q.eval (y i)) hprod
      simp only [eval_prod, eval_sub, eval_C, eval_X, eval_pow] at hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at hi
      by_contra hne
      exact pow_ne_zero _ (sub_ne_zero.mpr hne) hi.symm
    obtain ⟨hmed, v, hv, hbudget, hmin⟩ := coincident_others_sharp hm a d y hy
    have hv' : v ∈ p.derivative.roots :=
      (Polynomial.mem_roots hd0).mpr (critical_transport16 hf hv)
    have hle := rootDistance_le16 p.derivative (a := a) hv'
    rw [he] at hle
    refine ⟨d, hmed, ?_⟩
    rw [le_antisymm hle (hmin w hwc), hbudget]

end
end Borcea
