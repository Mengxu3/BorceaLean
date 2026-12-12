import Borcea.FirstVariance
import Borcea.Concentration

/-! Transfer a classification for labelled roots to the polynomial
formulation. The distinguished copy of the selected root is retained,
even if it is multiple. -/

open Polynomial
namespace Borcea

/-- Pointwise equality forces either a translated power minus a
constant, or a single site for all roots other than the selected copy. -/
theorem exceptional_of_pointwise_equality
    (p : Polynomial ℂ) (a : ℂ) (hp : 2 ≤ p.natDegree) (ha : p.eval a = 0)
    (hclass : ∀ {m : ℕ}, m+1 = p.natDegree → 0 < m → ∀ (a : ℂ) (y : Fin m → ℂ) (c : ℂ),
      IsGeometricMedian a y c →
      (∀ z, Critical a y z → totalBudget a y c ≤ ((m:ℝ)+1)*‖z-a‖) →
      (∃ d, ∀ i, y i = d) ∨ ∃ b, CriticalFactorization a y (fun _ => b))
    (he : rootDistance p.derivative a = sigmaOne p) :
    (∃ b c : ℂ, p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ∨
    (∃ d : ℂ, p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1))) := by
  have hp0 := polynomial_ne_zero16 p (by omega)
  obtain ⟨m, y, hn, hf, hb⟩ := polynomial_labelled16 p a ((Polynomial.mem_roots hp0).mpr ha)
  obtain ⟨c, hmed⟩ := geometricMedian_exists a y
  have hmin (z : ℂ) : rootMean p c ≤ rootMean p z := by
    rw [rootMean, rootMean, hb c, hb z]
    exact div_le_div_of_nonneg_right (hmed z) (Nat.cast_nonneg _)
  have hd (z : ℂ) (hz : Critical a y z) : totalBudget a y c ≤ ((m:ℝ)+1)*‖z-a‖ := by
    have hne := polynomial_ne_zero16 p.derivative (derivative_pos_degree16 p hp)
    have hw := (Polynomial.mem_roots hne).mpr (critical_transport16 hf hz)
    have hh := rootDistance_le16 p.derivative (a := a) hw
    rw [he, sigmaOne_eq_minimizer16 p c hmin, rootMean, hb c,
      ← hn, Nat.cast_add, Nat.cast_one] at hh
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp hh
  rcases hclass hn (by omega) a y c hmed hd with ⟨d, hconst⟩ | ⟨b, hcrit⟩
  · right
    refine ⟨d, hf.trans ?_⟩
    simp [targetPolynomial, hconst, ← hn]
  · left
    let f := targetPolynomial a y - (X-C b)^(m+1)
    have hz : f.derivative = 0 := by
      rw [show f = _ from rfl, map_sub, hcrit, derivative_pow]
      simp
    have hh : targetPolynomial a y = (X-C b)^(m+1) - C (-(f.coeff 0)) := by
      rw [map_neg, sub_neg_eq_add, ← eq_C_of_derivative_eq_zero hz]
      unfold f
      ring
    exact ⟨b, -(f.coeff 0), hf.trans (by rw [hh, hn])⟩

end Borcea
