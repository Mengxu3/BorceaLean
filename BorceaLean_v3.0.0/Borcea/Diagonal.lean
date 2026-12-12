import Borcea.PolynomialRoots

/-!
# The diagonal polynomial in degrees four through six

If a zero z lies in the open unit disc, w = 1-z lies on the unit circle
and t = 2 Re w exceeds 1. Substituting w² + 1 = tw into the three
geometric sums makes the nonvanishing factors explicit.
-/

open Polynomial
open scoped ComplexConjugate

namespace Borcea.Small
noncomputable section

/-- The geometric sum defines the value at zero without dividing by z. -/
def diag (m : ℕ) : Polynomial ℂ := ∑ k ∈ Finset.range (m+1), (1 - X)^k

theorem diag_eval_sum (m : ℕ) (z : ℂ) :
    (diag m).eval z = ∑ k ∈ Finset.range (m+1), (1-z)^k := by
  simp [diag, Polynomial.eval_finset_sum]

theorem diag_eval (m : ℕ) (z : ℂ) : z * (diag m).eval z = 1 - (1-z)^(m+1) := by
  rw [diag_eval_sum, mul_comm]
  simpa only [sub_sub_cancel] using geom_sum_mul_neg (1-z) (m+1)

private theorem geometric_sum_ne {m : ℕ} (hl : 3 ≤ m) (hu : m ≤ 5)
    (w : ℂ) (hw : Complex.normSq w = 1) (hr : 1 < 2 * w.re) :
    (∑ k ∈ Finset.range (m+1), w^k) ≠ 0 := by
  let t : ℝ := 2 * w.re
  have ht : 1 < t := hr
  have hrel : w^2 + 1 = (t : ℂ) * w := by
    unfold t
    rw [← Complex.add_conj, add_mul, mul_comm (conj w), Complex.mul_conj, hw]
    simp [sq]
  have hw0 : w ≠ 0 := by
    intro he
    simp [he] at hw
  have hw1 : 1 + w ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
    linarith
  interval_cases m
  · have hid : (∑ k ∈ Finset.range (3+1), w^k) = (1+w) * ((t : ℂ) * w) := by
      rw [← hrel]
      norm_num [Finset.sum_range_succ]
      ring
    rw [hid]
    exact mul_ne_zero hw1 (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0)) hw0)
  · have hid : (∑ k ∈ Finset.range (4+1), w^k) =
        w^2 * ((t : ℂ)^2 + t - 1) := by
      norm_num [Finset.sum_range_succ]
      linear_combination (w^2 + 1 + t * w + w) * hrel
    rw [hid]
    have ht0 : t^2 + t - 1 ≠ 0 := by nlinarith [sq_nonneg t]
    exact mul_ne_zero (pow_ne_zero _ hw0) (by exact_mod_cast ht0)
  · have hid : (∑ k ∈ Finset.range (5+1), w^k) =
        (1+w) * w^2 * ((t : ℂ)^2 - 1) := by
      norm_num [Finset.sum_range_succ]
      linear_combination (1+w) * (w^2 + 1 + t * w) * hrel
    rw [hid]
    have ht0 : t^2 - 1 ≠ 0 := by nlinarith
    exact mul_ne_zero (mul_ne_zero hw1 (pow_ne_zero _ hw0)) (by exact_mod_cast ht0)

theorem diag_ne {m : ℕ} (hl : 3 ≤ m) (hu : m ≤ 5) (z : ℂ) (hz : ‖z‖ < 1) :
    (diag m).eval z ≠ 0 := by
  intro h
  let w := 1-z
  have hw : w^(m+1) = 1 := by
    have he := diag_eval m z
    rw [h, mul_zero] at he
    exact (sub_eq_zero.mp he.symm).symm
  have hn : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.succ_ne_zero m)).mp
    rw [← norm_pow, hw, norm_one, one_pow]
  have hs : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  have hr : 1 < 2*w.re := by
    have hd : ‖1-w‖ < 1 := by simpa only [w, sub_sub_cancel] using hz
    have hd' := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hd
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, hs,
      one_mul, Complex.conj_re, one_pow] at hd'
    linarith
  rw [diag_eval_sum] at h
  exact geometric_sum_ne hl hu w hs hr h

end
end Borcea.Small
