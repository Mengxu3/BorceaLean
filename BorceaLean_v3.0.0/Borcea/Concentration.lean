import Borcea.Remaining
import Borcea.Resolvent
import Borcea.PolynomialRoots

/-!
# The endpoint R = 1

Equality in the mean bound forces the derivative to have a single
zero. The primitive then differs from a shifted power by a constant.
We use the centroid identity to minimize the sum of distances directly.
-/

open Polynomial
open scoped ComplexConjugate
namespace Borcea
noncomputable section
variable {m : ℕ}

private theorem balanced_circle (p : Fin m → ℂ) (b c : ℂ) {d : ℝ} (hd : 0 < d)
    (hc : ∀ i, ‖p i-b‖ = d) (hb : (∑ i, (p i-b)) = 0) :
    (m:ℝ)*d ≤ ∑ i, ‖p i-c‖ := by
  have he (i : Fin m) :
      d^2 + (conj (p i-b)*(b-c)).re ≤ d*‖p i-c‖ := by
    have h := (conj (p i-b)*(p i-c)).re_le_norm
    rw [norm_mul, RCLike.norm_conj, hc i] at h
    refine le_trans (le_of_eq ?_) h
    rw [← hc i]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.sum_mul, ← map_sum, hb,
    map_zero, zero_mul, Complex.zero_re, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ hd
  linarith

/-- Any multiplicity pattern is allowed. A derivative with one root
location gives the first variance bound for every choice of center. -/
theorem borceaAt_one_critical_site (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (hf : CriticalFactorization a y (fun _ => b)) : BorceaAt a y c := by
  refine ⟨b,critical_of_factorization _ _ _ hf ⟨0,hm⟩,?_⟩
  rw [norm_sub_rev]
  by_cases he : a = b
  · simp [he, totalBudget, otherBudget]
    positivity
  let f := targetPolynomial a y - (X-C b)^(m+1)
  have hz : f.derivative = 0 := by
    rw [show f = _ from rfl, map_sub, hf, derivative_pow]
    simp
  have hzero (i : Fin (m+1)) : (targetPolynomial a y).eval (allRoots8 a y i) = 0 := by
    rw [target_as_full_product8, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have heval (z : ℂ) (h : (targetPolynomial a y).eval z = 0) :
      -(z-b)^(m+1) = f.coeff 0 := by
    have hh := congrArg (Polynomial.eval z) (eq_C_of_derivative_eq_zero hz)
    rw [Polynomial.eval_C] at hh
    simpa [f,h] using hh
  have ha := heval a (by simp [targetPolynomial])
  have heq (i : Fin (m+1)) : ‖allRoots8 a y i-b‖ = ‖a-b‖ := by
    have ht := congrArg norm (neg_injective ((heval _ (hzero i)).trans ha.symm))
    rw [norm_pow, norm_pow] at ht
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : m+1 ≠ 0)).mp ht
  have hsum : (∑ i, (allRoots8 a y i-b)) = 0 := by
    have ht := critical_centroid_mul8 hm _ _ _ hf
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    rw [Finset.sum_sub_distrib, allRoots8_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    apply mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)
    linear_combination -ht
  have hh := balanced_circle _ b c (norm_pos_iff.mpr (sub_ne_zero.mpr he)) heq hsum
  simpa only [Nat.cast_add, Nat.cast_one, Fin.sum_univ_succ, allRoots8_zero,
    allRoots8_succ, totalBudget, otherBudget] using hh

namespace Residual
variable (r : Residual m)

def distance := minDistance7 r.positive_degree r.w (r.a:ℂ)
def R := r.distance * ‖primitiveMean r.a r.w‖

theorem distance_ge : 1 ≤ r.distance := by
  obtain ⟨j,hj⟩ := minDistance7_attained r.positive_degree r.w (r.a:ℂ)
  rw [distance, hj]
  exact r.missed _ (critical_of_factorization _ _ _ r.factors j)

theorem mean_le_R : ‖primitiveMean r.a r.w‖ ≤ r.R :=
  le_mul_of_one_le_left (norm_nonneg _) r.distance_ge

/-- The endpoint R = 1 is excluded without any subdivision. -/
theorem R_lt_one : r.R < 1 := by
  by_contra! h
  let q := reciprocal8 r.a r.w
  let x (i : Fin m) := (r.distance:ℂ)*q i
  let μ := (r.distance:ℂ)*primitiveMean r.a r.w
  have hd : 0 < r.distance := zero_lt_one.trans_le r.distance_ge
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
  have hx (i : Fin m) : ‖x i‖ ≤ 1 := by
    have hb : r.distance ≤ ‖(r.a:ℂ)-r.w i‖ := by
      rw [norm_sub_rev]
      exact minDistance7_le _ _ _ i
    rw [show x i = _ from rfl, norm_mul, Complex.norm_of_nonneg hd.le]
    change r.distance * ‖((r.a:ℂ)-r.w i)⁻¹‖ ≤ 1
    rw [norm_inv, ← div_eq_mul_inv, div_le_one (hd.trans_le hb)]
    exact hb
  have hμ : 1 ≤ ‖μ‖ := by
    rw [show μ = _ from rfl, norm_mul, Complex.norm_of_nonneg hd.le]
    exact h
  have hs : ∑ i, x i = (m:ℂ)*μ := by
    dsimp only [x, μ, q, primitiveMean]
    rw [← Finset.mul_sum, mul_left_comm (m:ℂ), mul_div_cancel₀ _ hm]
  have he := centered_norm_shift12 (fun i => x i-μ) μ (mean_centered_sum12 _ _ hs)
  simp only [sub_add_cancel] at he
  have hs1 : (∑ i, ‖x i‖^2) ≤ (m:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = _ := by simp
  have hs2 : (m:ℝ) ≤ (m:ℝ)*‖μ‖^2 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hμ)
  have hconst (i : Fin m) : x i = μ := by
    have hle : ‖x i-μ‖^2 ≤ ∑ j, ‖x j-μ‖^2 :=
      Finset.single_le_sum (f := fun j => ‖x j-μ‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hz : ‖x i-μ‖^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  let i : Fin m := ⟨0,r.positive_degree⟩
  have hw : r.w = fun _ => r.w i := by
    funext j
    have heq : q j = q i := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne')
      ((hconst j).trans (hconst i).symm)
    have hz : (r.a:ℂ)-r.w j = (r.a:ℂ)-r.w i := inv_injective heq
    exact sub_right_injective hz
  have hf := r.factors
  rw [hw] at hf
  exact r.nonregular ⟨r.w i, hf⟩

end Residual
end
end Borcea
