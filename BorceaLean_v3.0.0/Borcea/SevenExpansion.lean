import Borcea.SevenRegion

/-! # The projection as a real polynomial

Projection commutes with expansion in the real parameter. Each
coefficient is bounded by the corresponding binomial coefficient,
independently of the chosen direction.
-/
namespace Borcea.Seven
open Polynomial MeasureTheory
variable {m : ℕ}

theorem Region.expand (d : Region) (r : Residual m) (x : ℝ) :
    d.proj r x = ∑ k ∈ Finset.range (m+1), d.coeff r k*x^k := by
  let q := fun i => -reciprocal8 r.a r.w i
  let f := ∏ i, (1+Polynomial.X*C (q i))
  have hd : f.natDegree < m+1 := by
    apply Nat.lt_succ_of_le
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hh (i : Fin m) : (1+Polynomial.X*C (q i)).natDegree ≤ 1 := by
      apply Polynomial.natDegree_add_le_of_degree_le (by simp)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  have he : endpointF9 r.a r.w x = f.eval (x:ℂ) := by
    unfold endpointF9 f q
    rw [Polynomial.eval_prod]
    simp [sub_eq_add_neg,mul_comm (x:ℂ)]
  rw [Region.proj,he,Polynomial.eval_eq_sum_range' hd,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_pow, Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  rfl

private theorem product_bound (q : Fin m → ℂ) (hq : ∀ i, ‖q i‖ ≤ 1)
    (s : Finset (Fin m)) (k : ℕ) :
    ‖(∏ i ∈ s, (1+Polynomial.X*C (q i))).coeff k‖ ≤ (s.card.choose k : ℝ) := by
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,add_mul,one_mul,mul_assoc,coeff_add,Finset.card_insert_of_notMem hi]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero,add_zero,Nat.choose_zero_right]
      simpa using ih 0
    | succ k =>
      rw [coeff_X_mul,coeff_C_mul,Nat.choose_succ_succ',Nat.cast_add,add_comm (s.card.choose k : ℝ)]
      refine (norm_add_le _ _).trans (add_le_add (ih (k+1)) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hq i)).trans (ih k)

theorem Region.coeff_abs (d : Region) (r : Residual m) (k : ℕ) :
    |d.coeff r k| ≤ (m.choose k : ℝ) := by
  unfold Region.coeff
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    product_bound (fun i => -reciprocal8 r.a r.w i)
      (fun i => by rw [norm_neg]; exact primitive_reciprocal_le r.closed i) Finset.univ k

theorem Region.integral (d : Region) (r : Residual m) (s : ℝ) :
    (∫ x in (0:ℝ)..s, d.proj r x) =
      ∑ k ∈ Finset.range (m+1), d.coeff r k*(s^(k+1)/((k:ℝ)+1)) := by
  simp_rw [d.expand r]
  rw [intervalIntegral.integral_finset_sum (f := fun k x => d.coeff r k*x^k)
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp

end Borcea.Seven
