import Borcea.FarOrigin

/-!
# Exponential moments on the unit interval

Integrating by parts on the finite interval and dropping the endpoint
contribution gives the gamma integral bound used in §4 directly.
-/
open Real MeasureTheory Set Finset
namespace Borcea.Far
noncomputable section

private theorem decay_deriv (A t : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-A*x)) (-A*exp (-A*t)) t := by
  simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-A)).exp

theorem exp_moment (n : ℕ) {A : ℝ} (ha : 0 < A) :
    (∫ t in (0:ℝ)..1, t^n*exp (-A*t)) ≤ (n.factorial:ℝ)/A^(n+1) := by
  induction n with
  | zero =>
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => decay_deriv A t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul, mul_zero, exp_zero] at h
    simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,Nat.zero_add,pow_one]
    rw [le_div_iff₀ ha]
    linarith only [h,exp_pos (-A*1)]
  | succ n ih =>
    let f (j : ℕ) (t : ℝ) := t^j*exp (-A*t)
    have hd (t : ℝ) : HasDerivAt (f (n+1)) (((n:ℝ)+1)*f n t - A*f (n+1) t) t := by
      unfold f
      convert ((hasDerivAt_id' t).fun_pow (n+1)).mul (decay_deriv A t) using 1
      rw [Nat.add_sub_cancel,Nat.cast_succ]
      ring
    have h₁ : IntervalIntegrable (fun t => ((n:ℝ)+1)*f n t) volume 0 1 :=
      Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
    have h₂ : IntervalIntegrable (fun t => A*f (n+1) t) volume 0 1 :=
      Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (h₁.sub h₂)
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    have hb : 0 ≤ f (n+1) 1-f (n+1) 0 := by
      simp [f,(exp_pos _).le]
    rw [← h] at hb
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ A (n+1), div_mul_eq_div_div,
      le_div_iff₀ ha, mul_comm _ A, mul_div_assoc]
    exact (sub_nonneg.mp hb).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem exp_product_bound (k : ℕ) {W A : ℝ} (hw : 0 ≤ W) (ha : 0 < A) :
    (∫ t in (0:ℝ)..1, t^2*(1+W*t)^k*exp (-A*t)) ≤
      ∑ j ∈ range (k+1), ((k.choose j:ℝ)*W^j)*(((j+2).factorial:ℝ)/A^(j+3)) := by
  let f (j : ℕ) (t : ℝ) := ((k.choose j:ℝ)*W^j)*(t^(j+2)*exp (-A*t))
  have he (t : ℝ) : t^2*(1+W*t)^k*exp (-A*t) = ∑ j ∈ range (k+1), f j t := by
    rw [add_comm 1, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f,mul_pow,one_pow,pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f := f)
    (fun j _ => Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  apply Finset.sum_le_sum
  intro j _
  unfold f
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (exp_moment (j+2) ha) (by positivity)

end
end Borcea.Far
