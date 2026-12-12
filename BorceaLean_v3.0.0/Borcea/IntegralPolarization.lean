import Borcea.PolynomialRoots

/-!
# Diagonals of a symmetric multi-affine integral

A direct recurrence differentiates the diagonal without interchanging
a limit and an integral. One polar derivative fixes one argument.
-/

open Polynomial MeasureTheory
namespace Borcea.Small
noncomputable section

def J (A : ℝ → ℂ) (k : ℕ) (z : ℂ) :=
  ∫ t in (0:ℝ)..1, A t * (1-z*(t:ℂ))^k

theorem J_succ {A : ℝ → ℂ} (hA : Continuous A) (k : ℕ) (z : ℂ) :
    J A (k+1) z = J A k z - z * J (fun t => A t * (t:ℂ)) k z := by
  unfold J
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [pow_succ]
  ring

theorem J_deriv {A : ℝ → ℂ} (hA : Continuous A) (k : ℕ) (z : ℂ) :
    HasDerivAt (J A (k+1)) (-((k:ℂ)+1)*J (fun t => A t*(t:ℂ)) k z) z := by
  induction k generalizing A with
  | zero =>
    rw [show J A (0+1) = fun w => J A 0 w - w * J (fun t => A t*(t:ℂ)) 0 w from
      funext (J_succ hA 0)]
    simp only [J, pow_zero, mul_one, Nat.cast_zero, zero_add, neg_mul, one_mul]
    simpa using (((hasDerivAt_id' z).mul_const
      (∫ t in (0:ℝ)..1, A t*(t:ℂ))).const_sub (∫ t in (0:ℝ)..1, A t))
  | succ k ih =>
    let B := fun t => A t*(t:ℂ)
    have hB : Continuous B := by unfold B; fun_prop
    rw [show J A (k+1+1) = fun w => J A (k+1) w - w * J B (k+1) w from
      funext (J_succ hA (k+1))]
    have h := (ih hA).fun_sub ((hasDerivAt_id' z).fun_mul (ih hB))
    convert h using 1
    change -(((k+1 : ℕ):ℂ)+1)*J B (k+1) z = -((k:ℂ)+1)*J B k z -
      (1*J B (k+1) z + z*(-((k:ℂ)+1)*J (fun t => B t*(t:ℂ)) k z))
    rw [J_succ hB, Nat.cast_succ]
    ring

theorem J_polar {A : ℝ → ℂ} (hA : Continuous A) (k : ℕ) (u : ℂ)
    {f : Polynomial ℂ} (he : ∀ z : ℂ, f.eval z = J A (k+1) z) (z : ℂ) :
    ((k:ℂ)+1)*f.eval z + (u-z)*f.derivative.eval z =
      J (fun t => ((k:ℂ)+1)*A t*(1-u*(t:ℂ))) k z := by
  have he' : HasDerivAt (J A (k+1)) (f.derivative.eval z) z := by
    rw [← funext he]
    exact f.hasDerivAt z
  rw [he, he'.unique (J_deriv hA k z), J_succ hA]
  unfold J
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem J_constant (m : ℕ) (z : ℂ) :
    z * J (fun _ => (m:ℂ)+1) m z = 1-(1-z)^(m+1) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -(1-z*(t:ℂ))^(m+1))
      (z*(((m:ℂ)+1)*(1-z*(x:ℂ))^m)) x := by
    have h : HasDerivAt (fun t : ℝ => 1-z*(t:ℂ)) (-z) x := by
      simpa using ((hasDerivAt_id' x).ofReal_comp.const_mul z).const_sub (1:ℂ)
    convert (h.fun_pow (m+1)).fun_neg using 1
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    ring
  unfold J
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -(1-z*(t:ℂ))^(m+1))
      (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- Two roots at 0 and 1 force the polar integral to vanish. -/
theorem integral_vanish {m : ℕ} (y w : Fin m → ℂ)
    (hf : CriticalFactorization 0 y w) (hw : ∀ j, 1 < ‖w j‖) (hy : ∃ i, y i = 1) :
    (∫ t in (0:ℝ)..1, ∏ j, (1-(w j)⁻¹*(t:ℂ))) = 0 := by
  let p := targetPolynomial 0 y
  have hn (j : Fin m) : (0:ℂ)-w j ≠ 0 := by
    simpa using (norm_pos_iff.mp (lt_trans zero_lt_one (hw j)))
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => p.eval (t:ℂ) / p.derivative.eval 0)
      (∏ j, (1-(w j)⁻¹*(x:ℂ))) x := by
    have he : p.derivative.eval (x:ℂ) / p.derivative.eval 0 =
        ∏ j, (1-(w j)⁻¹*(x:ℂ)) := by
      have ht := endpointF_eq_ratio9 0 y w 0 (-x) hf hn
      simp only [Complex.ofReal_zero, Complex.ofReal_neg, zero_sub, neg_neg, endpointF9,
        reciprocal8, inv_neg, neg_mul_neg] at ht
      rw [← ht]
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_comm]
    rw [← he]
    simpa only [div_eq_mul_inv] using (p.hasDerivAt (x:ℂ)).comp_ofReal.mul_const (p.derivative.eval 0)⁻¹
  obtain ⟨i,hi⟩ := hy
  have h1 : p.eval 1 = 0 := by
    unfold p
    rw [targetPolynomial, eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => p.eval (t:ℂ) / p.derivative.eval 0)
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [h1,show p.eval 0 = 0 from target_eval_target9 0 y]

end
end Borcea.Small
