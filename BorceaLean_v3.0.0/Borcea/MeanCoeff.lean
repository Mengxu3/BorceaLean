import Borcea.OffsetBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Factorial.BigOperators

open Polynomial Finset MeasureTheory
namespace Borcea.Offset
noncomputable section
variable {m : ℕ}

private theorem beta_expansion (j m : ℕ) (h : j ≤ m) :
    ((m:ℂ)+1) * (∫ x in (0:ℝ)..1, (x:ℂ)^(m-j) * (1-(x:ℂ))^j) =
      ((m.choose j : ℂ))⁻¹ := by
  let a := m-j
  have hs : a+(j+1) = m+1 := by omega
  have hb := Complex.betaIntegral_eval_nat_add_one_right (u := (a:ℂ)+1)
      (by simp; positivity) j
  simp only [Complex.betaIntegral,add_sub_cancel_right,Complex.cpow_natCast] at hb
  have hp : ∏ i ∈ range (j+1), ((a:ℂ)+1+i) = ((a+1).ascFactorial (j+1):ℂ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  have hd : ((a+1).ascFactorial (j+1):ℂ) =
      ((m:ℂ)+1) * (m.choose j : ℂ) * j.factorial := by
    have hk : a.factorial * (a+1).ascFactorial (j+1) =
        a.factorial * ((m+1) * m.choose j * j.factorial) := by
      rw [Nat.factorial_mul_ascFactorial, hs, Nat.factorial_succ,
        ← Nat.choose_mul_factorial_mul_factorial h]
      dsimp [a]
      ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) hk
  rw [hb, hp, hd]
  have hk : (m.choose j:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have hj : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp


private theorem expansion (e : Fin m → ℂ) {x : ℂ} (hx : x ≠ 0) :
    ∏ i, (x+(x-1)*e i) = ∑ j ∈ range (m+1),
      ((-1:ℂ)^j * (∏ i, (1+Polynomial.X*C (e i))).coeff j) *
      (x^(m-j) * (1-x)^j) := by
  let f := ∏ i, (1+Polynomial.X*C (e i))
  have hd : f.natDegree < m+1 := by
    apply Nat.lt_succ_of_le
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hh (i : Fin m) : (1+Polynomial.X*C (e i)).natDegree ≤ 1 := by
      apply Polynomial.natDegree_add_le_of_degree_le (by simp)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    simpa using Finset.sum_le_sum (s := univ) fun i _ => hh i
  have hp : ∏ i, (x+(x-1)*e i) = x^m * f.eval ((x-1)/x) := by
    unfold f
    rw [Polynomial.eval_prod, show x^m = ∏ _i : Fin m, x by simp,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [eval_add,eval_one,eval_mul,eval_X,eval_C]
    field_simp
  rw [hp,Polynomial.eval_eq_sum_range' hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [div_pow,show x^m = x^(m-j) * x^j by rw [← pow_add,Nat.sub_add_cancel h],
    show x-1 = (-1:ℂ)*(1-x) by ring, mul_pow]
  unfold f
  field_simp

/-- The constant coefficient of the offset polynomial, with sign reversed. -/
theorem constant_expansion (d : Offset m) :
    -d.P.eval 0 = ∑ j ∈ range (m+1), (-1:ℂ)^j *
      ((∏ i, (1+Polynomial.X*C (d.ε i))).coeff j / (m.choose j : ℂ)) := by
  let f := ∏ i, (1+Polynomial.X*C (d.ε i))
  have h : (∫ x in (0:ℝ)..1, d.P.derivative.eval (x:ℂ)) = -d.P.eval 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => d.P.eval (x:ℂ))
      (fun x _ => (d.P.hasDerivAt (x:ℂ)).comp_ofReal)
      (Continuous.intervalIntegrable (d.P.derivative.continuous.comp Complex.continuous_ofReal) _ _)]
    simp [d.one]
  let g := fun (j : ℕ) (x : ℝ) => ((-1:ℂ)^j * f.coeff j) *
    (((m:ℂ)+1) * ((x:ℂ)^(m-j) * (1-(x:ℂ))^j))
  have hi : (∫ x in (0:ℝ)..1, d.P.derivative.eval (x:ℂ)) =
      ∫ x in (0:ℝ)..1, ∑ j ∈ range (m+1), g j x := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx.1)
    simp only [d.derivative,eval_mul,eval_C, Polynomial.eval_prod,eval_add,eval_sub,eval_X,eval_one]
    rw [expansion d.ε hx',Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [g,f]
    ring
  rw [← h,hi,intervalIntegral.integral_finset_sum
    (f := g) (fun j _ => Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold g f
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    beta_expansion j m (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    div_eq_mul_inv, mul_assoc]


private theorem two_coeffs (e : Fin m → ℂ) (s : Finset (Fin m)) :
    let f := ∏ i ∈ s, (1+Polynomial.X*C (e i))
    f.coeff 0 = 1 ∧ f.coeff 1 = ∑ i ∈ s, e i ∧
    2*f.coeff 2 = (∑ i ∈ s, e i)^2 - ∑ i ∈ s, (e i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    simp only [Finset.prod_insert hi,Finset.sum_insert hi, add_mul, one_mul,
      mul_assoc, Polynomial.coeff_add, coeff_X_mul_zero, coeff_X_mul, coeff_C_mul,
      h0,h1, add_zero,mul_one]
    exact ⟨trivial, add_comm _ _, by linear_combination h2⟩

private theorem sq_sum (u : Fin m → ℝ) (hu : ∑ i, u i = 0) {k : ℝ} (hk : ∀ i, u i ≤ k) :
    (∑ i, (u i)^2) ≤ (m:ℝ)*(m-1)*k^2 := by
  have hsum : ∑ i, (k-u i) = (m:ℝ)*k := by
    rw [Finset.sum_sub_distrib,hu]
    simp
  have h (i : Fin m) : (u i)^2 + ((m:ℝ)-2)*k*u i ≤ ((m:ℝ)-1)*k^2 := by
    have ha : k-u i ≤ (m:ℝ)*k := hsum ▸ Finset.single_le_sum
      (f := fun i => k-u i) (fun i _ => sub_nonneg.mpr (hk i)) (Finset.mem_univ i)
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (hk i))]
  have he := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_zero,add_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at he
  exact he


private theorem choose2 {m : ℕ} (hm : 2 ≤ m) :
    2 * (m.choose 2 : ℝ) = (m:ℝ)*(m-1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 2
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ m) (R := ℝ)]
  exact_mod_cast show 2 * m.choose 2 = m * (m-1) by linarith

/-- The centered list and the chord estimate on its real parts give two
lower bounds for the real part of its normalized second coefficient. -/
theorem second_lower (d : Offset m) (hm : 2 ≤ m) :
    max (-(d.energy / ((m:ℝ)-1))) (d.energy / ((m:ℝ)-1) - 2*(1/d.R-1)^2) ≤
    ((∏ i, (1+Polynomial.X*C (d.ε i))).coeff 2 / (m.choose 2 : ℂ)).re := by
  let f := ∏ i, (1+Polynomial.X*C (d.ε i))
  have h₁ : ∑ i, (d.ε i).re = 0 := by rw [← Complex.re_sum,d.centered,Complex.zero_re]
  have h₂ (i) : (d.ε i).re ≤ 1/d.R-1 := by
    have h := (1+d.ε i).re_le_norm.trans (d.eps_norm i)
    rw [Complex.add_re,Complex.one_re] at h
    linarith
  have he := d.energy_eq (by omega)
  have hsq := sq_sum (fun i => (d.ε i).re) h₁ h₂
  have hab : (∑ i, (d.ε i).re^2) ≤ (m:ℝ)*d.energy := by
    rw [← he]
    exact Finset.sum_le_sum fun i _ => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (d.ε i).im]
  have hid (i) : ((d.ε i)^2).re = 2*(d.ε i).re^2 - ‖d.ε i‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply, sq, Complex.mul_re]
    ring
  have hz : 2*(f.coeff 2).re = (m:ℝ)*d.energy - 2*∑ i, (d.ε i).re^2 := by
    have h := congrArg Complex.re (two_coeffs d.ε univ).2.2
    rw [d.centered,Complex.sub_re,Complex.re_sum] at h
    simp only [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, he,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0), Complex.zero_re] at h
    unfold f
    linarith
  have hc : 0 < (m.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [Complex.div_natCast_re]
  change _ ≤ (f.coeff 2).re / (m.choose 2:ℝ)
  apply max_le
  · rw [neg_div',div_le_div_iff₀ (by linarith) hc]
    linarith only [mul_le_mul_of_nonneg_right hab (by linarith : 0 ≤ (m:ℝ)-1),
      congrArg (fun x : ℝ => x * d.energy) (choose2 hm),
      congrArg (fun x : ℝ => x * ((m:ℝ)-1)) hz]
  · rw [sub_le_iff_le_add,div_add' _ _ _ hc.ne',div_le_div_iff₀ (by linarith) hc]
    linarith only [mul_le_mul_of_nonneg_right hsq (by linarith : 0 ≤ (m:ℝ)-1),
      congrArg (fun x : ℝ => x * d.energy) (choose2 hm),
      congrArg (fun x : ℝ => x * ((m:ℝ)-1) * (1/d.R-1)^2) (choose2 hm),
      congrArg (fun x : ℝ => x * ((m:ℝ)-1)) hz]


/-- Removing the first three terms of the exact expansion leaves a tail
controlled by absolute values of normalized elementary symmetric functions. -/
theorem constant_lower (d : Offset m) (hm : 2 ≤ m) {T : ℝ}
    (ht : (∑ j ∈ Icc 3 m,
      ‖(∏ i, (1+Polynomial.X*C (d.ε i))).coeff j / (m.choose j : ℂ)‖) ≤ T) :
    1 + max (-(d.energy / ((m:ℝ)-1)))
      (d.energy / ((m:ℝ)-1) - 2*(1/d.R-1)^2) - T ≤ ‖d.P.eval 0‖ := by
  let f := ∏ i, (1+Polynomial.X*C (d.ε i))
  let g := fun j : ℕ => (-1:ℂ)^j * (f.coeff j / (m.choose j : ℂ))
  obtain ⟨h0,h1,_⟩ := two_coeffs d.ε univ
  have hg : (∑ j ∈ range 3, g j) = 1 + f.coeff 2 / (m.choose 2 : ℂ) := by
    simp only [Finset.sum_range_succ,g,f,h0,h1,d.centered]
    norm_num
  have he : -d.P.eval 0 = 1 + f.coeff 2 / (m.choose 2 : ℂ) + ∑ j ∈ Icc 3 m, g j := by
    rw [d.constant_expansion,← Finset.sum_range_add_sum_Ico g (by omega : 3 ≤ m+1),hg,
      show Ico 3 (m+1) = Icc 3 m by ext; simp; omega]
  have hb : ‖∑ j ∈ Icc 3 m, g j‖ ≤ T := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [g,f,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using ht
  have hn := (Complex.abs_re_le_norm (∑ j ∈ Icc 3 m, g j)).trans hb
  have h := (-d.P.eval 0).re_le_norm
  rw [norm_neg,he,Complex.add_re,Complex.add_re,Complex.one_re] at h
  have hu := d.second_lower hm
  unfold f at h
  linarith only [h,hu,(abs_le.mp hn).1]

end
end Borcea.Offset
