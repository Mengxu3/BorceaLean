import Borcea.Step8C

open scoped BigOperators
open Polynomial MeasureTheory

namespace Borcea
noncomputable section

/-! The exact moving-endpoint identities of the large-degree argument.
The asymptotic endpoint lemma is not asserted in this module. -/

def endpointF9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∏ j, (1 - (x : ℂ) * reciprocal8 h w j)

def endpointPi9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) : ℝ :=
  ∏ j, ‖reciprocal8 h w j‖

-- k = m/h in the manuscript.
def endpointK9 (m : ℕ) (h : ℝ) : ℝ := (m : ℝ) / h

def endpointJ9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) (b : ℝ) : ℂ :=
  ∫ x in (-1 / endpointK9 m h)..(h - b), endpointF9 h w x

theorem endpointF_zero9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) :
    endpointF9 h w 0 = 1 := by
  simp [endpointF9]

theorem endpointF_continuous9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) :
    Continuous (endpointF9 h w) := by
  unfold endpointF9
  fun_prop

theorem excluded_difference_ne9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ)
    (hex : ∀ j, 1 < ‖(h : ℂ) - w j‖) (j : Fin m) :
    (h : ℂ) - w j ≠ 0 := by
  intro hz
  have hj := hex j
  rw [hz, norm_zero] at hj
  norm_num at hj

theorem target_eval_product9 {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (z : ℂ) :
    (targetPolynomial a y).eval z = (z - a) * ∏ i, (z - y i) := by
  simp [targetPolynomial, Polynomial.eval_prod]

theorem target_eval_target9 {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).eval a = 0 := by
  rw [target_eval_product9, sub_self, zero_mul]

theorem derivative_eval_product9 {m : ℕ} (a : ℂ) (y w : Fin m → ℂ)
    (hf : CriticalFactorization a y w) (z : ℂ) :
    (targetPolynomial a y).derivative.eval z =
      ((m : ℂ) + 1) * ∏ j, (z - w j) := by
  unfold CriticalFactorization at hf
  rw [hf]
  simp [Polynomial.eval_prod]

theorem derivative_at_centre_ne9 {m : ℕ} (a : ℂ) (y w : Fin m → ℂ)
    (h : ℝ) (hf : CriticalFactorization a y w)
    (hne : ∀ j, (h : ℂ) - w j ≠ 0) :
    (targetPolynomial a y).derivative.eval (h : ℂ) ≠ 0 := by
  rw [derivative_eval_product9 a y w hf]
  exact mul_ne_zero (degree_complex_ne_zero m)
    (Finset.prod_ne_zero_iff.mpr (fun j _ => hne j))

-- The algebraic identity is the reciprocal_product theorem from Core.
theorem endpointF_mul_derivative9 {m : ℕ} (a : ℂ) (y w : Fin m → ℂ)
    (h x : ℝ) (hf : CriticalFactorization a y w)
    (hne : ∀ j, (h : ℂ) - w j ≠ 0) :
    (targetPolynomial a y).derivative.eval (h : ℂ) * endpointF9 h w x =
      (targetPolynomial a y).derivative.eval ((h : ℂ) - (x : ℂ)) := by
  rw [derivative_eval_product9 a y w hf, derivative_eval_product9 a y w hf]
  rw [mul_assoc]
  unfold endpointF9 reciprocal8
  rw [reciprocal_product (h : ℂ) (x : ℂ) w hne]

theorem endpointF_eq_ratio9 {m : ℕ} (a : ℂ) (y w : Fin m → ℂ)
    (h x : ℝ) (hf : CriticalFactorization a y w)
    (hne : ∀ j, (h : ℂ) - w j ≠ 0) :
    endpointF9 h w x =
      (targetPolynomial a y).derivative.eval ((h : ℂ) - (x : ℂ)) /
        (targetPolynomial a y).derivative.eval (h : ℂ) := by
  apply (eq_div_iff (derivative_at_centre_ne9 a y w h hf hne)).2
  rw [mul_comm]
  exact endpointF_mul_derivative9 a y w h x hf hne

-- A primitive along the horizontal real path. Complex differentiation is
-- restricted to the real axis only after applying the chain rule.
theorem endpoint_primitive_deriv9 {m : ℕ} (a : ℂ) (y w : Fin m → ℂ)
    (h x : ℝ) (hf : CriticalFactorization a y w)
    (hne : ∀ j, (h : ℂ) - w j ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      -(targetPolynomial a y).eval ((h : ℂ) - (t : ℂ)) /
        (targetPolynomial a y).derivative.eval (h : ℂ))
      (endpointF9 h w x) x := by
  let p := targetPolynomial a y
  have hs : HasDerivAt (fun z : ℂ => (h : ℂ) - z) (-1 : ℂ) (x : ℂ) :=
    (hasDerivAt_id' (x : ℂ)).const_sub (h : ℂ)
  have hc := (p.hasDerivAt ((h : ℂ) - (x : ℂ))).comp (x : ℂ) hs
  have hc' : HasDerivAt (fun z : ℂ => p.eval ((h : ℂ) - z))
      (-(p.derivative.eval ((h : ℂ) - (x : ℂ)))) (x : ℂ) := by
    simpa only [Function.comp_apply, mul_neg, mul_one] using hc
  have hn := hc'.fun_neg.mul_const (p.derivative.eval (h : ℂ))⁻¹
  have hr := hn.comp_ofReal
  rw [endpointF_eq_ratio9 a y w h x hf hne]
  simpa only [neg_neg, ← div_eq_mul_inv, p] using hr

-- FTC, including reversed endpoints; no assumption b ≤ a is required.
theorem endpoint_integral9 {m : ℕ} (a : ℝ) (y w : Fin m → ℂ)
    (h b : ℝ) (hf : CriticalFactorization (a : ℂ) y w)
    (hne : ∀ j, (h : ℂ) - w j ≠ 0) :
    (∫ x in (h-a)..(h-b), endpointF9 h w x) =
      -(targetPolynomial (a : ℂ) y).eval (b : ℂ) /
        (targetPolynomial (a : ℂ) y).derivative.eval (h : ℂ) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := h-a) (b := h-b)
    (fun x _ => endpoint_primitive_deriv9 (a : ℂ) y w h x hf hne)
    ((endpointF_continuous9 h w).intervalIntegrable (h-a) (h-b))
  have ha : (h : ℂ) - ((h-a : ℝ) : ℂ) = (a : ℂ) := by push_cast; ring
  have hb : (h : ℂ) - ((h-b : ℝ) : ℂ) = (b : ℂ) := by push_cast; ring
  rw [ha, hb, target_eval_target9, neg_zero, zero_div, sub_zero] at hi
  exact hi

theorem endpoint_left9 {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    -1 / endpointK9 m (realCentre8 m a) = realCentre8 m a - a := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn : 0 < (m : ℝ) + 1 := by positivity
  have hh : 0 < realCentre8 m a := by
    unfold realCentre8
    positivity
  have hk : 0 < endpointK9 m (realCentre8 m a) := div_pos hmR hh
  apply (div_eq_iff hk.ne').2
  unfold endpointK9 realCentre8
  field_simp [hmR.ne', hn.ne', ha.ne'] <;> ring

theorem moving_endpoint_identity9 {m : ℕ} (hm : 0 < m) (a b : ℝ)
    (ha : 0 < a) (y w : Fin m → ℂ)
    (hf : CriticalFactorization (a : ℂ) y w)
    (hne : ∀ j, (realCentre8 m a : ℂ) - w j ≠ 0) :
    endpointJ9 (realCentre8 m a) w b =
      -(targetPolynomial (a : ℂ) y).eval (b : ℂ) /
        (targetPolynomial (a : ℂ) y).derivative.eval (realCentre8 m a : ℂ) := by
  unfold endpointJ9
  rw [endpoint_left9 hm a ha]
  exact endpoint_integral9 a y w (realCentre8 m a) b hf hne

theorem endpointPi_nonneg9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) :
    0 ≤ endpointPi9 h w := by
  exact Finset.prod_nonneg (fun j _ => norm_nonneg _)

theorem endpointPi_eq_inv9 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) :
    endpointPi9 h w = (∏ j, ‖(h : ℂ) - w j‖)⁻¹ := by
  unfold endpointPi9 reciprocal8
  simp only [norm_inv, Finset.prod_inv_distrib]

theorem endpointJ_norm9 {m : ℕ} (hm : 0 < m) (a b : ℝ)
    (ha : 0 < a) (y w : Fin m → ℂ)
    (hf : CriticalFactorization (a : ℂ) y w)
    (hne : ∀ j, (realCentre8 m a : ℂ) - w j ≠ 0) :
    ‖endpointJ9 (realCentre8 m a) w b‖ =
      (‖(b : ℂ) - (a : ℂ)‖ / ((m : ℝ) + 1)) *
        endpointPi9 (realCentre8 m a) w * ∏ i, ‖(b : ℂ) - y i‖ := by
  rw [moving_endpoint_identity9 hm a b ha y w hf hne, norm_div, norm_neg,
    target_eval_product9, derivative_eval_product9 (a : ℂ) y w hf, norm_mul,
    degree_norm, norm_prod, norm_prod, endpointPi_eq_inv9]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem endpointJ_zero9 {m : ℕ} (hm : 0 < m) (a : ℝ)
    (ha : 0 < a) (y w : Fin m → ℂ)
    (hf : CriticalFactorization (a : ℂ) y w)
    (hne : ∀ j, (realCentre8 m a : ℂ) - w j ≠ 0) :
    endpointK9 m (realCentre8 m a) * ‖endpointJ9 (realCentre8 m a) w 0‖ =
      endpointPi9 (realCentre8 m a) w * ∏ i, ‖y i‖ := by
  rw [endpointJ_norm9 hm a 0 ha y w hf hne]
  simp only [Complex.ofReal_zero, zero_sub, norm_neg, Complex.norm_of_nonneg ha.le]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn : 0 < (m : ℝ) + 1 := by positivity
  unfold endpointK9 realCentre8
  field_simp [hmR.ne', hn.ne', ha.ne'] <;> ring

theorem normalized_root_prod9 {m : ℕ} (hm : 0 < m) (y : Fin m → ℂ)
    (hb : otherBudget y 0 = (m : ℝ) + 1) :
    (∏ i, ‖y i‖) ≤ (1 + 1 / (m : ℝ)) ^ m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : (∑ i, ‖y i‖) = (m : ℝ) + 1 := by
    simpa [otherBudget] using hb
  have hg := amgm_fin_pow hm (fun i => ‖y i‖) (fun i => norm_nonneg _)
  rw [hs] at hg
  have he : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
    field_simp [hmR.ne'] <;> ring
  rw [he] at hg
  exact hg

theorem normalized_root_prod_exp9 {m : ℕ} (hm : 0 < m) (y : Fin m → ℂ)
    (hb : otherBudget y 0 = (m : ℝ) + 1) :
    (∏ i, ‖y i‖) ≤ Real.exp 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbase : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    simpa only [add_comm] using Real.add_one_le_exp (1 / (m : ℝ))
  have hp : (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m := by
    gcongr
  have he : (Real.exp (1 / (m : ℝ))) ^ m = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hmR.ne']
  exact (normalized_root_prod9 hm y hb).trans (hp.trans_eq he)

theorem normalized_endpoint_bound9 {m : ℕ} (hm : 0 < m) (a : ℝ)
    (ha : 0 < a) (y w : Fin m → ℂ)
    (hb : otherBudget y 0 = (m : ℝ) + 1)
    (hf : CriticalFactorization (a : ℂ) y w)
    (hne : ∀ j, (realCentre8 m a : ℂ) - w j ≠ 0) :
    endpointK9 m (realCentre8 m a) * ‖endpointJ9 (realCentre8 m a) w 0‖ ≤
      Real.exp 1 * endpointPi9 (realCentre8 m a) w := by
  rw [endpointJ_zero9 hm a ha y w hf hne, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left (normalized_root_prod_exp9 hm y hb)
    (endpointPi_nonneg9 _ _)

-- Collect the exact endpoint prerequisites without assuming a Schur witness.
theorem normalized_endpoint_data9 {m : ℕ} (hm : 0 < m) (a : ℝ)
    (ha : 0 < a) (y : Fin m → ℂ)
    (hb : otherBudget y 0 = (m : ℝ) + 1)
    (hex : ∀ q : ℂ, Critical (a : ℂ) y q →
      1 < ‖gcCentre m (a : ℂ) - q‖) :
    ∃ w : Fin m → ℂ, CriticalFactorization (a : ℂ) y w ∧
      (∀ j, ‖reciprocal8 (realCentre8 m a) w j‖ < 1) ∧
      -1 ≤ (∑ j, reciprocal8 (realCentre8 m a) w j).re ∧
      (∀ b : ℝ, endpointJ9 (realCentre8 m a) w b =
        -(targetPolynomial (a : ℂ) y).eval (b : ℂ) /
          (targetPolynomial (a : ℂ) y).derivative.eval (realCentre8 m a : ℂ)) ∧
      endpointK9 m (realCentre8 m a) * ‖endpointJ9 (realCentre8 m a) w 0‖ ≤
        Real.exp 1 * endpointPi9 (realCentre8 m a) w := by
  obtain ⟨w, hf, ⟨S⟩⟩ := malamud_pereira8C (a : ℂ) y
  have hx : ∀ j, 1 < ‖(realCentre8 m a : ℂ) - w j‖ := by
    intro j
    rw [realCentre8_cast]
    exact hex (w j) (critical_of_factorization (a : ℂ) y w hf j)
  have hne := excluded_difference_ne9 (realCentre8 m a) w hx
  refine ⟨w, hf, reciprocal_norm_lt_one8 _ w hx, ?_, ?_, ?_⟩
  · exact normalized_reciprocal_sum_lower8 hm a y w ha hb hf hex S
  · intro b
    exact moving_endpoint_identity9 hm a b ha y w hf hne
  · exact normalized_endpoint_bound9 hm a ha y w hb hf hne

end
end Borcea

#print axioms Borcea.endpointF_zero9
#print axioms Borcea.endpointF_continuous9
#print axioms Borcea.excluded_difference_ne9
#print axioms Borcea.target_eval_product9
#print axioms Borcea.target_eval_target9
#print axioms Borcea.derivative_eval_product9
#print axioms Borcea.derivative_at_centre_ne9
#print axioms Borcea.endpointF_mul_derivative9
#print axioms Borcea.endpointF_eq_ratio9
#print axioms Borcea.endpoint_primitive_deriv9
#print axioms Borcea.endpoint_integral9
#print axioms Borcea.endpoint_left9
#print axioms Borcea.moving_endpoint_identity9
#print axioms Borcea.endpointPi_nonneg9
#print axioms Borcea.endpointPi_eq_inv9
#print axioms Borcea.endpointJ_norm9
#print axioms Borcea.endpointJ_zero9
#print axioms Borcea.normalized_root_prod9
#print axioms Borcea.normalized_root_prod_exp9
#print axioms Borcea.normalized_endpoint_bound9
#print axioms Borcea.normalized_endpoint_data9
