import Borcea.LogDisk

/-!
# Partial fractions for the disk from the critical radii

The integrals J₀, J₁ and J₂ can be evaluated together. The formulas
have three logarithms with poles at a, 1 and -1.
-/
namespace Borcea
open MeasureTheory Set
noncomputable section
variable {a b y : ℝ}

def weightedJ (j : ℕ) (a y : ℝ) :=
  ∫ x in (0:ℝ)..y, x^j/((a-x)*(1-x^2))

theorem weightedJ_pos_denom (ha : 1 < a) (hy' : y < 1)
    {x : ℝ} (hx : x ∈ Icc 0 y) : 0 < (a-x)*(1-x^2) :=
  mul_pos (sub_pos.mpr (hx.2.trans_lt (hy'.trans ha))) (by nlinarith [hx.1,hx.2])

theorem weightedJ_integrable (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) (j : ℕ) :
    IntervalIntegrable (fun x => x^j/((a-x)*(1-x^2))) volume 0 y :=
  (ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun _ hx => (weightedJ_pos_denom ha hy' hx).ne')).intervalIntegrable_of_Icc hy

theorem weightedJ_nonneg (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) (j : ℕ) :
    0 ≤ weightedJ j a y :=
  intervalIntegral.integral_nonneg hy (fun _ hx =>
    div_nonneg (pow_nonneg hx.1 j) (weightedJ_pos_denom ha hy' hx).le)

theorem weightedJ_antitone (ha : 1 < a) (hab : a ≤ b) (hy : 0 ≤ y) (hy' : y < 1) (j : ℕ) :
    weightedJ j b y ≤ weightedJ j a y := by
  apply intervalIntegral.integral_mono_on hy (weightedJ_integrable (ha.trans_le hab) hy hy' j)
    (weightedJ_integrable ha hy hy' j)
  intro x hx
  exact div_le_div_of_nonneg_left (pow_nonneg hx.1 j) (weightedJ_pos_denom ha hy' hx)
    (mul_le_mul_of_nonneg_right (by linarith) (by nlinarith [hx.1,hx.2]))

theorem weightedJ_mul_antitone (ha : 1 < a) (hab : a ≤ b) (hy : 0 ≤ y) (hy' : y < 1) :
    b*weightedJ 0 b y ≤ a*weightedJ 0 a y := by
  unfold weightedJ
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hy
    ((weightedJ_integrable (ha.trans_le hab) hy hy' 0).const_mul _)
    ((weightedJ_integrable ha hy hy' 0).const_mul _)
  intro x hx
  simp only [pow_zero, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (weightedJ_pos_denom (ha.trans_le hab) hy' hx)
    (weightedJ_pos_denom ha hy' hx)]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1]) (by nlinarith [hx.1,hx.2])

def weightedJFormula (j : ℕ) (a y : ℝ) : ℝ :=
  a^j/(a^2-1) * Real.log (1-y/a) -
  1/(2*(a-1)) * Real.log (1-y) +
  (-1)^j/(2*(a+1)) * Real.log (1+y)

private theorem weightedJ_deriv (ha : 1 < a) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    {j : ℕ} (hj : j ≤ 2) :
    HasDerivAt (weightedJFormula j a) (x^j/((a-x)*(1-x^2))) x := by
  have ha' : 0 < a := by linarith
  have ha₁ : 0 < 1-x/a := sub_pos.mpr ((div_lt_one ha').mpr (hx'.trans ha))
  have ha₂ : 0 < 1-x := by linarith
  have ht := ((((((hasDerivAt_id' x).div_const a).const_sub 1).log ha₁.ne').const_mul
    (a^j/(a^2-1))).sub ((((hasDerivAt_id' x).const_sub 1).log ha₂.ne').const_mul
      (1/(2*(a-1))))).add ((((hasDerivAt_id' x).const_add 1).log
        (by linarith : 1+x ≠ 0)).const_mul ((-1)^j/(2*(a+1))))
  convert ht using 1
  have h₁ : 0 < a^2-1 := by nlinarith
  have h₂ : 0 < 1-x^2 := by nlinarith
  have h₃ : 0 < a-1 := by linarith
  have h₄ : 0 < a-x := by linarith
  interval_cases j <;> field_simp <;> ring

theorem weightedJ_eq (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1)
    {j : ℕ} (hj : j ≤ 2) : weightedJ j a y = weightedJFormula j a y := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := weightedJFormula j a)
    (fun x hx => weightedJ_deriv ha (show 0 ≤ x by rw [uIcc_of_le hy] at hx; exact hx.1)
      (by rw [uIcc_of_le hy] at hx; exact hx.2.trans_lt hy') hj)
    (weightedJ_integrable ha hy hy' j)
  simpa [weightedJ,weightedJFormula] using h
end
end Borcea
