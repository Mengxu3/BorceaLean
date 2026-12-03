import Borcea.Step5

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-- A complex affine similarity, provided s is nonzero. -/
def affinePoint (s t z : ℂ) : ℂ := s * z + t

def affinePolynomial (s t : ℂ) : Polynomial ℂ :=
  C s * X + C t

theorem affine_difference (s t x y : ℂ) :
    affinePoint s t x - affinePoint s t y = s * (x - y) := by
  unfold affinePoint
  ring

theorem affine_factor_comp (s t z : ℂ) :
    (X - C (affinePoint s t z)).comp (affinePolynomial s t) =
      C s * (X - C z) := by
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  simp only [affinePoint, affinePolynomial, map_add, map_mul]
  ring

/-- Pulling back the transformed polynomial multiplies it by s^(m+1). -/
theorem target_comp_affine {m : ℕ} (a : ℂ) (y : Fin m → ℂ)
    (s t : ℂ) :
    (targetPolynomial (affinePoint s t a)
      (fun i => affinePoint s t (y i))).comp (affinePolynomial s t) =
      C (s ^ (m + 1)) * targetPolynomial a y := by
  unfold targetPolynomial
  rw [Polynomial.mul_comp, Polynomial.prod_comp]
  simp_rw [affine_factor_comp]
  rw [Finset.prod_mul_distrib]
  rw [map_pow]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_succ]
  ring

/-- The derivative of the affine polynomial is its constant slope. -/
theorem affine_derivative (s t : ℂ) :
    (affinePolynomial s t).derivative = C s := by
  simp [affinePolynomial, Polynomial.derivative_add,
    Polynomial.derivative_mul]

/-- Evaluation of the affine polynomial. -/
theorem affine_eval (s t z : ℂ) :
    (affinePolynomial s t).eval z = affinePoint s t z := by
  simp [affinePolynomial, affinePoint]

/-- Critical points correspond under every invertible complex similarity. -/
theorem critical_affine_iff {m : ℕ} (a : ℂ) (y : Fin m → ℂ)
    (s t w : ℂ) (hs : s ≠ 0) :
    Critical (affinePoint s t a) (fun i => affinePoint s t (y i))
      (affinePoint s t w) ↔ Critical a y w := by
  let p := targetPolynomial a y
  let q := targetPolynomial (affinePoint s t a)
    (fun i => affinePoint s t (y i))
  have hc : q.comp (affinePolynomial s t) = C (s ^ (m + 1)) * p :=
    target_comp_affine a y s t
  have hd := congrArg (fun f : Polynomial ℂ => f.derivative) hc
  change (q.comp (affinePolynomial s t)).derivative =
    (C (s ^ (m + 1)) * p).derivative at hd
  rw [Polynomial.derivative_comp, affine_derivative] at hd
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add] at hd
  have he : s * q.derivative.eval (affinePoint s t w) =
      s ^ (m + 1) * p.derivative.eval w := by
    have hh := congrArg (Polynomial.eval w) hd
    simpa only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, affine_eval] using hh
  change q.derivative.eval (affinePoint s t w) = 0 ↔
    p.derivative.eval w = 0
  constructor
  · intro h
    rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hs)
  · intro h
    rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hs

/-- The other-root budget scales by the modulus of s. -/
theorem otherBudget_affine {m : ℕ} (y : Fin m → ℂ)
    (c s t : ℂ) :
    otherBudget (fun i => affinePoint s t (y i)) (affinePoint s t c) =
      ‖s‖ * otherBudget y c := by
  unfold otherBudget
  simp_rw [affine_difference, norm_mul]
  rw [Finset.mul_sum]

/-- The expression defining the Gershgorin disc is similarity covariant. -/
theorem gc_expression_affine (m : ℕ) (a c w s t : ℂ) :
    ((m : ℂ) + 1) * affinePoint s t w -
      (m : ℂ) * affinePoint s t a - affinePoint s t c =
      s * (((m : ℂ) + 1) * w - (m : ℂ) * a - c) := by
  unfold affinePoint
  ring

/-- The Gershgorin inequality is invariant under similarities. -/
theorem gershgorin_affine_iff {m : ℕ} (a : ℂ) (y : Fin m → ℂ)
    (c s t : ℂ) (hs : s ≠ 0) :
    GershgorinAt (affinePoint s t a)
      (fun i => affinePoint s t (y i)) (affinePoint s t c) ↔
      GershgorinAt a y c := by
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  constructor
  · rintro ⟨v, hv, hb⟩
    let w : ℂ := (v - t) / s
    have hw : affinePoint s t w = v := by
      dsimp [affinePoint, w]
      field_simp [hs] <;> ring
    rw [← hw] at hv hb
    refine ⟨w, (critical_affine_iff a y s t w hs).mp hv, ?_⟩
    rw [gc_expression_affine, norm_mul, otherBudget_affine] at hb
    apply le_of_not_gt
    intro hbad
    exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_left hbad hspos)
  · rintro ⟨w, hw, hb⟩
    refine ⟨affinePoint s t w,
      (critical_affine_iff a y s t w hs).mpr hw, ?_⟩
    rw [gc_expression_affine, norm_mul, otherBudget_affine]
    exact mul_le_mul_of_nonneg_left hb hspos.le

/-- The budget is always nonnegative. -/
theorem otherBudget_nonneg_step6 {m : ℕ} (y : Fin m → ℂ) (c : ℂ) :
    0 ≤ otherBudget y c := by
  unfold otherBudget
  exact Finset.sum_nonneg (fun i _ => norm_nonneg _)

/-- A zero budget means every other root coincides with the centre. -/
theorem otherBudget_zero_roots {m : ℕ} (y : Fin m → ℂ) (c : ℂ)
    (hb : otherBudget y c = 0) : ∀ i, y i = c := by
  intro i
  have hi : ‖y i - c‖ ≤ otherBudget y c := by
    unfold otherBudget
    exact Finset.single_le_sum (fun j _ => norm_nonneg (y j - c))
      (Finset.mem_univ i)
  rw [hb] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hi (norm_nonneg _)))

/-- The degree viewed as a complex number is nonzero. -/
theorem degree_complex_ne_zero (m : ℕ) : (m : ℂ) + 1 ≠ 0 := by
  intro h
  have hh := degree_norm m (1 : ℂ)
  rw [h, zero_mul, norm_zero, norm_one, mul_one] at hh
  have hp : 0 < (m : ℝ) + 1 := by positivity
  linarith

/-- When all non-target roots coincide, the exact disc centre is critical. -/
theorem gc_zero_budget {m : ℕ} (hm : 0 < m) (a : ℂ)
    (y : Fin m → ℂ) (c : ℂ) (hb : otherBudget y c = 0) :
    GershgorinAt a y c := by
  have hy := otherBudget_zero_roots y c hb
  let w : ℂ := ((m : ℂ) * a + c) / ((m : ℂ) + 1)
  have hn := degree_complex_ne_zero m
  have hdisp : ((m : ℂ) + 1) * w - (m : ℂ) * a - c = 0 := by
    dsimp [w]
    field_simp [hn] <;> ring
  have hlin : (w - c) + (w - a) * (m : ℂ) = 0 := by
    linear_combination hdisp
  have hm' : m - 1 + 1 = m := by omega
  have hpow : (w - c) ^ m = (w - c) ^ (m - 1) * (w - c) := by
    rw [← pow_succ, hm']
  have hp : targetPolynomial a y = (X - C a) * (X - C c) ^ m := by
    unfold targetPolynomial
    simp [hy, Finset.prod_const]
  have hw : Critical a y w := by
    unfold Critical
    rw [hp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
      Polynomial.derivative_X_sub_C_pow]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, one_mul]
    rw [hpow]
    calc
      (w - c) ^ (m - 1) * (w - c) +
          (w - a) * ((m : ℂ) * (w - c) ^ (m - 1)) =
        ((w - c) + (w - a) * (m : ℂ)) * (w - c) ^ (m - 1) := by ring
      _ = 0 := by rw [hlin, zero_mul]
  exact ⟨w, hw, by rw [hdisp, norm_zero, hb]⟩

/-- A counterexample must have a strictly positive budget. -/
theorem gc_counterexample_budget_pos {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) (hbad : ¬ GershgorinAt a y c) :
    0 < otherBudget y c := by
  by_contra! h
  have hb : otherBudget y c = 0 :=
    le_antisymm h (otherBudget_nonneg_step6 y c)
  exact hbad (gc_zero_budget hm a y c hb)

/-- Select a rotation and dilation of prescribed positive modulus. -/
theorem exists_normalizing_scalar (d : ℂ) (R : ℝ) (hR : 0 < R) :
    ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ = R ∧
      s * d = ((R * ‖d‖ : ℝ) : ℂ) := by
  by_cases hd : d = 0
  · subst d
    have hs : ‖(R : ℂ)‖ = R := Complex.norm_of_nonneg hR.le
    refine ⟨(R : ℂ), ?_, hs, by simp⟩
    intro hz
    rw [hz, norm_zero] at hs
    linarith
  · have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let s : ℂ := ((R * ‖d‖ : ℝ) : ℂ) / d
    have hs : ‖s‖ = R := by
      dsimp [s]
      rw [Complex.norm_div, Complex.norm_of_nonneg (mul_nonneg hR.le hdpos.le)]
      field_simp [ne_of_gt hdpos]
    have hne : s ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hs
      linarith
    refine ⟨s, hne, hs, ?_⟩
    dsimp [s]
    exact div_mul_cancel₀ _ hd

/-- The normalized disc centre when the reference centre is zero. -/
def gcCentre (m : ℕ) (a : ℂ) : ℂ :=
  (m : ℂ) * a / ((m : ℂ) + 1)

theorem gc_expression_centre (m : ℕ) (a w : ℂ) :
    ((m : ℂ) + 1) * w - (m : ℂ) * a - 0 =
      ((m : ℂ) + 1) * (w - gcCentre m a) := by
  unfold gcCentre
  field_simp [degree_complex_ne_zero m] <;> ring

/-- Strict normalized exclusion, assuming the normalized budget. -/
theorem normalized_exclusion {m : ℕ} (a : ℂ) (y : Fin m → ℂ)
    (hb : otherBudget y 0 = (m : ℝ) + 1)
    (hbad : ¬ GershgorinAt a y 0) :
    ∀ w : ℂ, Critical a y w → 1 < ‖gcCentre m a - w‖ := by
  intro w hw
  have hstrict := (not_gershgorinAt_iff a y 0).mp hbad w hw
  rw [hb, gc_expression_centre, degree_norm, norm_sub_rev w (gcCentre m a)] at hstrict
  by_contra! hle
  have hp : 0 ≤ (m : ℝ) + 1 := by positivity
  have hh := mul_le_mul_of_nonneg_left hle hp
  rw [mul_one] at hh
  exact (not_lt_of_ge hh) hstrict

/-- A normalized Gershgorin counterexample, without the maximizing-centre condition. -/
def NormalizedGCCounterexample (m : ℕ) : Prop :=
  ∃ (a : ℝ) (y : Fin m → ℂ), 0 ≤ a ∧
    otherBudget y 0 = (m : ℝ) + 1 ∧
    ∀ w : ℂ, Critical (a : ℂ) y w → 1 < ‖gcCentre m (a : ℂ) - w‖

/-- Every counterexample admits the geometric normalization of section 5.1. -/
theorem normalize_gc_counterexample {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) (hbad : ¬ GershgorinAt a y c) :
    NormalizedGCCounterexample m := by
  have hb := gc_counterexample_budget_pos hm a y c hbad
  let R : ℝ := ((m : ℝ) + 1) / otherBudget y c
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos (by positivity) hb
  obtain ⟨s, hs, hsnorm, hsreal⟩ := exists_normalizing_scalar (a - c) R hR
  let t : ℂ := -(s * c)
  let A : ℝ := R * ‖a - c‖
  let Y : Fin m → ℂ := fun i => affinePoint s t (y i)
  have hc0 : affinePoint s t c = 0 := by
    simp [affinePoint, t]
  have ha : affinePoint s t a = (A : ℂ) := by
    calc
      affinePoint s t a = s * (a - c) := by
        dsimp [affinePoint, t]
        ring
      _ = (A : ℂ) := hsreal
  have hB : otherBudget Y 0 = (m : ℝ) + 1 := by
    calc
      otherBudget Y 0 = otherBudget Y (affinePoint s t c) := by rw [hc0]
      _ = ‖s‖ * otherBudget y c := otherBudget_affine y c s t
      _ = (m : ℝ) + 1 := by
        rw [hsnorm]
        dsimp [R]
        exact div_mul_cancel₀ _ (ne_of_gt hb)
  have hbad' : ¬ GershgorinAt (A : ℂ) Y 0 := by
    intro h
    apply hbad
    apply (gershgorin_affine_iff a y c s t hs).mp
    rw [ha, hc0]
    exact h
  exact ⟨A, Y, mul_nonneg hR.le (norm_nonneg _), hB,
    normalized_exclusion (A : ℂ) Y hB hbad'⟩

/-- A normalized counterexample violates the original degree statement. -/
theorem normalized_counterexample_not_gcDegree {m : ℕ}
    (h : NormalizedGCCounterexample m) : ¬ GCdegree m := by
  rintro hg
  obtain ⟨a, y, _, hb, hex⟩ := h
  obtain ⟨w, hw, hbound⟩ := hg (a : ℂ) y 0
  rw [hb, gc_expression_centre, degree_norm,
    norm_sub_rev w (gcCentre m (a : ℂ))] at hbound
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hh := mul_lt_mul_of_pos_left (hex w hw) hp
  rw [mul_one] at hh
  exact (not_lt_of_ge hbound) hh

/-- Equivalence of the unrestricted and normalized counterexample problems. -/
theorem not_gcDegree_iff_normalized {m : ℕ} (hm : 0 < m) :
    ¬ GCdegree m ↔ NormalizedGCCounterexample m := by
  classical
  constructor
  · intro hbad
    by_contra hnorm
    apply hbad
    intro a y c
    by_contra hlocal
    exact hnorm (normalize_gc_counterexample hm a y c hlocal)
  · exact normalized_counterexample_not_gcDegree

end
end Borcea

#print axioms Borcea.affine_difference
#print axioms Borcea.affine_factor_comp
#print axioms Borcea.target_comp_affine
#print axioms Borcea.affine_derivative
#print axioms Borcea.affine_eval
#print axioms Borcea.critical_affine_iff
#print axioms Borcea.otherBudget_affine
#print axioms Borcea.gc_expression_affine
#print axioms Borcea.gershgorin_affine_iff
#print axioms Borcea.otherBudget_nonneg_step6
#print axioms Borcea.otherBudget_zero_roots
#print axioms Borcea.degree_complex_ne_zero
#print axioms Borcea.gc_zero_budget
#print axioms Borcea.gc_counterexample_budget_pos
#print axioms Borcea.exists_normalizing_scalar
#print axioms Borcea.gc_expression_centre
#print axioms Borcea.normalized_exclusion
#print axioms Borcea.normalize_gc_counterexample
#print axioms Borcea.normalized_counterexample_not_gcDegree
#print axioms Borcea.not_gcDegree_iff_normalized
