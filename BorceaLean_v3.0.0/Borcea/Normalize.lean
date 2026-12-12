import Borcea.Step7

/-!
# Geometric normalization for the first variance

The median minimizes the sum over all roots, including the distinguished
root. A failed bound survives replacing the centre by a median. A similarity
then makes the first variance one, sends the median to zero, and puts the
distinguished root on the positive real axis.
-/

namespace Borcea

noncomputable section

/-- A closed ball about the distinguished root suffices for minimization. -/
theorem geometricMedian_exists {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    ∃ c : ℂ, IsGeometricMedian a y c := by
  let R := totalBudget a y a
  have hR : 0 ≤ R :=
    add_nonneg (norm_nonneg _) (otherBudget_nonneg_step6 y a)
  have ha : a ∈ Metric.closedBall a R := by
    simpa [Metric.mem_closedBall] using hR
  have hcont : Continuous (totalBudget a y) := by
    unfold totalBudget
    exact (show Continuous (fun c : ℂ => ‖a - c‖) by fun_prop).add
      (otherBudget_continuous7 y)
  obtain ⟨c, _, hmin⟩ := (isCompact_closedBall a R).exists_isMinOn
    ⟨a, ha⟩ hcont.continuousOn
  refine ⟨c, ?_⟩
  intro b
  by_cases hb : b ∈ Metric.closedBall a R
  · exact hmin hb
  · have hfar : R < ‖a - b‖ := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hb
      exact lt_of_not_ge hb
    exact (hmin ha).trans (hfar.le.trans
      (le_add_of_nonneg_right (otherBudget_nonneg_step6 y b)))

/-- The all-root median also gives the relaxed bound after removing one root. -/
theorem IsGeometricMedian.relaxed {m : ℕ} {a : ℂ} {y : Fin m → ℂ} {c : ℂ}
    (hc : IsGeometricMedian a y c) : RelaxedCentre7 y c := by
  intro b
  have h := hc b
  unfold totalBudget at h
  linarith only [h, norm_sub_centre_le7 a b c]

/-- Covariance of the total distance sum, with all multiplicities. -/
theorem totalBudget_affine {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (c s t : ℂ) :
    totalBudget (affinePoint s t a) (fun i => affinePoint s t (y i))
      (affinePoint s t c) = ‖s‖ * totalBudget a y c := by
  rw [totalBudget, affine_difference, norm_mul, otherBudget_affine, totalBudget, mul_add]

private theorem affinePoint_surjective (s t : ℂ) (hs : s ≠ 0) :
    Function.Surjective (affinePoint s t) := by
  intro v
  refine ⟨(v - t) / s, ?_⟩
  unfold affinePoint
  rw [mul_div_cancel₀ _ hs]
  ring

/-- A nonconstant similarity takes an all-root median to an all-root median. -/
theorem IsGeometricMedian.affine {m : ℕ} {a : ℂ} {y : Fin m → ℂ} {c : ℂ}
    (hc : IsGeometricMedian a y c) (s t : ℂ) (hs : s ≠ 0) :
    IsGeometricMedian (affinePoint s t a) (fun i => affinePoint s t (y i))
      (affinePoint s t c) := by
  intro v
  obtain ⟨b, rfl⟩ := affinePoint_surjective s t hs v
  rw [totalBudget_affine, totalBudget_affine]
  exact mul_le_mul_of_nonneg_left (hc b) (norm_nonneg _)

/-- The all-centres Borcea bound is invariant under similarities. -/
theorem borcea_affine_iff {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (c s t : ℂ)
    (hs : s ≠ 0) :
    BorceaAt (affinePoint s t a) (fun i => affinePoint s t (y i))
      (affinePoint s t c) ↔ BorceaAt a y c := by
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  constructor
  · rintro ⟨v, hv, hvb⟩
    obtain ⟨w, rfl⟩ := affinePoint_surjective s t hs v
    refine ⟨w, (critical_affine_iff a y s t w hs).mp hv, ?_⟩
    rw [affine_difference, norm_mul, totalBudget_affine, mul_left_comm] at hvb
    exact (mul_le_mul_iff_right₀ hspos).mp hvb
  · rintro ⟨w, hw, hwb⟩
    refine ⟨affinePoint s t w, (critical_affine_iff a y s t w hs).mpr hw, ?_⟩
    rw [affine_difference, norm_mul, totalBudget_affine, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hwb hspos.le

/-- Normalize a failed labelled inequality, using a true geometric median. -/
theorem normalize_failure {m : ℕ} (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ)
    (c : ℂ) (hbad : ¬ BorceaAt a y c) :
    ∃ A : ℝ, ∃ Y : Fin m → ℂ, 0 < A ∧
      totalBudget (A : ℂ) Y 0 = (m : ℝ) + 1 ∧
      IsGeometricMedian (A : ℂ) Y 0 ∧ ¬ BorceaAt (A : ℂ) Y 0 := by
  obtain ⟨b, hb⟩ := geometricMedian_exists a y
  have hbadb : ¬ BorceaAt a y b := by
    rintro ⟨w, hw, hw'⟩
    exact hbad ⟨w, hw, hw'.trans (hb c)⟩
  have hab : 0 < ‖a - b‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [← sub_eq_zero.mp h] at hbadb
    exact hbadb (borcea_at_target_centre hm a y)
  have hpos : 0 < totalBudget a y b :=
    add_pos_of_pos_of_nonneg hab (otherBudget_nonneg_step6 y b)
  let R : ℝ := ((m : ℝ) + 1) / totalBudget a y b
  have hR : 0 < R := div_pos (by positivity) hpos
  obtain ⟨s, hs, hsnorm, hsreal⟩ := exists_normalizing_scalar (a - b) R hR
  let t := -(s * b)
  have hb0 : affinePoint s t b = 0 := by simp [affinePoint, t]
  have ha : affinePoint s t a = ((R * ‖a - b‖ : ℝ) : ℂ) := by
    rw [← hsreal]
    unfold affinePoint t
    ring
  have hbudget := totalBudget_affine a y b s t
  have hmedian := hb.affine s t hs
  have hfailure := mt (borcea_affine_iff a y b s t hs).mp hbadb
  rw [ha, hb0] at hbudget hmedian hfailure
  rw [hsnorm, show R * totalBudget a y b = (m : ℝ) + 1 from
    div_mul_cancel₀ _ hpos.ne'] at hbudget
  exact ⟨R * ‖a - b‖, fun i => affinePoint s t (y i), mul_pos hR hab,
    hbudget, hmedian, hfailure⟩

/-- The entire normalized budget cannot be spent on the selected root. -/
theorem normalized_failure_lt_degree {m : ℕ} (hm : 0 < m) {A : ℝ}
    {Y : Fin m → ℂ} (hbudget : totalBudget (A : ℂ) Y 0 = (m : ℝ) + 1)
    (hbad : ¬ BorceaAt (A : ℂ) Y 0) : A < (m : ℝ) + 1 := by
  have hp := gc_counterexample_budget_pos hm (A : ℂ) Y 0
    (fun h => hbad (gershgorinAt_implies_borceaAt h))
  rw [totalBudget, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hbudget
  linarith only [hp, hbudget, le_abs_self A]

/-- With unit first variance, failure means strict exclusion from the
closed unit disk centred at the distinguished root. -/
theorem normalized_failure_iff {m : ℕ} {a : ℂ} {y : Fin m → ℂ}
    (hbudget : totalBudget a y 0 = (m : ℝ) + 1) :
    ¬ BorceaAt a y 0 ↔ ∀ w : ℂ, Critical a y w → 1 < ‖w - a‖ := by
  have hn : 0 < (m : ℝ) + 1 := by positivity
  unfold BorceaAt
  rw [hbudget]
  push Not
  constructor
  · intro h w hw
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [mul_one]
    exact h w hw
  · intro h w hw
    simpa only [mul_one] using mul_lt_mul_of_pos_left (h w hw) hn

/-- A counterexample exists precisely when a normalized one exists. -/
theorem not_borceaDegree_iff_normalized {m : ℕ} (hm : 0 < m) :
    ¬ BorceaDegree m ↔ ∃ A : ℝ, ∃ Y : Fin m → ℂ, 0 < A ∧ A < (m : ℝ) + 1 ∧
      totalBudget (A : ℂ) Y 0 = (m : ℝ) + 1 ∧ IsGeometricMedian (A : ℂ) Y 0 ∧
      ∀ w : ℂ, Critical (A : ℂ) Y w → 1 < ‖w - (A : ℂ)‖ := by
  constructor
  · intro h
    unfold BorceaDegree at h
    push Not at h
    obtain ⟨a, y, c, hbad⟩ := h
    obtain ⟨A, Y, hA, hbudget, hmedian, hfailure⟩ := normalize_failure hm a y c hbad
    exact ⟨A, Y, hA, normalized_failure_lt_degree hm hbudget hfailure, hbudget,
      hmedian, (normalized_failure_iff hbudget).mp hfailure⟩
  · rintro ⟨A, Y, _, _, hbudget, _, hex⟩ h
    exact (normalized_failure_iff hbudget).mpr hex (h (A : ℂ) Y 0)

/-- To prove Borcea's inequality at this degree it suffices to find one
critical point in the closed unit disk for each normalized configuration. -/
theorem borceaDegree_iff_normalized {m : ℕ} (hm : 0 < m) :
    BorceaDegree m ↔
      ∀ (A : ℝ) (Y : Fin m → ℂ), 0 < A → A < (m : ℝ) + 1 →
        totalBudget (A : ℂ) Y 0 = (m : ℝ) + 1 → IsGeometricMedian (A : ℂ) Y 0 →
          ∃ w : ℂ, Critical (A : ℂ) Y w ∧ ‖w - (A : ℂ)‖ ≤ 1 := by
  constructor
  · intro h A Y _ _ hbudget _
    obtain ⟨w, hw, hdist⟩ := h (A : ℂ) Y 0
    refine ⟨w, hw, ?_⟩
    apply (mul_le_mul_iff_right₀ (show 0 < (m : ℝ) + 1 by positivity)).mp
    rw [mul_one]
    rw [hbudget] at hdist
    exact hdist
  · intro h
    by_contra hbad
    obtain ⟨A, Y, hA, hmax, hbudget, hmedian, hex⟩ :=
      (not_borceaDegree_iff_normalized hm).mp hbad
    obtain ⟨w, hw, hdist⟩ := h A Y hA hmax hbudget hmedian
    exact (not_lt_of_ge hdist) (hex w hw)

end
end Borcea
