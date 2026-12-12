import Borcea.Step5

/-!
# Strict distance bounds near the reference centre

Here `m` counts the other roots, so the degree is `m + 1`.
The quantity `totalBudget a y c` is the sum of the distances, before division
by the degree. The centre need not be a geometric median. The argument applies
to any centre at which the stated bound on the selected root holds.
-/

namespace Borcea

noncomputable section

/-- A strict version of the arithmetic-mean comparison. The parameter `s`
bounds the extra cost of moving the centre to the selected root. -/
theorem strict_borcea_of_budget_slack {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) (s : ℝ)
    (ht : 0 < totalBudget a y c)
    (hs : (m : ℝ) + 1 + s < (m : ℝ) * degreeRoot m)
    (hnear : ((m : ℝ) - 1) * (((m : ℝ) + 1) * ‖a - c‖) ≤
      s * totalBudget a y c) :
    ∃ w : ℂ, Critical a y w ∧ ((m : ℝ) + 1) * ‖w - a‖ < totalBudget a y c := by
  obtain ⟨w, hw, hb⟩ := critical_centre_bound hm a y c
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨w, hw, ?_⟩
  have hpos := mul_pos hmR (degreeRoot_pos m)
  apply lt_of_mul_lt_mul_left _ hpos.le
  calc
    ((m : ℝ) * degreeRoot m) * (((m : ℝ) + 1) * ‖w - a‖)
        = ((m : ℝ) + 1) * (((m : ℝ) * degreeRoot m) * ‖a - w‖) := by
            rw [norm_sub_rev w a]
            ring
    _ ≤ ((m : ℝ) + 1) * ((m : ℝ) * ‖a - c‖ + otherBudget y c) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((m : ℝ) + 1) * totalBudget a y c +
        ((m : ℝ) - 1) * (((m : ℝ) + 1) * ‖a - c‖) := by
          unfold totalBudget
          ring
    _ ≤ ((m : ℝ) + 1) * totalBudget a y c + s * totalBudget a y c :=
          add_le_add le_rfl hnear
    _ = ((m : ℝ) + 1 + s) * totalBudget a y c := by ring
    _ < ((m : ℝ) * degreeRoot m) * totalBudget a y c :=
          mul_lt_mul_of_pos_right hs ht

/-- A scalar logarithmic lower bound on the available slack, strict in all
positive dimensions. -/
theorem log_slack_lt_degreeRoot {m : ℕ} (hm : 0 < m) :
    (m : ℝ) + 1 + (Real.log ((m : ℝ) + 1) - 1) < (m : ℝ) * degreeRoot m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hne : degreeRoot m ≠ 1 := by
    intro he
    have h := degree_le_mul_degreeRoot hm
    rw [he, mul_one] at h
    linarith
  have hlog := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (degreeRoot_pos m) hne) hmR
  rw [← Real.log_pow, degreeRoot_pow hm] at hlog
  linarith

/-- The explicit logarithmic neighbourhood has positive radius in degree
at least three. We use `(6/5)^6 ≤ 3` and the tangent inequality for log. -/
theorem log_slack_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.log ((m : ℝ) + 1) - 1 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := Real.log_lt_sub_one_of_pos
    (show 0 < ((6 / 5 : ℝ)⁻¹) by norm_num)
    (show ((6 / 5 : ℝ)⁻¹) ≠ 1 by norm_num)
  rw [Real.log_inv, show ((6 / 5 : ℝ)⁻¹) = 5 / 6 by norm_num] at h
  have hp : (6 / 5 : ℝ) ^ 6 ≤ (m : ℝ) + 1 :=
    (show (6 / 5 : ℝ) ^ 6 ≤ 3 by norm_num).trans (by linarith)
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, show ((6 : ℕ) : ℝ) = 6 by norm_num] at hlog
  linarith only [h, hlog]

/-- Strict first-variance inequality when the distance from the selected
root to the centre, divided by the mean radius, is at most
`(log n - 1)/(n - 2)`, written without denominators. -/
theorem strict_borcea_of_log_radius {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (ht : 0 < totalBudget a y c)
    (hnear : ((m : ℝ) - 1) * (((m : ℝ) + 1) * ‖a - c‖) ≤
      (Real.log ((m : ℝ) + 1) - 1) * totalBudget a y c) :
    ∃ w : ℂ, Critical a y w ∧ ((m : ℝ) + 1) * ‖w - a‖ < totalBudget a y c :=
  strict_borcea_of_budget_slack hm a y c _ ht (log_slack_lt_degreeRoot hm) hnear

/-- The weak inequality includes the zero-budget case. -/
theorem borcea_of_log_radius {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (hnear : ((m : ℝ) - 1) * (((m : ℝ) + 1) * ‖a - c‖) ≤
      (Real.log ((m : ℝ) + 1) - 1) * totalBudget a y c) :
    BorceaAt a y c := by
  by_cases he : a = c
  · subst c
    exact borcea_at_target_centre hm a y
  have ht : 0 < totalBudget a y c :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr he))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨w, hw, hb⟩ := strict_borcea_of_log_radius hm a y c ht hnear
  exact ⟨w, hw, hb.le⟩

/-- In particular the reference centre cannot be an equality selection
in degree at least three and positive variance. -/
theorem strict_borcea_at_target_centre {m : ℕ} (hm : 2 ≤ m)
    (a : ℂ) (y : Fin m → ℂ) (ht : 0 < totalBudget a y a) :
    ∃ w : ℂ, Critical a y w ∧ ((m : ℝ) + 1) * ‖w - a‖ < totalBudget a y a := by
  apply strict_borcea_of_log_radius (by omega) a y a ht
  rw [sub_self, norm_zero, mul_zero, mul_zero]
  exact (mul_pos (log_slack_pos hm) ht).le

/-- An exact test involving natural powers only. This is the unnormalised
version of the product test at the beginning of the proof. -/
theorem strict_borcea_of_radius_power {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) (r : ℝ)
    (ht : 0 < totalBudget a y c)
    (hnear : ((m : ℝ) + 1) * ‖a - c‖ ≤ r * totalBudget a y c)
    (hpow : ((m : ℝ) + 1 + ((m : ℝ) - 1) * r) ^ m <
      (m : ℝ) ^ m * ((m : ℝ) + 1)) :
    ∃ w : ℂ, Critical a y w ∧ ((m : ℝ) + 1) * ‖w - a‖ < totalBudget a y c := by
  apply strict_borcea_of_budget_slack hm a y c (((m : ℝ) - 1) * r) ht
  · by_contra! hn
    have hp := pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg m) (degreeRoot_pos m).le) hn m
    rw [mul_pow, degreeRoot_pow hm] at hp
    exact (not_lt_of_ge hp) hpow
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [mul_assoc ((m : ℝ) - 1) r]
    exact mul_le_mul_of_nonneg_left hnear (sub_nonneg.mpr hmR)

/-- The inner endpoint of the projected-integral calculation in degrees
seven through fifteen, certified by exact rational arithmetic. -/
theorem strict_borcea_of_radius_7_to_15 {m : ℕ} (hl : 6 ≤ m) (hu : m ≤ 14)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (ht : 0 < totalBudget a y c)
    (hnear : ((m : ℝ) + 1) * ‖a - c‖ ≤ (7 / 50 : ℝ) * totalBudget a y c) :
    ∃ w : ℂ, Critical a y w ∧ ((m : ℝ) + 1) * ‖w - a‖ < totalBudget a y c := by
  apply strict_borcea_of_radius_power (by omega) a y c _ ht hnear
  interval_cases m <;> norm_num

/-- The inner endpoint of the projected-integral calculation in degrees
sixteen through thirty-one. -/
theorem strict_borcea_of_radius_16_to_31 {m : ℕ} (hl : 15 ≤ m) (hu : m ≤ 30)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (ht : 0 < totalBudget a y c)
    (hnear : ((m : ℝ) + 1) * ‖a - c‖ ≤ (1 / 100 : ℝ) * totalBudget a y c) :
    ∃ w : ℂ, Critical a y w ∧ ((m : ℝ) + 1) * ‖w - a‖ < totalBudget a y c := by
  apply strict_borcea_of_radius_power (by omega) a y c _ ht hnear
  interval_cases m <;> norm_num

/-- Exact exclusion bound before rescaling. Even equality at the prescribed
radius is allowed in the hypothesis. -/
theorem closed_exclusion_power_bound {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hex : ∀ w : ℂ, Critical a y w → R ≤ ‖w - a‖) :
    ((m : ℝ) + 1) * R ^ m ≤
      ((totalBudget a y c + ((m : ℝ) - 1) * ‖a - c‖) / (m : ℝ)) ^ m := by
  obtain ⟨w, hw, hp⟩ := unconditional_product_bound hm a y
  have hd : R ≤ ‖a - w‖ := by
    rw [norm_sub_rev a w]
    exact hex w hw
  have hsum : (∑ i, ‖a - y i‖) ≤
      totalBudget a y c + ((m : ℝ) - 1) * ‖a - c‖ := by
    refine (target_distance_sum_le a y c).trans_eq ?_
    unfold totalBudget
    ring
  calc
    ((m : ℝ) + 1) * R ^ m ≤ ((m : ℝ) + 1) * ‖a - w‖ ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hd m) (by positivity)
    _ ≤ ∏ i, ‖a - y i‖ := hp
    _ ≤ ((∑ i, ‖a - y i‖) / (m : ℝ)) ^ m :=
      amgm_fin_pow hm (fun i => ‖a - y i‖) (fun i => norm_nonneg _)
    _ ≤ _ := by
      have hn : 0 ≤ (∑ i, ‖a - y i‖) / (m : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg m)
      exact pow_le_pow_left₀ hn (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg m)) m

/-- In the mean-radius-one normalization, a closed exclusion places the
target strictly beyond the starting point of the finite projection check. -/
theorem projected_lower_radius {m : ℕ} (hl : 6 ≤ m) (hu : m ≤ 30)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (ht : totalBudget a y c = (m : ℝ) + 1)
    (hex : ∀ w : ℂ, Critical a y w → 1 ≤ ‖w - a‖) :
    (if m ≤ 14 then (7 / 50 : ℝ) else 1 / 100) < ‖a - c‖ := by
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have hbudget : 0 < totalBudget a y c := ht.symm ▸ hpos
  by_contra! hle
  have near : ∀ r : ℝ, ‖a - c‖ ≤ r →
      ((m : ℝ) + 1) * ‖a - c‖ ≤ r * totalBudget a y c := by
    intro r hr
    rw [ht, mul_comm r]
    exact mul_le_mul_of_nonneg_left hr hpos.le
  have hwit : ∃ w : ℂ, Critical a y w ∧
      ((m : ℝ) + 1) * ‖w - a‖ < totalBudget a y c := by
    by_cases hm : m ≤ 14
    · rw [if_pos hm] at hle
      exact strict_borcea_of_radius_7_to_15 hl hm a y c hbudget (near _ hle)
    · rw [if_neg hm] at hle
      exact strict_borcea_of_radius_16_to_31 (by omega) hu a y c hbudget (near _ hle)
  obtain ⟨w, hw, hlt⟩ := hwit
  have hge := mul_le_mul_of_nonneg_left (hex w hw) hpos.le
  rw [mul_one] at hge
  rw [ht] at hlt
  exact (not_lt_of_ge hge) hlt

end
end Borcea
