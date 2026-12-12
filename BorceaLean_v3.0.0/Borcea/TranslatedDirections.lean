import Borcea.Remaining

/-! # Balancing radial directions at a geometric median

The first variation from Step 7 applied to the entire list of roots gives
a bound by the number of zeros at the median. Assigning a common vector
to these zeros realizes exact cancellation.
-/

namespace Borcea
noncomputable section

private theorem direction_bound {m : ℕ} (y : Fin m → ℂ)
    (hrel : ∀ z, otherBudget y 0 ≤ otherBudget y z) :
    ‖∑ i, unitDirection7 (y i)‖ ≤ zeroCount7 y := by
  let S : ℂ := ∑ i, unitDirection7 (y i)
  change ‖S‖ ≤ zeroCount7 y
  by_contra! hbad
  have hzero := zeroCount_nonneg7 y
  have hs : S ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hbad
    linarith
  let u := unitDirection7 S
  have hu : ‖u‖ = 1 := unitDirection_norm7 hs
  have hd : dot7 S u = ‖S‖ := dot_direction_self7 hs
  let E := directionError7 y
  have hE : 0 ≤ E := directionError_nonneg7 y
  let gap : ℝ := ‖S‖ - (zeroCount7 y)
  have hg : 0 < gap := by dsimp [gap]; linarith
  let t : ℝ := gap / (2 * (E + 1))
  have ht : 0 < t := by dsimp [t]; exact div_pos hg (by linarith)
  have hupper := budget_direction_upper7 y u hu t ht.le
  change otherBudget y ((t : ℂ) * u) ≤ otherBudget y 0 - t * dot7 S u +
    t * zeroCount7 y + t ^ 2 * E at hupper
  rw [hd] at hupper
  have hlower := hrel ((t : ℂ) * u)
  have hcontra : t * gap ≤ t ^ 2 * E := by
    dsimp [gap]
    nlinarith
  have htgap : t * (2 * (E + 1)) = gap := by
    dsimp [t]
    exact div_mul_cancel₀ _ (by linarith)
  have hstrict : t ^ 2 * E < t * gap := by
    have hp := mul_pos ht ht
    have hp2 := mul_nonneg (sq_nonneg t) hE
    have hmul : t * (t * (2 * (E + 1))) = t * gap := by rw [htgap]
    nlinarith [hmul]
  exact (not_lt_of_ge hcontra) hstrict


private theorem directions {m : ℕ} (y : Fin m → ℂ)
    (hrel : ∀ z, otherBudget y 0 ≤ otherBudget y z) :
    ∃ v : Fin m → ℂ, (∀ i, y i ≠ 0 → v i = unitDirection7 (y i)) ∧
      (∀ i, ‖v i‖ ≤ 1) ∧ ∑ i, v i = 0 := by
  classical
  let S : ℂ := ∑ i, unitDirection7 (y i)
  have hbound : ‖S‖ ≤ zeroCount7 y := direction_bound y hrel
  by_cases hS : S = 0
  · refine ⟨fun i => unitDirection7 (y i), fun i _ => rfl, ?_, hS⟩
    intro i
    by_cases hi : y i = 0
    · simp [hi, unitDirection_zero7]
    · rw [unitDirection_norm7 hi]
  have hl : 0 < zeroCount7 y := (norm_pos_iff.mpr hS).trans_le hbound
  let u := S / (zeroCount7 y : ℂ)
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_div, Complex.norm_of_nonneg hl.le, div_le_iff₀ hl, one_mul]
    exact hbound
  let v : Fin m → ℂ := fun i =>
    if y i = 0 then -u else unitDirection7 (y i)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i hi
    simp [v, hi]
  · intro i
    by_cases hi : y i = 0
    · simpa only [v, if_pos hi, norm_neg] using hu
    · simp [v, hi, unitDirection_norm7 hi]
  · have hv (i : Fin m) : v i = unitDirection7 (y i) -
        (((if y i = 0 then 1 else 0 : ℝ) : ℂ) * u) := by
      by_cases hi : y i = 0 <;> simp [v, hi, unitDirection_zero7]
    simp_rw [hv]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
    change S - (zeroCount7 y : ℂ) * (S / (zeroCount7 y : ℂ)) = 0
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hl.ne'), sub_self]

theorem Residual.directions {m : ℕ} (r : Residual m) :
    ∃ v : Fin m → ℂ, (∀ i, r.y i ≠ 0 → v i = unitDirection7 (r.y i)) ∧
      (∀ i, ‖v i‖ ≤ 1) ∧ ∑ i, v i = -1 := by
  have he (z : ℂ) : otherBudget (allRoots8 r.a r.y) z = totalBudget r.a r.y z := by
    simp only [otherBudget, totalBudget, Fin.sum_univ_succ, allRoots8_zero, allRoots8_succ]
  obtain ⟨v,hv,hb,hs⟩ := Borcea.directions (allRoots8 r.a r.y)
    (fun z => by rw [he, he]; exact r.median z)
  refine ⟨fun i => v i.succ, fun i hi => ?_, fun i => hb _, ?_⟩
  · simpa only [allRoots8_succ] using hv i.succ (by simpa only [allRoots8_succ] using hi)
  · have hn : (r.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.pos.ne'
    have hzero : v 0 = 1 := by
      rw [hv 0 (by rwa [allRoots8_zero]), allRoots8_zero, unitDirection7,
        Complex.norm_of_nonneg r.pos.le, div_self hn]
    rw [Fin.sum_univ_succ, hzero] at hs
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hs)

end
end Borcea
