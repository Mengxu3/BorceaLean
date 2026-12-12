import Borcea.OuterDisk

/-! The exterior reduction for a closed exclusion. The boundary estimate
in the disk argument is strict whenever some other zero is nonzero. -/
namespace Borcea

/-- A normalized configuration with no critical point in the open unit
disk about the selected zero lies in the outer range used by the finite
and unbounded estimates, unless all the other zeros are at the origin. -/
theorem outer_bound_of_closed {m : ℕ} {a : ℝ} {y : Fin m → ℂ}
    (ha : 0 < a) (hb : totalBudget (a:ℂ) y 0 = (m:ℝ)+1)
    (hy : ∃ i, y i ≠ 0)
    (hd : ∀ z, Critical (a:ℂ) y z → 1 ≤ ‖z-(a:ℂ)‖) :
    2*a ≤ (m:ℝ)+3 := by
  by_contra! hout
  have hsum : a + ∑ i, ‖y i‖ = (m:ℝ)+1 := by
    simpa only [totalBudget,otherBudget,sub_zero,Complex.norm_of_nonneg ha.le] using hb
  have ha' : 1 < a := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) : 1 < ‖(a:ℂ)-w-y i‖ := by
    have hi : ‖y i‖ ≤ ∑ j, ‖y j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)
    have hw' := norm_sub_norm_le (a:ℂ) w
    rw [Complex.norm_of_nonneg ha.le] at hw'
    linarith only [hout,hsum,hw,hi,hw',norm_sub_norm_le ((a:ℂ)-w) (y i)]
  have hne (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) : (a:ℂ)-w-y i ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans (hl w hw i))
  let S (w : ℂ) := ∑ i, y i / ((a:ℂ)-w-y i)
  let F (w : ℂ) := (a:ℂ)-w*S w
  have hf (w : ℂ) (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ F w := by
    have hs : DifferentiableAt ℂ S w := by
      apply DifferentiableAt.fun_sum
      intro i _
      exact (differentiableAt_const _).div
        (((differentiableAt_const _).sub differentiableAt_fun_id).sub_const (y i)) (hne w hw i)
    exact (differentiableAt_const _).sub (differentiableAt_fun_id.mul hs)
  have hbd (w : ℂ) (hw : ‖w‖ = 1) : ‖F w‖ < (m:ℝ)+1 := by
    refine (norm_sub_le (a:ℂ) (w*S w)).trans_lt ?_
    rw [Complex.norm_of_nonneg ha.le,norm_mul,hw,one_mul,← hsum]
    apply add_lt_add_left
    refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum ?_ ?_)
    · intro i _
      rw [norm_div]
      exact div_le_self (norm_nonneg _) (hl w hw.le i).le
    · obtain ⟨i,hi⟩ := hy
      refine ⟨i,Finset.mem_univ i,?_⟩
      rw [norm_div]
      exact div_lt_self (norm_pos_iff.mpr hi) (hl w hw.le i)
  obtain ⟨w,hw,he⟩ := disk_zero_of_boundary hf hbd
  have hn : (a:ℂ)-w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    rw [← h,Complex.norm_of_nonneg ha.le] at hw
    exact ha'.not_ge hw
  have hcrit := critical_from_disk_zero (a:ℂ) w y (hne w hw) hn he
  have hw' : 1 ≤ ‖w‖ := by simpa using hd _ hcrit
  have hw1 := le_antisymm hw hw'
  have h := hbd w hw1
  rw [he,norm_mul,hw1,mul_one,Complex.norm_of_nonneg (by positivity)] at h
  exact lt_irrefl _ h

end Borcea
