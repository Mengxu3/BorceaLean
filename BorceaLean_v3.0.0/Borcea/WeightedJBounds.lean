import Borcea.WeightedLog
import Borcea.SevenLog

/-! The factor 1/(a-x) on [0,y] is between 1/a and 1/(a-y).
This bounds the weighted disk by the two elementary logarithms already
used in the first disk. The same recurrence bounds all required moments. -/
namespace Borcea.Seven.Weighted
open MeasureTheory Set Real

variable {a y : ℝ}

/-- Multiply by a and write a as (a-x)+x. This also gives a J₁ = R + J₂. -/
theorem recurrence (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) (k : ℕ) :
    a*weightedJ k a y = (∫ x in (0:ℝ)..y, x^k/(1-x^2)) + weightedJ (k+1) a y := by
  rw [← sub_eq_iff_eq_add,weightedJ,weightedJ,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((weightedJ_integrable ha hy hy' k).const_mul _)
      (weightedJ_integrable ha hy hy' (k+1))]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hy]
  intro x hx
  have h : 0 < a-x := sub_pos.mpr (hx.2.trans_lt (hy'.trans ha))
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  simp only [pow_succ x k]
  field_simp

private theorem sandwich (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) (k : ℕ) :
    (a-y)*weightedJ k a y ≤ (∫ x in (0:ℝ)..y, x^k/(1-x^2)) ∧
    (∫ x in (0:ℝ)..y, x^k/(1-x^2)) ≤ a*weightedJ k a y := by
  have h : weightedJ (k+1) a y ≤ y*weightedJ k a y := by
    unfold weightedJ
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hy (weightedJ_integrable ha hy hy' (k+1))
      ((weightedJ_integrable ha hy hy' k).const_mul _)
    intro x hx
    rw [pow_succ,mul_comm (x^k),mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hx.2
      (div_nonneg (pow_nonneg hx.1 k) (weightedJ_pos_denom ha hy' hx).le)
  rw [sub_mul,recurrence ha hy hy']
  exact ⟨sub_le_iff_le_add.mpr (add_le_add le_rfl h),le_add_of_nonneg_right
    (weightedJ_nonneg ha hy hy' _)⟩

theorem moment_zero (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) :
    a*weightedJ 0 a y = log ((1+y)/(1-y))/2+weightedJ 1 a y := by
  simpa only [pow_zero,(scalar_integrals hy hy').1] using recurrence ha hy hy' 0

theorem moment_one (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) :
    y^2/2 ≤ a*weightedJ 1 a y ∧
    (a-y)*weightedJ 1 a y ≤ -log (1-y^2)/2 := by
  have h := sandwich ha hy hy' 1
  simp only [pow_one,(scalar_integrals hy hy').2] at h
  have hl := log_le_sub_one_of_pos (show 0 < 1-y^2 by nlinarith)
  exact ⟨le_trans (by linarith only [hl]) h.2,h.1⟩

theorem moment_two (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) :
    (a-y)*weightedJ 2 a y ≤ log ((1+y)/(1-y))/2-y ∧
    log ((1+y)/(1-y))/2-y ≤ a*weightedJ 2 a y := by
  have h := sandwich ha hy hy' 2
  have hf : IntervalIntegrable (fun x : ℝ => 1/(1-x^2)) volume 0 y :=
    (ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => by
      have hz : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
      exact hz.ne')).intervalIntegrable_of_Icc hy
  have he : log ((1+y)/(1-y))/2-y = ∫ x in (0:ℝ)..y, x^2/(1-x^2) := by
    rw [← (scalar_integrals hy hy').1]
    conv_lhs => rhs; rw [show y = ∫ _ in (0:ℝ)..y, (1:ℝ) by simp]
    rw [← intervalIntegral.integral_sub hf intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hy]
    intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    field_simp
    ring
  rwa [he]

end Borcea.Seven.Weighted
