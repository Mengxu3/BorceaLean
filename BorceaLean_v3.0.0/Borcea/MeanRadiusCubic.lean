import Borcea.MeanRadiusRec

/-!
# Radii in the tangent case

Small arguments reduce to the degree-six integral. For the outer
radius we interpolate between two parameter pairs. At the positive
endpoint the odd base case uses an arithmetic-geometric mean bound.
-/
open Set MeasureTheory Real
namespace Borcea
noncomputable section
variable {m : ℕ} {l a : ℝ}

theorem meanH_step (hm : 1 ≤ m) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hu : l+a ≤ 1/4) : meanH (m+1) l a ≤ meanH m l a := by
  unfold meanH
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul (mean_cont (m+1) l a)).intervalIntegrable _ _)
    ((continuous_const.mul (mean_cont m l a)).intervalIntegrable _ _) ?_
  intro v hv
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 ≤ l+a*v^2 := by positivity
  have h : l+a*v^2 ≤ 1/4 := by
    apply le_trans _ hu
    exact add_le_add le_rfl (mul_le_of_le_one_right ha (pow_le_one₀ hv.1 hv.2))
  have hq : √(l+a*v^2) ≤ 1/2 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  push_cast
  rw [show ((m:ℝ)+1)/2 = (m:ℝ)/2+1/2 by ring,
    Real.rpow_add_of_nonneg hp (by positivity) (by positivity), ← Real.sqrt_eq_rpow, mul_left_comm]
  have hs : ((m:ℝ)+1+1) * √(l+a*v^2) ≤ m+1 := by nlinarith
  rw [mul_comm ((m:ℝ)+1) _]
  exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp _)

theorem meanH_reduce (hm : 6 ≤ m) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hu : l+a ≤ 1/4) : meanH m l a ≤ meanH 6 l a := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (meanH_step (by omega) hl ha hu).trans ih

theorem meanH_even (n : ℕ) (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH (2*n+2) l a = (l+a)^(n+1) +
      ((2*(n:ℝ)+2)/(2*(n:ℝ)+1))*l*meanH (2*n) l a := by
  rw [meanH_rec _ hl ha]
  push_cast
  rw [show (2*(n:ℝ)+2)/2 = ↑(n+1:ℕ) by push_cast; ring, Real.rpow_natCast]

theorem meanH_six (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH 6 l a = (l+a)^3 + (6/5)*l*((l+a)^2+(4/3)*l*((l+a)+2*l)) := by
  change meanH (2*2+2) l a = _
  rw [meanH_even 2 hl ha, show 2*2=2*1+2 by rfl, meanH_even 1 hl ha,
    show 2*1=2*0+2 by rfl, meanH_even 0 hl ha, show 2*0=0 by rfl, meanH_zero]
  norm_num

end
end Borcea
