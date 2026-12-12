import Borcea.ExteriorRange
import Borcea.ExteriorGaussian
import Borcea.ExteriorLog
import Borcea.ExteriorLogSplit
import Borcea.ExteriorShort

/-! The full exterior estimate at degree scale at least 625. -/
open Real Set
namespace Borcea.Exterior
noncomputable section
variable {t y α : ℝ}

private theorem base_simple (ht : 0 < t) (ht' : t ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    y^2/(2+4*y/3) ≤ base t y := by
  have hp : t*y < 1 := by linarith [mul_le_of_le_one_right ht.le hy']
  refine le_trans ?_ (jensen ht hy hp)
  have ht1 : 0 ≤ 1-t := by linarith
  apply div_le_div_of_nonneg_left (sq_nonneg _)
  · linarith only [mul_nonneg ht1 hy,mul_le_mul_of_nonneg_right hp.le hy,hy']
  · linarith only [mul_nonneg ht.le hy,mul_nonneg ht.le (sq_nonneg y)]

private theorem short_lower (ht : 0 < t) (ht' : t ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (hα : 0 ≤ α) : y^2/(2+4*y/3) ≤ lower t α y := by
  unfold lower
  exact (base_simple ht ht' hy (by linarith)).trans
    (le_add_of_nonneg_right (mul_nonneg hα (short_correction ht ht' hy hy').2))

private theorem long_lower (ht : 0 < t) (ht' : t ≤ 1/2) (hy : 1/2 ≤ y) (hy' : y ≤ 1)
    (hα : 0 ≤ α) (hα' : α ≤ 32/100) : 8/100*y ≤ lower t α y := by
  have hy0 : 0 ≤ y := by linarith
  have h1 : 3/16*y ≤ y^2/(2+4*y/3) := by
    rw [le_div_iff₀ (by positivity : 0 < 2+4*y/3)]
    linarith only [mul_le_mul_of_nonneg_right hy hy0]
  have h2 := mul_le_mul_of_nonneg_left (long_correction ht ht' hy hy').2 hα
  unfold lower
  linarith only [h1.trans (base_simple ht ht' hy0 hy'),h2,mul_le_mul_of_nonneg_right hα' hy0,hy0]

variable {m : ℕ} (r : Residual m)

theorem high_initial (ha : 2 ≤ r.a) (y : ℝ) (hy : y ∈ Icc (0:ℝ) (1/5)) :
    ‖endpointF9 r.a r.w y‖ ≤ exp (-((m:ℝ)/r.a)*(7/16*y^2)) := by
  obtain ⟨hl,hu⟩ := hy
  have hp := r.pos
  have ht := one_div_pos.mpr hp
  have ht' : 1/r.a ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ha
  have hh : y ≤ 1/2 := by linarith
  refine (mylog r ha hl (by linarith) (short_correction ht ht' hl hh).1).trans ?_
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  refine le_trans ?_ (short_lower ht ht' hl hh (alpha_bounds r).1)
  rw [le_div_iff₀ (by positivity : 0 < 2+4*y/3)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg y),sq_nonneg y]

theorem high_later (ha : 2 ≤ r.a) (hrad : Radial r) (y : ℝ)
    (hy : y ∈ Icc (1/5) (r.a-shift r.a)) :
    ‖endpointF9 r.a r.w y‖ ≤ exp (-((m:ℝ)/r.a)*(8/100*y)) := by
  obtain ⟨hl,hu⟩ := hy
  have hp := r.pos
  have ht := one_div_pos.mpr hp
  have ht' : 1/r.a ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ha
  have hy0 : 0 ≤ y := by linarith
  have hs : -((m:ℝ)/r.a) ≤ 0 := neg_nonpos.mpr (by positivity)
  rcases le_total 1 y with h | h
  · refine (hrad y h hu).trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ hs))
    split
    · rw [sub_mul,div_mul_cancel₀ _ (by linarith : y ≠ 0)]
      linarith
    · linarith
  rcases le_total y (1/2) with hh | hh
  · refine (mylog r ha hy0 (by linarith) (short_correction ht ht' hy0 hh).1).trans ?_
    apply exp_le_exp.mpr
    refine mul_le_mul_of_nonpos_left (le_trans ?_
      (short_lower ht ht' hy0 hh (alpha_bounds r).1)) hs
    rw [le_div_iff₀ (by positivity : 0 < 2+4*y/3)]
    linarith only [mul_le_mul_of_nonneg_right hl hy0,hy0]
  rcases le_total (r.a*(primitiveMean r.a r.w).re) (32/100) with hα | hα
  · refine (mylog r ha hy0 (by linarith) (long_correction ht ht' hh h).1).trans ?_
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (long_lower ht ht' hh h (alpha_bounds r).1 hα) hs)
  · refine (crude r hy0 (by linarith)).trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ hs))
    rw [le_div_iff₀ (by positivity : 0 < 1+y)]
    have hd : 1/2 ≤ 1-(1/r.a)*y := by linarith [mul_le_of_le_one_right ht.le h]
    have hc := mul_le_mul hα hd (by norm_num) (alpha_bounds r).1
    linarith only [mul_le_mul_of_nonneg_right hc hy0,mul_le_mul_of_nonneg_right h hy0]

theorem high (hm : 29 ≤ m) (ha : 2 ≤ r.a) (hmean : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hrad : Radial r) (hL : 625 ≤ (m:ℝ)/r.a) : r.IntegralEstimate :=
  gaussian r ha (z:=shift r.a) (by linarith [shift_le ha]) rfl hL
    (endpoint_all r hm ha hmean) (high_initial r ha) (high_later r ha hrad)
    (K_uniform r) (D_uniform r hm)

end
end Borcea.Exterior
