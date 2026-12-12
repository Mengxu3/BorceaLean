import Borcea.ExteriorMesh
import Borcea.ExteriorRange

/-! The integral past the last mesh interval is bounded analytically. -/
open Real Set MeasureTheory
namespace Borcea.Exterior
noncomputable section

private theorem exponential_integral {w c L z : ℝ} {f : ℝ → ℝ}
    (hw : 0 < w) (hL : 0 < L) (hz : 2 ≤ z)
    (h : ∀ x ∈ Icc 2 z, f x ≤ exp (-L*(w*x-c))) :
    L*(∫ x in (2:ℝ)..z, f x) ≤ exp (-L*(w*2-c))/w := by
  by_cases hi : IntervalIntegrable f volume 2 z
  · have hg : Continuous (fun x : ℝ => exp (-L*(w*x-c))) := by fun_prop
    have hh := intervalIntegral.integral_mono_on hz hi (hg.intervalIntegrable _ _) h
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -exp (-L*(w*y-c))/(L*w))
        (exp (-L*(w*x-c))) x := by
      convert (((((hasDerivAt_id' x).const_mul w).sub_const c).const_mul (-L)).exp.neg.div_const
        (L*w)) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hg.intervalIntegrable _ _)] at hh
    refine (mul_le_mul_of_nonneg_left hh hL.le).trans ?_
    field_simp
    linarith [exp_pos (-(L*(w*z-c)))]
  · rw [intervalIntegral.integral_undef hi,mul_zero]
    positivity

namespace Range
variable {m : ℕ} {r : Residual m} {d : Range}

theorem Covers.rest_bound (hr : d.Covers r) (hL : 0 < d.L) (hrad : Radial r) :
    ((m:ℝ)/r.a)*(∫ x in min 2 (r.a-shift r.a)..(r.a-shift r.a), ‖endpointF9 r.a r.w x‖)
      ≤ (d.rest:ℝ) := by
  have hl : (0:ℝ) < d.L := by exact_mod_cast hL
  have hl' := hl.trans_le hr.L
  rcases le_total 2 (r.a-shift r.a) with hz|hz
  · rw [min_eq_left hz,rest]
    split
    next h =>
      have ht : (d.T:ℝ) ≤ 3/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h
      refine (exponential_integral (by norm_num : (0:ℝ) < 55/100) (c:=26/100)
        hl' hz ?_).trans ?_
      · intro x hx
        have hp : 1 ≤ x := by linarith [hx.1]
        have hh := hrad x hp hx.2
        rw [if_pos (hr.T.trans ht),sub_mul,div_mul_cancel₀ _ (by linarith : x ≠ 0)] at hh
        exact hh
      · have hdec := decayUpper_bound (x:=d.L*(84/100)) (by positivity)
        push_cast at hdec ⊢
        exact div_le_div_of_nonneg_right
          ((exp_le_exp.mpr (by linarith only [hr.L])).trans hdec) (by norm_num)
    next =>
      refine (exponential_integral (by norm_num : (0:ℝ) < 1/4) (c:=0)
        hl' hz ?_).trans ?_
      · intro x hx
        have hp : 1 ≤ x := by linarith [hx.1]
        refine (hrad x hp hx.2).trans (exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hl'.le)))
        split
        · rw [sub_mul,div_mul_cancel₀ _ (by linarith : x ≠ 0)]
          linarith
        · linarith
      · have hdec := decayUpper_bound (x:=d.L/2) (by positivity)
        push_cast at hdec ⊢
        have he : -((m:ℝ)/r.a)*(1/4*2-0) ≤ -((d.L:ℝ)/2) := by linarith only [hr.L]
        linarith only [(exp_le_exp.mpr he).trans hdec]
  · rw [min_eq_right hz,intervalIntegral.integral_same,mul_zero,rest]
    split
    · exact_mod_cast div_nonneg (decayUpper_nonneg _) (by norm_num : (0:ℚ) ≤ 55/100)
    · exact_mod_cast mul_nonneg (by norm_num : (0:ℚ) ≤ 4) (decayUpper_nonneg _)

end Range
end
end Borcea.Exterior
