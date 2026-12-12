import Borcea.Core

/-! Eliminate the ratio of the two extreme radii by using their geometric mean. -/
namespace Borcea.Small

theorem quartic_scaled {u v w h L : ℝ}
    (hu : 1/4 ≤ u ∧ u ≤ 1) (hv : 1/4 ≤ v ∧ v ≤ 1) (hw : 1/4 ≤ w ∧ w ≤ 1)
    (hp : 4*u*v*w ≤ 1) (hh : 0 ≤ h) (hl : h ≤ L)
    (hd : 4*u*w*v^2*(1-h^2) ≤ (4*v-1)^2*u^2*w^2-v^2*(u-w)^2)
    (hm : h*(u+w)+L*v ≤ 57/40)
    (hs : h*(u*(1-6*v^2*w^2)+w*(1-6*u^2*v^2))+L*v*(1-6*u^2*w^2) ≤ 1-(4*u*v*w)^2) :
    ∃ s : ℝ, 1/4 ≤ s ∧ s ≤ 1 ∧ 4*v*s^2 ≤ 1 ∧ 4*v^2*(1-h^2) ≤ (4*v-1)^2*s^2 ∧
      ∀ z : ℝ, 1 ≤ z → 6*s^2*v^2 ≤ z → 6*s^4 ≤ z →
        h*(2*s*(z-6*s^2*v^2)+v*(z-6*s^4)) ≤ 1-(4*v*s^2)^2 + 57/40*(z-1) := by
  have hu₀ : 0 < u := by linarith [hu.1]
  have hv₀ : 0 < v := by linarith [hv.1]
  have hw₀ : 0 < w := by linarith [hw.1]
  let s := Real.sqrt (u*w)
  have he : s^2 = u*w := Real.sq_sqrt (by positivity)
  have hp₁ : 4*v*s^2 = 4*u*v*w := by rw [he]; ring
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨s, ?_, ?_, hp₁.trans_le hp, ?_, ?_⟩
  · nlinarith [mul_le_mul hu.1 hw.1 (by norm_num) hu₀.le]
  · nlinarith [mul_le_mul hu.2 hw.2 hw₀.le (by norm_num)]
  · rw [he]
    apply le_of_mul_le_mul_left _ (mul_pos hu₀ hw₀)
    linarith only [hd,mul_nonneg (sq_nonneg v) (sq_nonneg (u-w))]
  · intro z hz hz₁ hz₂
    have havg : 2*s ≤ u+w := by nlinarith [sq_nonneg (u-w)]
    have comb := add_le_add hs (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hz))
    calc
      _ ≤ h*((u+w)*(z-6*s^2*v^2))+L*(v*(z-6*s^4)) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right havg (sub_nonneg.mpr hz₁)) hh)
            (mul_le_mul_of_nonneg_right hl (mul_nonneg hv₀.le (sub_nonneg.mpr hz₂)))
      _ ≤ _ := by
          rw [hp₁,show s^4 = (u*w)^2 by rw [← he]; ring,he]
          linarith only [comb]

end Borcea.Small
