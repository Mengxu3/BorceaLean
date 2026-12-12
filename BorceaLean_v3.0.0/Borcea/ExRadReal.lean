import Borcea.Core

/-! Pointwise real inequalities for the radial boundary check. -/
namespace Borcea.Exterior.Boundary
noncomputable section

def slope (s : Bool) (y : ℝ) := if s then 55/100 - 26/100/y else 1/4
def lin (s : Bool) (y p j : ℝ) :=
  (y+p*j)*(1+p/2-slope s y) - p*(1+p/2)
def poly (y p j : ℝ) := 1+y^2+2*y*j-p*(1-j^2)

variable {s : Bool} {y Y p P j J : ℝ}

theorem slope_le (s : Bool) (hy : 1 ≤ y) : slope s y ≤ 55/100 := by
  have : 0 < y := by linarith
  unfold slope
  split
  · exact sub_le_self _ (by positivity)
  · norm_num

theorem lin_inc (s : Bool) (hy : 1 ≤ y) (hyY : y ≤ Y)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hj : j ≤ 1) :
    lin s y p j ≤ lin s Y p j := by
  have hy₀ : 0 < y := by linarith
  have hY₀ : 0 < Y := by linarith
  have h : p*j/(y*Y) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_of_le_one_right hp hj).trans (hp'.trans (one_le_mul_of_one_le_of_one_le hy (hy.trans hyY)))
  cases s
  · unfold lin slope
    norm_num
    linarith [mul_nonneg (sub_nonneg.mpr hyY) hp]
  · have he : lin true Y p j - lin true y p j =
        (Y-y)*(45/100+p/2-26/100*(p*j/(y*Y))) := by
      unfold lin slope
      norm_num
      field_simp
      ring
    exact sub_nonneg.mp (he.symm ▸ (mul_nonneg (sub_nonneg.mpr hyY)
      (show 0 ≤ 45/100+p/2-26/100*(p*j/(y*Y)) by linarith)))

theorem lin_right (s : Bool) (hy : 1 ≤ y) (hp : 0 ≤ p) (h : j ≤ J) :
    lin s y p j ≤ lin s y p J := by
  unfold lin
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp))
  linarith [slope_le s hy]

theorem lin_min (s : Bool) {u : ℝ} (hp : p ≤ u) (hP : u ≤ P) (hj : j ≤ 1) :
    min (lin s y p j) (lin s y P j) ≤ lin s y u j := by
  rcases hp.eq_or_lt with rfl | h
  · exact min_le_left _ _
  by_contra! he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have ha := mul_lt_mul_of_pos_left h₂ (sub_pos.mpr h)
  have hb := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hP)
  unfold lin at ha hb
  linarith only [ha,hb,mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp)
    (sub_nonneg.mpr hP)) (sub_nonneg.mpr (hp.trans hP))) (sub_nonneg.mpr hj)]

theorem poly_mono (hy : 1 ≤ y) (hyY : y ≤ Y) (hp : 0 ≤ p) (hpP : p ≤ P)
    (hP : P ≤ 1) (hj : -1 ≤ j) (hjJ : j ≤ J) (hJ : J ≤ 1) :
    poly y P j ≤ poly Y p J := by
  have hu : 0 ≤ 2*y+p*(J+j) := by
    nlinarith [mul_le_mul_of_nonneg_left (show -2 ≤ J+j by linarith) hp]
  unfold poly
  linarith only [mul_nonneg (sub_nonneg.mpr hpP) (show 0 ≤ 1-j^2 by nlinarith),
    mul_nonneg (sub_nonneg.mpr hjJ) hu,
    mul_nonneg (sub_nonneg.mpr hyY) (show 0 ≤ Y+y+2*J by linarith)]

theorem exp_bound {D E : ℝ} (h : -64 ≤ D) (he : D ≤ E) :
    (1+D/64)^128 ≤ Real.exp (2*E) := by
  have h₀ : 0 ≤ 1+D/64 := by linarith
  have h₁ : 1+D/64 ≤ Real.exp (E/64) := by linarith [Real.add_one_le_exp (E/64)]
  apply (pow_le_pow_left₀ h₀ h₁ 128).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

end
end Borcea.Exterior.Boundary
