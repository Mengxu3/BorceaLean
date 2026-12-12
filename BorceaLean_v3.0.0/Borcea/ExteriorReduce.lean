import Borcea.ExteriorDirection

/-! Reduction of the directional inequality to the unit circle. -/
namespace Borcea.Exterior
open Real Set
noncomputable section
variable {y h t r x j d : ℝ}

private theorem quadratic (hh : 0 ≤ h) (hh' : h ≤ 1/4) (y : ℝ) :
    (2/3)^2*((1-y^2)*(1-h^2)) ≤
    (1+y*h-(y+h)*(2/3))*((1-y*(2/3))*(1-h*(2/3))) := by
  have ha : 0 < 24-26*h := by linarith
  have hc : 0 < 52*h^3-12*h^2-27*h+12 := by
    linarith only [hh',pow_le_pow_left₀ hh hh' 2, show 0 ≤ h^3 by positivity]
  apply le_of_mul_le_mul_left _ ha
  linarith only [sq_nonneg (2*(24-26*h)*y+(-26*h^2+63*h-36)),
    mul_nonneg (by linarith : 0 ≤ 12-13*h) hc.le]

private theorem small_angle (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hr : 0 ≤ r) (hr' : r ≤ 2/3) (hx : x ≤ r) :
    r^2*((1-y^2)*(1-h^2))/((1-y*x)*(1-h*x)) ≤ 1+y*h-(y+h)*(2/3) := by
  have h₁ : 0 < 1-y*(2/3) := by linarith
  have h₂ : 0 < 1-h*(2/3) := by linarith
  have h₃ : 0 ≤ (1-y^2)*(1-h^2) := mul_nonneg (by nlinarith) (by nlinarith)
  refine le_trans (div_le_div₀ (mul_nonneg (sq_nonneg _) h₃)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' 2) h₃) (mul_pos h₁ h₂) ?_)
    ((div_le_iff₀ (mul_pos h₁ h₂)).mpr (quadratic hh hh' y))
  have h₄ := sub_le_sub_left (mul_le_mul_of_nonneg_left (hx.trans hr') hy) 1
  have h₅ := sub_le_sub_left (mul_le_mul_of_nonneg_left (hx.trans hr') hh) 1
  exact mul_le_mul h₄ h₅ h₂.le (h₁.le.trans h₄)

private theorem lhs_radial (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hj : -1 ≤ j) (hj' : j ≤ 1) :
    r^2*((1-y^2)*(1-h^2))/((1-y*(r*j))*(1-h*(r*j))) ≤
    r*((1-y^2)*(1-h^2)/((1-y*j)*(1-h*j))) := by
  have hu : r*j ≤ 1 := (mul_le_of_le_one_right hr hj').trans hr'
  have h₁ : 0 < (1-y*j)*(1-h*j) := mul_pos (by nlinarith) (by nlinarith)
  have h₂ : 0 < (1-y*(r*j))*(1-h*(r*j)) := mul_pos (by nlinarith) (by nlinarith)
  have hs : r*y*h*j^2 ≤ 1 := by
    apply mul_le_one₀ _ (sq_nonneg j) (by nlinarith)
    exact mul_le_one₀ (mul_le_one₀ hr' hy (by linarith)) hh (by linarith)
  have hc : r*((1-y*j)*(1-h*j)) ≤ (1-y*(r*j))*(1-h*(r*j)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hs)]
  rw [← mul_div_assoc,div_le_div_iff₀ h₂ h₁]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ r*((1-y^2)*(1-h^2)) from
      mul_nonneg hr (mul_nonneg (by nlinarith) (by nlinarith))))

private theorem rhs_radial (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hr : 2/3 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hj : -1 ≤ j) (hj' : j ≤ 1) :
    r*(1+y*h+(y+h)*direction j t+t^2/2) ≤
      1+y*h+(y+h)*(r*direction j (t/r))+t^2/2 := by
  have hp : 0 < r := by linarith
  have hu : t ≤ t/r := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right ht hr')
  have huv : t/r ≤ 3/4 := (div_le_iff₀ hp).mpr (by linarith)
  have hd := mul_le_mul_of_nonneg_left (direction_compare ht hu huv hj hj') hp.le
  rw [show r*(21/10*(t/r-t)) = 21/10*t*(1-r) by field_simp] at hd
  have ho : 21/10*t*(1-r) ≤ 21/20*(1-r) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr')
  have hs : 21/20*(y+h) ≤ 1+y*h+t^2/2 := by
    linarith only [hy',hh',sq_nonneg t,mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hh')]
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left (hd.trans ho) (add_nonneg hy hh)]

theorem angle_reduction (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hx : -r ≤ x) (hx' : x ≤ r) (hd : 0 ≤ d) (hd' : d^2 = r^2-2*t*x+t^2)
    (hunit : ∀ j : ℝ, -1 ≤ j → j ≤ 1 →
      (1-y^2)*(1-h^2)/((1-y*j)*(1-h*j)) ≤ 1+y*h+(y+h)*direction j t+t^2/2) :
    r^2*((1-y^2)*(1-h^2))/((1-y*x)*(1-h*x)) ≤
      1+y*h+(y+h)*(r*((x-t)/d))+t^2/2 := by
  rcases le_total r (2/3) with hu|hu
  · have h₀ : -1 ≤ (x-t)/d := by
      rcases hd.eq_or_lt with he|he
      · rw [← he,div_zero];norm_num
      rw [le_div_iff₀ he]
      have hh : (x-t)^2 ≤ d^2 := by nlinarith
      nlinarith
    have h₁ : -(2/3) ≤ r*((x-t)/d) := by
      linarith only [hu,mul_le_mul_of_nonneg_left h₀ hr.le]
    exact (small_angle hy hy' hh hh' hr.le hu hx').trans (by
      linarith only [mul_le_mul_of_nonneg_left h₁ (add_nonneg hy hh),sq_nonneg t])
  let j := x/r
  have hj : -1 ≤ j := (le_div_iff₀ hr).mpr (by linarith)
  have hj' : j ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  have he : r*j = x := mul_div_cancel₀ _ hr.ne'
  have hd₁ : d/r = √(1-2*(t/r)*j+(t/r)^2) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by
      exact (ray_pos (by positivity) ((div_le_iff₀ hr).mpr (by linarith)) hj').le)
      (by positivity : 0 ≤ d/r)).mpr
    unfold j
    field_simp
    linarith only [hd']
  have hdir : direction j (t/r) = (x-t)/d := by
    rw [direction,← hd₁]
    unfold j
    rw [← sub_div,div_div_div_cancel_right₀ hr.ne']
  have h := (lhs_radial hy hy' hh hh' hr.le hr' hj hj').trans
    ((mul_le_mul_of_nonneg_left (hunit j hj hj') hr.le).trans (rhs_radial hy hy' hh hh' hu hr' ht ht' hj hj'))
  rw [he,hdir] at h
  exact h
end
end Borcea.Exterior
