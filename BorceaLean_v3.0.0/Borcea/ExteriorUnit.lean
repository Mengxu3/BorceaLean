import Borcea.ExteriorAllowance

/-!
# The exterior kernel inequality on the unit circle

The deficit in the two-factor estimate absorbs the angular difference,
after completing one square. This proof permits negative real parts.
-/
namespace Borcea.Exterior
noncomputable section

variable {y h t j d b c : ℝ}

private theorem absorb_angle (hj : -1 ≤ j) (hj' : j ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hd : 0 ≤ d) (hd2 : d^2 = 1-2*t*j+t^2)
    (hr : (1-j^2)*((d+1)/(d+1-t*j))^2 ≤ 2*c*d^2) :
    b*(j-(j-t)/d) ≤ t^2/2+c*b^2*(1-j^2) := by
  have hj2 : 0 ≤ 1-j^2 := by nlinarith
  have htj := mul_le_of_le_one_right ht hj'
  have hd' : 0 < d := by nlinarith [sq_nonneg (t-1/2)]
  have hden : 0 < d+1-t*j := by linarith
  let A := (d+1)/(d+1-t*j)
  have he : (j-(j-t)/d)*d = t*(1-j^2)*A := by
    unfold A
    rw [sub_mul,div_mul_cancel₀ _ hd'.ne',← mul_div_assoc,eq_div_iff hden.ne']
    linear_combination j * hd2
  apply (mul_le_mul_iff_left₀ (pow_pos hd' 2)).mp
  linarith only [sq_nonneg (t*d - b*(1-j^2)*A),
    mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg b) hj2),
    congrArg (fun x => x*(b*d)) he]

private theorem kernel_slack (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h)
    (hh' : h ≤ 1/4) (hj : -1 ≤ j) (hj' : j ≤ 1)
    (hc : 0 ≤ c) (hC : c*(1-(y+h)*j/2)^2 ≤ 3/4-(y+h)*j/4-(y+h)^2/16) :
    ((1-y^2)*(1-h^2))/((1-y*j)*(1-h*j)) ≤
      1+y*h+(y+h)*j-c*(y+h)^2*(1-j^2) := by
  have hj2 : 0 ≤ 1-j^2 := by nlinarith
  have h1 : 0 < 1-y*j := by linarith [mul_le_of_le_one_right hy hj']
  have h2 : 0 < 1-h*j := by linarith [mul_le_of_le_one_right hh hj']
  have h3 : 0 ≤ 1+y*j := by linarith [mul_le_mul_of_nonneg_left hj hy]
  have h4 : 0 ≤ 1+h*j := by linarith [mul_le_mul_of_nonneg_left hj hh]
  have hp : y*h ≤ (y+h)^2/4 := by linarith [sq_nonneg (y-h)]
  have hd : (1-y*j)*(1-h*j) ≤ (1-(y+h)*j/2)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg j)]
  have ht : 0 ≤ 1+(y+h)*j+y*h := by
    linarith only [mul_nonneg h3 h4,mul_nonneg (mul_nonneg hy hh) hj2]
  have hs : c*(y+h)^2*((1-y*j)*(1-h*j)) ≤ (y+h)^2-y*h*(1+(y+h)*j+y*h) := by
    have h₁ := mul_le_mul hp (add_le_add le_rfl hp) ht (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hd (mul_nonneg hc (sq_nonneg (y+h)))
    have h₃ := mul_le_mul_of_nonneg_left hC (sq_nonneg (y+h))
    linarith only [h₁,h₂,h₃]
  rw [div_le_iff₀ (mul_pos h1 h2)]
  linarith only [mul_le_mul_of_nonneg_right hs hj2]

theorem unit_angle (hy : 0 ≤ y) (hy' : y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hj : -1 ≤ j) (hj' : j ≤ 1) (hd : 0 ≤ d)
    (hd2 : d^2 = 1-2*t*j+t^2) :
    ((1-y^2)*(1-h^2))/((1-y*j)*(1-h*j)) ≤ 1+y*h+(y+h)*((j-t)/d)+t^2/2 := by
  obtain ⟨c,hc,hC,hr⟩ := allowance_coeff hj hj' ht ht' hd hd2
    (add_nonneg hy hh) (by linarith)
  linarith only [kernel_slack hy hy' hh hh' hj hj' hc hC,
    absorb_angle (b:=y+h) hj hj' ht ht' hd hd2 hr]

end
end Borcea.Exterior
