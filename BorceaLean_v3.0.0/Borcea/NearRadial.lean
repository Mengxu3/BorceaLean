import Borcea.NearRay
namespace Borcea.Near
open Real Set
noncomputable section

def gauge (l t x y : ℝ) :=
  max (l*x-y^2/2) (max (l*x*(1-y)/(1+9/25*y))
    (max 0 (1-2*t)*x^2/(2*(1+6/25*y)) + l*x*(1-y)/(1+9/25*y)^2))

def kernel (t k y : ℝ) :=
  (1+(9/25)^2*(k*y+(k+y)*t))/((1-(9/25)^2*k^2)*(1-(9/25)^2*y^2))

private theorem radial_comparison {a l t z x y u V : ℝ}
    (ha : 0 < a) (ha' : a ≤ 9/25) (hl : 0 ≤ l) (hl' : l ≤ u) (ht : u ≤ t)
    (hx : 0 ≤ x) (hz : z ∈ Icc x y) (hy : y ≤ 1)
    (hv : max 0 (1-2*u) ≤ V) :
    a^2*gauge l t x y ≤ max (a*u*(a*z)-(a*z)^2/2) (max
      (a*u*(a*z)*(1-a*z/a)/(1+a*z))
      (V*(a*z)^2/(2*(1+2*(a*z)/3))+a*u*(a*z)*(1-a*z/a)/(1+a*z)^2)) := by
  have hz0 := hx.trans hz.1
  have hy0 := hz0.trans hz.2
  have hu := hl.trans hl'
  have ht' := hu.trans ht
  have hd := mul_le_mul ha' hz.2 hz0 (by norm_num)
  have he : a^2*(l*x) ≤ a*u*(a*z) := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hl' hz.1 hx hu) (sq_nonneg a)]
  have hh : a^2*(l*x*(1-y)) ≤ a*u*(a*z)*(1-z) := by
    rw [← mul_assoc]
    exact mul_le_mul he (by linarith [hz.2]) (by linarith) (by positivity)
  have hz' := sub_nonneg.mpr (hz.2.trans hy)
  have hy' := sub_nonneg.mpr hy
  have hν : max 0 (1-2*t) ≤ V := by
    exact (max_le_max le_rfl (by linarith)).trans hv
  have hμ : a^2*(max 0 (1-2*t)*x^2) ≤ V*(a*z)^2 := by
    rw [mul_left_comm,← mul_pow]
    have hV := (le_max_left _ _).trans hv
    gcongr
    exact hz.1
  rw [gauge,mul_max_of_nonneg _ _ (sq_nonneg a),mul_max_of_nonneg _ _ (sq_nonneg a),
    mul_div_cancel_left₀ z ha.ne']
  apply max_le_max
  · linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz.2 2) (sq_nonneg a)]
  apply max_le_max
  · rw [← mul_div_assoc]
    gcongr
  rw [mul_add,← mul_div_assoc,← mul_div_assoc]
  apply add_le_add
  · have hh' : 2*(1+2*(a*z)/3) ≤ 2*(1+6/25*y) := by linarith
    exact div_le_div₀ (le_trans (by positivity) hμ) hμ (by positivity) hh'
  · exact div_le_div₀ (le_trans (by positivity) hh) hh (by positivity) (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hd) 2)

variable {m : ℕ} (r : Residual m)

theorem radial_bound (ha : r.a ≤ 9/25) {l t x y z : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ (primitiveMean r.a r.w).re/r.a)
    (ht : (primitiveMean r.a r.w).re/r.a ≤ t)
    (hx : 0 ≤ x) (hz : z ∈ Icc x y) (hy : y ≤ 1) :
    ‖endpointF9 r.a r.w (r.a*z)‖ ≤ exp (-((m:ℝ)*r.a^2)*gauge l t x y) := by
  have hp := r.pos
  have hm := r.positive_degree
  have hd := r.closed
  have hs := r.sum_norm
  have hv := radial_moment_lower hm hp (by nlinarith) hd hs
  have he := radial_comparison hp ha hl hl' ht hx hz hy hv
  rw [mul_div_cancel₀ _ hp.ne'] at he
  have hz0 := hx.trans hz.1
  have hz1 := hz.2.trans hy
  have h := radial_norm hm hp hd hs (by positivity : 0 ≤ r.a*z)
    (mul_le_of_le_one_right hp.le hz1)
  rw [← neg_mul, mul_assoc]
  exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (by simp)))

theorem kernel_bound (ha : r.a ≤ 9/25) {t k y z : ℝ}
    (ht : (primitiveMean r.a r.w).re/r.a ≤ t) (ht' : 0 ≤ t)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ y) (hy : y ≤ 1) :
    partsK r.a r.w 0 (r.a*k) (r.a*z) ≤ (m:ℝ)*kernel t k y := by
  have hp := r.pos
  have hy' := hz.trans hz'
  have hz1 : r.a*z ≤ 9/25*y := mul_le_mul ha hz' hz (by norm_num)
  have hk1 : r.a*k ≤ 9/25*k := by gcongr
  have ht1 : (primitiveMean r.a r.w).re ≤ 9/25*t :=
    ((div_le_iff₀ hp).mp ht).trans (by rw [mul_comm];gcongr)
  have hy2 : (9/25)^2*y^2 < 1 := by
    linarith only [pow_le_pow_left₀ hy' hy 2]
  have hk2 : (9/25)^2*k^2 < 1 := by
    linarith only [pow_le_pow_left₀ hk hk' 2]
  have hh := partsK_zero r.positive_degree r.closed
    (by positivity : 0 ≤ r.a*z) (by linarith) (by positivity : 0 ≤ r.a*k) (by linarith)
  unfold kernel
  rw [← mul_div_assoc]
  refine hh.trans (div_le_div₀ (by positivity) ?_
    (mul_pos (sub_pos.mpr hk2) (sub_pos.mpr hy2)) ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs := mul_le_mul hz1 hk1 (by positivity) (by positivity)
    have hu := (mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ r.a*z+r.a*k)).trans
      (mul_le_mul_of_nonneg_right (add_le_add hz1 hk1) (by positivity))
    linarith only [hs,hu]
  · rw [mul_comm (1-(9/25)^2*k^2),← mul_pow,← mul_pow]
    have h₁ : 0 ≤ 1-(r.a*z)^2 := by nlinarith [pow_le_pow_left₀ (by positivity) hz1 2]
    have h₂ : 0 ≤ 1-(9/25*k)^2 := by nlinarith
    gcongr
end
end Borcea.Near
