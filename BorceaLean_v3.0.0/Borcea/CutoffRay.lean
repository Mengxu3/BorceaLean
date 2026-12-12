import Borcea.CentralComparison
import Borcea.NearGaussian
import Borcea.Radial

/-! # The high real-mean part of the central range

On the first hundredth use the Gaussian majorant with coefficient 20m.
On the rest of the segment the uniform rate is at least 0.002.
-/
open Set Real MeasureTheory Borcea.Central
namespace Borcea.Residual
noncomputable section

private theorem cutoff_decay {v : ℝ} (hv : 12000 ≤ v) :
    v*exp (-v*(2/1000)) ≤ 1/100 := by
  refine (rate_left (G := 2/1000) (by norm_num) hv (by norm_num)).trans ?_
  unfold rate
  rw [show -(12000:ℝ)*(2/1000) = -24 by norm_num,
    exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 24) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

variable {m : ℕ} (r : Residual m)

private theorem cutoff_short (ha : 9/25 ≤ r.a) (hl : 3/5*r.a ≤ (primitiveMean r.a r.w).re) :
    (∫ x in (0:ℝ)..(1/100), integrand r 0 0 x) ≤ 1/20 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  let f := fun x : ℝ => |x-0| * exp (-(20*(m:ℝ))*x^2)
  have hf (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/100)) :
      integrand r 0 0 x ≤ (2*m)*f x := by
    have hk : partsK r.a r.w 0 0 x ≤ 2*m := by
      refine (kernel_upper r le_rfl hx.1 hx.2 (by norm_num)).trans ?_
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1-1/100)^2)]
      linarith only [hm]
    have he : ‖endpointF9 r.a r.w x‖ ≤ exp (-(20*(m:ℝ))*x^2) := by
      refine (radial_first r.positive_degree r.closed hx.1).trans (exp_le_exp.mpr ?_)
      have hb : 20*x^2 ≤ (primitiveMean r.a r.w).re*x-x^2/2 := by
        linarith only [hx.1,mul_le_mul_of_nonneg_right hx.2 hx.1,
          mul_le_mul_of_nonneg_right hl hx.1, mul_le_mul_of_nonneg_right ha hx.1]
      linarith only [mul_le_mul_of_nonneg_left hb hm.le]
    unfold integrand f
    rw [← mul_assoc (2*(m:ℝ)), mul_comm (2*(m:ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) he (norm_nonneg _)
      (by positivity)
  by_cases hi : IntervalIntegrable (integrand r 0 0) volume 0 (1/100)
  · have h : Continuous f := by unfold f; fun_prop
    have hu := intervalIntegral.integral_mono_on (by norm_num) hi
      ((continuous_const.mul h).intervalIntegrable _ _) hf
    rw [intervalIntegral.integral_const_mul] at hu
    have hg := gaussian_shift (c := 20*(m:ℝ)) (h := 0) (u := 1/100)
      (by positivity) le_rfl (by norm_num)
    rw [zero_mul,sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hg
    refine hu.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_)
    field_simp
    norm_num
  · rw [intervalIntegral.integral_undef hi]
    norm_num

theorem cutoff_ray (hm : 12000 ≤ m) (ha : 9/25 ≤ r.a) (hb : r.a ≤ 2)
    (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10) (hl : 3/5*r.a ≤ (primitiveMean r.a r.w).re) :
    r.IntegralEstimate := by
  have hm' : 12000 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc : 1/100 ≤ r.a := by linarith only [ha]
  have hf (x : ℝ) (hx : x ∈ Icc (1/100) r.a) : m*‖endpointF9 r.a r.w x‖ ≤ 1/100 := by
    have hx₀ : 0 ≤ x := by linarith only [hx.1]
    have hr : 2/1000 ≤ (primitiveMean r.a r.w).re*x-x^2/2 := by
      linarith only [mul_le_mul_of_nonneg_right hl hx₀,
        mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
        mul_le_mul_of_nonneg_right ha hx₀, ha, hx.1]
    refine le_trans (mul_le_mul_of_nonneg_left
      ((radial_first r.positive_degree r.closed hx₀).trans (exp_le_exp.mpr ?_))
      (Nat.cast_nonneg _)) (cutoff_decay hm')
    exact mul_le_mul_of_nonpos_left hr (by simp)
  refine comparison r (t := 0) (c := 1/100) (z := 0) (h := 0)
    (B := 6/100) (D := 9/10) (T := 2/100) (E := 1)
    (by norm_num) (by norm_num) le_rfl zero_lt_one (by norm_num) (by rwa [sub_zero])
    ?_ ?_ ?_ ?_ (by norm_num)
  · unfold initial
    rw [zero_mul, sub_zero, one_mul]
    have he := hf _ ⟨le_rfl,hc⟩
    have he' := (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ (m:ℝ) by linarith)).trans he
    linarith only [he',r.cutoff_short ha hl]
  · have hd := partsD_bound r.positive_degree r.closed (h := 0) le_rfl zero_lt_one
      (t := 0) le_rfl (by norm_num)
    simp only [zero_mul,sub_zero,zero_div,add_zero,one_mul,zero_add] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  · rw [sub_zero, ← intervalIntegral.integral_const_mul]
    have hi := intervalIntegral.integral_mono_on (μ := volume) hc
      ((continuous_const.mul (endpointF_continuous9 r.a r.w).norm).intervalIntegrable _ _)
      intervalIntegrable_const hf
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    linarith only [hi,hb]
  · rw [Complex.ofReal_zero]
    exact (primitive_origin_bound r.positive_degree r.pos.le r.budget r.closed).trans
      (min_le_left _ _)

end
end Borcea.Residual
