import Borcea.NearRay
import Borcea.NearGaussianScale
import Borcea.NearEnvelope

/-! A single majorant on [0, .85a] made up of a shifted Gaussian and
a constant term controls the two parts of the integration interval. -/
open Real MeasureTheory Set
namespace Borcea.Residual
noncomputable section
variable {m : ℕ} (r : Residual m)

private theorem gaussian_dominate (ha : r.a ≤ 9/25) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    {h : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ r.a) (hh₂ : h ≤ 15/1000) :
    ∀ x ∈ Icc 0 (85/100*r.a), |x-h| * partsK r.a r.w 0 h x * ‖endpointF9 r.a r.w x‖ ≤
      (116/100*(m:ℝ)) * (|x-h| * exp (-((m:ℝ)*(46/100))*x^2)) +
      3/2*(m:ℝ)*r.a*exp (-(37/1000)*((m:ℝ)*r.a^2)) := by
  have hp := r.pos
  rintro x ⟨hx,hx'⟩
  rcases le_total x (r.a/3) with hl|hl
  · have hk := r.near_kernel_envelope hu hx (by linarith) hh (by linarith)
      (C := 116/100) (by
        have ht := mul_le_mul (show (88:ℝ)/100 ≤ 1-x by linarith)
          (show (985:ℝ)/1000 ≤ 1-h by linarith) (by norm_num) (by linarith)
        linarith only [ht])
    have hf := r.near_gaussian_bound ha hx hl
    rw [show -(m:ℝ)*(46/100*x^2) = -((m:ℝ)*(46/100))*x^2 by ring] at hf
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) hf
      (norm_nonneg _) (by positivity)).trans ?_
    exact le_add_of_le_of_nonneg (by apply le_of_eq; ring) (by positivity)
  · have hk := r.near_kernel_envelope hu hx (by linarith) hh (by linarith)
      (C := 3/2) (by
        have ht := mul_le_mul (show (69:ℝ)/100 ≤ 1-x by linarith)
          (show (985:ℝ)/1000 ≤ 1-h by linarith) (by norm_num) (by linarith)
        linarith only [ht])
    have hf := r.near_tail_bound ha hl hx'
    rw [show -(m:ℝ)*(37/1000*r.a^2) = -(37/1000)*((m:ℝ)*r.a^2) by ring] at hf
    have hab : |x-h| ≤ r.a := by rw [abs_le]; constructor <;> linarith
    have hl' : |x-h| * partsK r.a r.w 0 h x ≤ 3/2*(m:ℝ)*r.a := by
      rw [mul_comm |x-h|]
      exact mul_le_mul hk hab (abs_nonneg _) (by positivity)
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul hl' hf (norm_nonneg _) (by positivity))

private theorem gaussian_integral {M a : ℝ} (hm : 0 < M) (ha : 0 ≤ a)
    (hs : 256 ≤ M*a^2) {f : ℝ → ℝ} (hf : ∀ x ∈ Icc 0 (85/100*a), f x ≤
      (116/100*M) * (|x-65/100/√M| * exp (-(M*(46/100))*x^2)) +
      3/2*M*a*exp (-(37/1000)*(M*a^2))) :
    (∫ x in (0:ℝ)..(85/100*a), f x) ≤ 9/10 := by
  have hc : 0 ≤ 85/100*a := by positivity
  by_cases hi : IntervalIntegrable f volume 0 (85/100*a)
  · have hg : Continuous (fun x : ℝ => 116/100*M *
        (|x-65/100/√M| * exp (-(M*(46/100))*x^2))) := by fun_prop
    have hh := intervalIntegral.integral_mono_on hc hi
      ((hg.add continuous_const).intervalIntegrable _ _) hf
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul,sub_zero] at hh
    linarith only [hh,gaussian_scale hm hc,(gaussian_drop hs).1]
  · rw [intervalIntegral.integral_undef hi]
    norm_num

theorem near_gaussian (ha : r.a ≤ 9/25) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hs : 256 ≤ (m:ℝ)*r.a^2)
    (he : endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval ((15/100*r.a:ℝ):ℂ)‖ ≤
      85/100*r.a * Real.exp (1-37/1000*((m:ℝ)*r.a^2))) :
    r.IntegralEstimate := by
  have hp := r.pos
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  let h := 65/100/√(m:ℝ)
  obtain ⟨hh,hh₁,hh₂⟩ := gaussian_choice hm hp ha hs
  have hi := gaussian_integral hm hp.le hs (r.gaussian_dominate ha hu hh hh₁ hh₂)
  have hb := r.near_tail_bound ha (x := 85/100*r.a) (by linarith) le_rfl
  rw [show -(m:ℝ)*(37/1000*r.a^2) = -(37/1000)*((m:ℝ)*r.a^2) by ring] at hb
  have hd : ‖partsD r.a r.w 0 h‖ ≤ (m:ℝ)+1 := by
    have hd := partsD_bound r.positive_degree r.closed hh (by linarith)
      (t:=0) le_rfl (by simp)
    simp only [zero_mul,sub_zero,one_mul,zero_add] at hd
    have hh' : h/(1-h) ≤ 1/10 := by
      unfold h
      rw [div_le_iff₀ (by linarith)]
      linarith
    have ht : ‖primitiveMean r.a r.w‖ + h/(1-h) ≤ 1 := by linarith only [hu,hh']
    unfold h at ht
    exact hd.trans (by linarith only [mul_le_mul_of_nonneg_left ht hm.le])
  have hep₀ : 0 ≤ endpointPi9 r.a r.w := Finset.prod_nonneg fun j _ => norm_nonneg _
  have he' : endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval ((15/100*r.a:ℝ):ℂ)‖ ≤
      3/1000 := by
    rw [sub_eq_add_neg,← neg_mul,exp_add] at he
    refine he.trans ?_
    have ht := mul_le_mul (by linarith : 85/100*r.a ≤ 1)
      (mul_le_mul (by linarith [Real.exp_one_lt_d9] : exp 1 ≤ 3)
        (gaussian_drop hs).2 (exp_pos _).le (by norm_num))
      (by positivity) (by norm_num)
    exact ht.trans (by norm_num)
  have hD := mul_le_mul_of_nonneg_right hd (div_nonneg (mul_nonneg hep₀
    (norm_nonneg ((targetPolynomial (r.a:ℂ) r.y).eval ((15/100*r.a:ℝ):ℂ))))
    (by positivity : 0 ≤ (m:ℝ)+1))
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0)] at hD
  refine ⟨0,85/100*r.a,h,15/100*r.a,by positivity,by linarith,hh,
    by unfold h; linarith,by simp,by linarith,?_⟩
  rw [zero_mul,sub_zero,one_mul,show r.a-15/100*r.a=85/100*r.a by ring,
    intervalIntegral.integral_same,zero_add]
  unfold h at *
  linarith only [hi,hb,(gaussian_drop hs).2,hD,he']

end
end Borcea.Residual
