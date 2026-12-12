import Borcea.CutoffDecay
import Borcea.CutoffEndpoint
import Borcea.NearGaussianScale
import Borcea.Coverage

/-! An explicit upper degree bound for the central search, obtained by
applying a single shifted Gaussian with the actual energy of the list. -/
open Real MeasureTheory Set
namespace Borcea.Residual
noncomputable section
variable {m : ℕ} (r : Residual m)

theorem cutoff_gaussian_integral (ha : 9/25 ≤ r.a) (he : 0 < r.energy)
    {h : ℝ} (hh : h = 65/100/√r.energy) (hs : h ≤ 15/1000) :
    (∫ x in (0:ℝ)..(12/100), |x-h| * partsK r.a r.w 0 h x*‖endpointF9 r.a r.w x‖) ≤ 78/100 := by
  have hp : 0 ≤ h := by rw [hh]; positivity
  by_cases hi : IntervalIntegrable
      (fun x => |x-h| * partsK r.a r.w 0 h x*‖endpointF9 r.a r.w x‖) volume 0 (12/100)
  · have hg : Continuous (fun x : ℝ => 116/100*r.energy *
        (|x-h| * exp (-(r.energy*(46/100))*x^2))) := by fun_prop
    have hf : ∀ x ∈ Icc (0:ℝ) (12/100),
        |x-h| * partsK r.a r.w 0 h x*‖endpointF9 r.a r.w x‖ ≤
        116/100*r.energy * (|x-h| * exp (-(r.energy*(46/100))*x^2)) := by
      rintro x ⟨hx,hx'⟩
      rw [← mul_assoc,mul_comm (116/100*r.energy)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (r.energy_kernel hx hx' hp hs) (abs_nonneg _))
        (r.cutoff_initial ha hx hx') (norm_nonneg _) (by positivity)
    have hu := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 12/100)
      hi (hg.intervalIntegrable _ _) hf
    refine hu.trans ?_
    rw [intervalIntegral.integral_const_mul,hh]
    exact gaussian_scale he (by norm_num)
  · rw [intervalIntegral.integral_undef hi]
    norm_num

theorem cutoff_gaussian (hm : 12000 ≤ m) (ha : 9/25 ≤ r.a) (hb : r.a ≤ 2)
    (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hl : (primitiveMean r.a r.w).re ≤ 3/5*r.a) : r.IntegralEstimate := by
  have hm' : 12000 ≤ (m:ℝ) := by exact_mod_cast hm
  have he : 3000 ≤ r.energy := by linarith only [hm',r.energy_lower hb]
  have he' : 0 < r.energy := by linarith
  let h := 65/100/√r.energy
  have hh : 0 ≤ h := by unfold h; positivity
  have hs : h ≤ 15/1000 := by
    have hs0 : 50 ≤ √r.energy := (Real.le_sqrt (by norm_num) he'.le).mpr (by linarith)
    unfold h
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hi := r.cutoff_gaussian_integral ha he' (h := h) rfl hs
  have hD : ‖partsD r.a r.w 0 h‖ ≤ (m:ℝ)+1 := by
    have hd := partsD_bound r.positive_degree r.closed hh (by linarith)
      (t:=0) le_rfl (by simp)
    simp only [zero_mul,sub_zero,one_mul,zero_add] at hd
    have h' : h/(1-h) ≤ 1/10 := by rw [div_le_iff₀ (by linarith)];linarith
    have ht : ‖primitiveMean r.a r.w‖ + h/(1-h) ≤ 1 := by linarith only [hu,h']
    exact hd.trans (by linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)])
  let e := exp (-(r.energy*(1/200)))
  have hep : 0 ≤ e := (exp_pos _).le
  have hsmall : ((m:ℝ)+1)*e ≤ 1/100 := r.cutoff_small_exp hb hm
  have hF : ‖endpointF9 r.a r.w (12/100)‖ ≤ 1/100 := by
    refine (r.cutoff_tail ha hb le_rfl (by linarith)).trans ?_
    exact (le_mul_of_one_le_left hep (by linarith : 1 ≤ (m:ℝ)+1)).trans hsmall
  have hx : 12/100 ≤ r.a-6/100 := by linarith
  have ht : (∫ x in (12/100:ℝ)..(r.a-6/100), ‖endpointF9 r.a r.w x‖) ≤ 2*e := by
    have hi' : IntervalIntegrable (fun x => ‖endpointF9 r.a r.w x‖) volume (12/100) (r.a-6/100) := (endpointF_continuous9 r.a r.w).norm.intervalIntegrable (12/100) (r.a-6/100)
    have ht' := intervalIntegral.integral_mono_on hx hi'
      (intervalIntegrable_const (c := e)) (fun _ hz => r.cutoff_tail ha hb hz.1 hz.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_right (by linarith) hep)
  have hpos : 0 < (m:ℝ)+1 := by positivity
  have hlast := mul_le_mul hD (add_le_add ht (div_le_div_of_nonneg_right
      (r.cutoff_endpoint hm ha hb hl) hpos.le))
      (add_nonneg (intervalIntegral.integral_nonneg hx (fun _ _ => norm_nonneg _))
        (div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
          hpos.le)) hpos.le
  rw [mul_add ((m:ℝ)+1),mul_div_cancel₀ _ hpos.ne'] at hlast
  refine ⟨0,12/100,h,6/100,by norm_num,by norm_num,hh,by linarith,by norm_num,hx,?_⟩
  rw [zero_mul,sub_zero,one_mul]
  linarith only [hi,hF,hsmall,hlast]

end
end Borcea.Residual
