import Borcea.Coverage
import Borcea.NearGaussian

/-! The unbounded exterior degree range. -/
namespace Borcea.Exterior
open Real Set MeasureTheory
noncomputable section

private theorem exp_ten {z : ℝ} (hz : z ≤ -10) : exp z ≤ 1/1000 := by
  refine (exp_le_exp.mpr hz).trans ?_
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (add_one_le_exp 1) 10
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

private theorem first_segment {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) (1/5), f x ≤ (L*(13/10)) *
      (|x-3/4/√L| * exp (-(L*(7/16))*x^2))) :
    (∫ x in (0:ℝ)..(1/5), f x) ≤ 93/100 := by
  have hc : (0:ℝ) ≤ 1/5 := by norm_num
  by_cases hi : IntervalIntegrable f volume 0 (1/5)
  · have hg : Continuous (fun x : ℝ => (L*(13/10)) *
        (|x-3/4/√L| * exp (-(L*(7/16))*x^2))) := by fun_prop
    have hh := intervalIntegral.integral_mono_on hc hi (hg.intervalIntegrable _ _) hf
    rw [intervalIntegral.integral_const_mul] at hh
    have h := gaussian_shift (by positivity : 0 < L*(7/16))
      (by positivity : 0 ≤ 3/4/√L) hc
    refine hh.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
    have hp := Real.sqrt_pos.mpr hL
    have he : 267/100 ≤ √L * √(π/(L*(7/16))) := by
      rw [← Real.sqrt_mul hL.le, ← mul_div_assoc, mul_div_mul_left _ _ hL.ne',
        Real.le_sqrt (by norm_num) (by positivity)]
      linarith only [Real.pi_gt_d2]
    have hd : L * ((2*(L*(7/16)))⁻¹ - 3/4/√L*(√(π/(L*(7/16)))/2) + (3/4/√L)^2) =
        8/7-3/8*(√L * √(π/(L*(7/16)))) + (3/4)^2 := by
      have ht := Real.sq_sqrt hL.le
      field_simp
      rw [ht]
      ring_nf
      rw [ht]
      ring
    linarith only [he,hd]
  · rw [intervalIntegral.integral_undef hi]
    norm_num

private theorem last_segment {L b : ℝ} (hL : 625 ≤ L) (hb : 1/5 ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (1/5) b, f x ≤ exp (-L*(8/100*x))) :
    L * (∫ x in (1/5:ℝ)..b, f x) ≤ 1/80 := by
  have hp : 0 < L := by linarith
  let c := L*(8/100)
  have hc : 0 < c := by unfold c; positivity
  by_cases hi : IntervalIntegrable f volume (1/5) b
  · have hg : Continuous (fun x : ℝ => exp (-c*x)) := by fun_prop
    have hh : (∫ x in (1/5:ℝ)..b, f x) ≤ ∫ x in (1/5:ℝ)..b, exp (-c*x) := by
      apply intervalIntegral.integral_mono_on hb hi (hg.intervalIntegrable _ _)
      intro x hx
      exact (hf x hx).trans (exp_le_exp.mpr (by unfold c; linarith))
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -exp (-c*y)/c) (exp (-c*x)) x := by
      convert (((hasDerivAt_id' x).const_mul (-c)).exp.neg.div_const c) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hg.intervalIntegrable _ _)] at hh
    have he := exp_ten (z := -c*(1/5)) (by unfold c; linarith)
    rw [← sub_div,le_div_iff₀ hc] at hh
    have h₀ := exp_pos (-c*b)
    unfold c at hh he h₀
    linarith only [he,hh,h₀]
  · rw [intervalIntegral.integral_undef hi]
    norm_num

theorem gaussian {m : ℕ} (r : Residual m) (ha : 2 ≤ r.a) {z : ℝ} (hz : 1/5 ≤ r.a-z)
    {L : ℝ} (hL : L = (m:ℝ)/r.a) (hl : 625 ≤ L)
    (he : endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ ≤ 4/1000*r.a)
    (hf : ∀ x ∈ Icc (0:ℝ) (1/5), ‖endpointF9 r.a r.w x‖ ≤ exp (-L*(7/16*x^2)))
    (hg : ∀ x ∈ Icc (1/5) (r.a-z), ‖endpointF9 r.a r.w x‖ ≤ exp (-L*(8/100*x)))
    (hK : ∀ h ∈ Icc (0:ℝ) (3/100), ∀ x ∈ Icc (0:ℝ) (1/5),
      partsK r.a r.w (1/r.a) h x ≤ L * (13/10))
    (hD : ∀ h ∈ Icc (0:ℝ) (3/100), ‖partsD r.a r.w (1/r.a) h‖ ≤ L*(21/10)) :
    r.IntegralEstimate := by
  have hp := r.pos
  have hs : 0 < L := by linarith
  let h := 3/4/√L
  have hh : h ∈ Icc (0:ℝ) (3/100) := by
    have hv : 25 ≤ √L := by
      rw [Real.le_sqrt (by norm_num) hs.le];linarith
    exact ⟨by unfold h; positivity, (div_le_iff₀ (by positivity : 0 < √L)).mpr (by linarith)⟩
  have ht : 1/r.a*(1/5) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp];linarith
  have hi : (∫ x in (0:ℝ)..(1/5), |x-h| * partsK r.a r.w (1/r.a) h x *
      ‖endpointF9 r.a r.w x‖) ≤ 93/100 := by
    apply first_segment hs
    intro x hx
    have hh' := hf x hx
    rw [show -L*(7/16*x^2) = -(L*(7/16))*x^2 by ring] at hh'
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hK h hh x hx) (abs_nonneg _))
      hh' (norm_nonneg _) (by positivity)).trans ?_
    unfold h
    exact le_of_eq (by ring)
  have hb := (hg (1/5) ⟨le_rfl,hz⟩).trans (exp_ten (by linarith))
  have hc : (1-1/r.a*(1/5))*‖endpointF9 r.a r.w (1/5)‖ ≤ ‖endpointF9 r.a r.w (1/5)‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))
  have he' : L*(endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ /
      ((m:ℝ)+1)) ≤ 4/1000 := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity)) hs.le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ)+1),hL]
    field_simp
    linarith
  have he₀ : 0 ≤ endpointPi9 r.a r.w := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hf₀ := intervalIntegral.integral_nonneg (μ := volume) hz (fun x _ => norm_nonneg (endpointF9 r.a r.w x))
  have hu := mul_le_mul_of_nonneg_right (hD h hh) (add_nonneg hf₀
    (div_nonneg (mul_nonneg he₀ (norm_nonneg ((targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ))))
      (by positivity : 0 ≤ (m:ℝ)+1)))
  refine ⟨1/r.a,1/5,h,z,by norm_num,by norm_num,hh.1,by linarith [hh.2],ht,hz,?_⟩
  linarith only [hi,hb,hc,he',hu,last_segment hl hz hg]

end
end Borcea.Exterior
