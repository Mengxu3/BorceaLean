import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-! The absolute first moment of a shifted Gaussian used in §9. -/
open Real MeasureTheory Set
namespace Borcea
noncomputable section

private theorem gaussian_first {c : ℝ} (hc : 0 < c) :
    (∫ x in Ioi (0:ℝ), x * exp (-c*x^2)) = (2*c)⁻¹ := by
  have h := integral_mul_cexp_neg_mul_sq (b := (c:ℂ)) (by simpa using hc)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp,Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_ofNat] using h

theorem gaussian_shift {c h u : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    (∫ x in (0:ℝ)..u, |x-h| * exp (-c*x^2)) ≤
      (2*c)⁻¹ - h*(√(π/c)/2) + h^2 := by
  let f := fun x : ℝ => |x-h| * exp (-c*x^2)
  let g := fun x : ℝ => x*exp (-c*x^2)-h*exp (-c*x^2)
  let p := fun x : ℝ => 2*(h-x)
  let v := (Ioc (0:ℝ) h).indicator p
  have hg : Integrable g :=
    (integrable_mul_exp_neg_mul_sq hc).sub ((integrable_exp_neg_mul_sq hc).const_mul h)
  have hf : Integrable f := by
    have he : f = fun x => |g x| := by
      ext x
      simp only [f,g,← sub_mul,abs_mul,abs_of_pos (exp_pos _)]
    rw [he]
    exact hg.abs
  have hp : Continuous p := by unfold p; fun_prop
  have hv : Integrable v :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h₁ : (∫ x in (0:ℝ)..u, f x) ≤ ∫ x in Ioi (0:ℝ), f x := by
    rw [intervalIntegral.integral_of_le hu]
    refine setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x hx => hx.1)
    change 0 ≤ |x-h| * exp (-c*x^2)
    positivity
  have h₂ : (∫ x in Ioi (0:ℝ), f x) ≤ ∫ x in Ioi (0:ℝ), g x + v x := by
    apply setIntegral_mono_on hf.integrableOn (hg.add hv).integrableOn measurableSet_Ioi
    intro x hx
    change f x ≤ g x + v x
    by_cases he : x ≤ h
    · have hm : x ∈ Ioc (0:ℝ) h := ⟨hx,he⟩
      rw [show v x = p x from indicator_of_mem hm p]
      unfold p g f
      rw [abs_of_nonpos (sub_nonpos.mpr he)]
      have he' : exp (-c*x^2) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg x))
      linarith only [mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr he)]
    · have hm : x ∉ Ioc (0:ℝ) h := fun h => he h.2
      rw [show v x = 0 from indicator_of_notMem hm p]
      unfold g f
      rw [abs_of_nonneg (by linarith : 0 ≤ x-h)]
      exact le_of_eq (by ring)
  have h₃ : (∫ x in Ioi (0:ℝ), v x) = h^2 := by
    unfold v
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) h ⊆ Ioi 0 from fun x hx => hx.1),
      ← intervalIntegral.integral_of_le hh]
    have hd (x : ℝ) : HasDerivAt (fun y => 2*h*y-y^2) (p x) x := by
      convert ((hasDerivAt_id' x).const_mul (2*h)).sub (hasDerivAt_pow 2 x) using 1
      unfold p
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hp.intervalIntegrable _ _)]
    ring
  have h₄ : (∫ x in Ioi (0:ℝ), g x) = (2*c)⁻¹ - h*(√(π/c)/2) := by
    unfold g
    rw [integral_sub (integrable_mul_exp_neg_mul_sq hc).integrableOn
      ((integrable_exp_neg_mul_sq hc).const_mul h).integrableOn,integral_const_mul,
      gaussian_first hc,integral_gaussian_Ioi]
  rw [integral_add hg.integrableOn hv.integrableOn,h₄,h₃] at h₂
  exact h₁.trans h₂

end
end Borcea
