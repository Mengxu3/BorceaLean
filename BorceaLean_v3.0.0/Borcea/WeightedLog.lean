import Borcea.WeightedRectangle
import Borcea.WeightedMoments

/-! # Integrated rectangle and disk from the critical radii -/

namespace Borcea
open Set MeasureTheory
noncomputable section
variable {m : ℕ} {a x y : ℝ} {w : Fin m → ℂ}

private theorem weighted_scalar (hm : 0 < m)
    (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hx : 0 ≤ x) (hx' : x < 1)
    (T : ℂ →L[ℝ] ℝ) :
    (a-x)*(1-x^2) * T (partsD a w 0 x) -
      (m:ℝ)*(a*T (primitiveMean a w)-x^2*T 1) =
      x*T (weightedError a w x) := by
  have he : ((a-x)*(1-x^2)) • partsD a w 0 x -
      (m:ℝ) • (a • primitiveMean a w - (x^2) • (1:ℂ)) =
      x • weightedError a w x := by
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_one,Complex.ofReal_natCast,mul_one]
    exact weighted_identity hm hd hx hx'
  simpa only [map_sub,map_smul,smul_eq_mul] using congrArg T he

private theorem weighted_projection (hm : 0 < m) (ha : 1 < a)
    (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hy : 0 ≤ y) (hy' : y < 1)
    (T : ℂ →L[ℝ] ℝ) (k : ℝ)
    (hk : ∀ x ∈ Icc 0 y, T (weightedError a w x) ≤ (m:ℝ)*k) :
    -T (primitiveLog a w y) ≤ (m:ℝ)*
      (a*T (primitiveMean a w)*weightedJ 0 a y - T 1*weightedJ 2 a y + k*weightedJ 1 a y) := by
  have hh := partsD_integrable hd hy hy'
  have h0 := (weightedJ_integrable ha hy hy' 0).const_mul (a*T (primitiveMean a w))
  have h2 := (weightedJ_integrable ha hy hy' 2).const_mul (T 1)
  have h1 := (weightedJ_integrable ha hy hy' 1).const_mul k
  have hT : IntervalIntegrable (fun x => T (partsD a w 0 x)) volume 0 y :=
    ⟨T.integrable_comp hh.1,T.integrable_comp hh.2⟩
  rw [primitiveLog_integral hd hy hy',map_neg,neg_neg,← T.intervalIntegral_comp_comm hh]
  unfold weightedJ
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub h0 h2,
    ← intervalIntegral.integral_add (h0.sub h2) h1,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hy hT (((h0.sub h2).add h1).const_mul _)
  intro x hx
  have hp := weightedJ_pos_denom ha hy' hx
  have he := weighted_scalar hm hd hx.1 (hx.2.trans_lt hy') T
  have ht := mul_le_mul_of_nonneg_left (hk x hx) hx.1
  simp only [pow_zero,pow_one,← mul_div_assoc,← sub_div,← add_div]
  rw [le_div_iff₀ hp]
  linarith only [he,ht]

theorem primitiveLog_rectangle (hm : 0 < m) (ha : 1 < a)
    (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hw : (∑ i, ‖w i‖) ≤ (m:ℝ))
    (hy : 0 ≤ y) (hy' : y < 1) :
    let μ := primitiveMean a w
    (m:ℝ)*(weightedJ 2 a y-a*μ.re*weightedJ 0 a y-rectK₀ a μ*weightedJ 1 a y)
      ≤ (primitiveLog a w y).re ∧
    (m:ℝ)*(a*μ.im*weightedJ 0 a y-weightedJ 1 a y) ≤ -(primitiveLog a w y).im ∧
    -(primitiveLog a w y).im ≤ (m:ℝ)*
      (a*μ.im*weightedJ 0 a y+rectK₁ a μ*weightedJ 1 a y) := by
  intro μ
  have hb x (hx : x ∈ Icc 0 y) := weighted_rectangle hm ha hd hw hx.1 (hx.2.trans_lt hy')
  have hr := weighted_projection hm ha hd hy hy' Complex.reCLM (rectK₀ a μ)
    (fun x hx => (hb x hx).1)
  have hi := weighted_projection hm ha hd hy hy' Complex.imCLM (rectK₁ a μ)
    (fun x hx => (hb x hx).2)
  have hl := weighted_projection hm ha hd hy hy' (-Complex.imCLM) 1 (by
    intro x hx
    rw [mul_one]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans
      ((weighted_error_le hd hx.1 (hx.2.trans_lt hy')).trans hw)))
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.one_re,Complex.one_im,
    ContinuousLinearMap.neg_apply] at hr hi hl
  unfold μ at *
  exact ⟨by linarith only [hr],by linarith only [hl],by linarith only [hi]⟩

private theorem weighted_center (m : ℕ) (μ : ℂ) (ha : 1 < a) (hy : 0 ≤ y) (hy' : y < 1) :
    (∫ x in (0:ℝ)..y,
      ((m:ℂ)*((a:ℂ)*μ-(x:ℂ)^2))/(((a:ℂ)-x)*(1-(x:ℂ)^2))) =
      (m:ℂ)*((a:ℂ)*μ*(weightedJ 0 a y:ℂ)-(weightedJ 2 a y:ℂ)) := by
  have h (j : ℕ) : IntervalIntegrable
      (fun x => ((x^j/((a-x)*(1-x^2)):ℝ):ℂ)) volume 0 y :=
    ⟨Complex.ofRealCLM.integrable_comp (weightedJ_integrable ha hy hy' j).1,
     Complex.ofRealCLM.integrable_comp (weightedJ_integrable ha hy hy' j).2⟩
  unfold weightedJ
  rw [← intervalIntegral.integral_ofReal,← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((h 0).const_mul ((a:ℂ)*μ)) (h 2), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  push_cast
  simp only [pow_zero, ← mul_div_assoc, mul_one, ← sub_div]

theorem primitiveLog_second_disk (hm : 0 < m) (ha : 1 < a)
    (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hw : (∑ i, ‖w i‖) ≤ (m:ℝ))
    (hy : 0 ≤ y) (hy' : y < 1) (R : ℝ) (hR : (m:ℝ)*weightedJ 1 a y ≤ R) :
    let μ := primitiveMean a w
    let H := (m:ℝ)*(weightedJ 2 a y-a*μ.re*weightedJ 0 a y)+R
    let A := (m:ℝ)*(a*μ.im*weightedJ 0 a y)
    ‖primitiveLog a w y - ⟨H-R,-A⟩‖ ≤ R := by
  intro μ H A
  have he := primitiveLog_weighted hm ha hd hw hy hy'
  rw [weighted_center m μ ha hy hy'] at he
  have hv : (∫ x in (0:ℝ)..y, (m:ℝ)*x/((a-x)*(1-x^2))) = (m:ℝ)*weightedJ 1 a y := by
    unfold weightedJ
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [pow_one,mul_div_assoc]
  rw [hv] at he
  have hc : (⟨H-R,-A⟩ : ℂ) =
      -((m:ℂ)*((a:ℂ)*μ*(weightedJ 0 a y:ℂ)-(weightedJ 2 a y:ℂ))) := by
    apply Complex.ext <;> simp [H,A]
    ring
  rw [hc,sub_neg_eq_add]
  exact he.trans hR
end
end Borcea
