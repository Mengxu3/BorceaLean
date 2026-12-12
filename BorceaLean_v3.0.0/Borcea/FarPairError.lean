import Borcea.FarPairBounds
import Borcea.FarPath
import Borcea.FarSplitBounds
import Borcea.FarSplitError

/-!
# Integrated interpolation error for the separator at four

This step carries the full variance through both integrations. In the
unbounded range it may subsequently be replaced by the square of ω.
-/

namespace Borcea.Far.Split
noncomputable section
open MeasureTheory
variable {m k h : ℕ} (d : Split m k h)

theorem exp_rate (hm : 80 ≤ m) : (m:ℝ)*H k d.u ≤ (h:ℝ)-2-d.ω := by
  have hm' : 80 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : (m:ℝ)*d.u = d.U := by
    rw [u, mul_div_cancel₀ _ (by linarith : (m:ℝ) ≠ 0)]
  unfold H ω
  linarith only [hs,d.size_real,
    mul_nonneg (show 0 ≤ (m:ℝ)-80 by linarith) (show 0 ≤ (k:ℝ)+2 by positivity)]

theorem integrand_error (hm : 80 ≤ m) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * (∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)) -
      (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * (1-(t:ℂ)+(t:ℂ)*d.ξ)^h‖ ≤
      d.V/2 * (t^2 * (1+d.W*t)^k * Real.exp (-(m:ℝ)*H k d.u*t)) := by
  have hh : 3 ≤ h := le_trans (by decide) (d.h_le hm)
  have hb : ‖(∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)) - (1-(t:ℂ)+(t:ℂ)*d.ξ)^h‖ ≤
      t^2*d.V*Real.exp (-(m:ℝ)*H k d.u*t)/2 := by
    refine product_difference (d.x_center hm) (by omega) ht ?_
    intro θ ha hb i j hij
    refine (omitted_exp (d.x_center hm) hh d.sum_x ht ht' ha hb hij).trans ?_
    rw [Real.exp_le_exp, neg_mul (m:ℝ)]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (d.exp_rate hm)) ht
  have hf : ‖∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)‖ ≤ (1+d.W*t)^k := by
    apply (fixed_bound d.W_nonneg d.sum_y ht ht').trans
    have ht₀ : 0 ≤ 1-t := by linarith
    have hW := d.W_nonneg
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul hf hb (norm_nonneg _) ((norm_nonneg _).trans hf)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem interpolation_error (hm : 80 ≤ m) :
    ‖d.Z-d.Z0‖ ≤ ((m:ℝ)+1)*d.V/2 *
      ∫ t in (0:ℝ)..1, t^2 * (1+d.W*t)^k * Real.exp (-(m:ℝ)*H k d.u*t) := by
  let F (t : ℝ) := (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * ∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)
  let G (t : ℝ) := (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * (1-(t:ℂ)+(t:ℂ)*d.ξ)^h
  let f (t : ℝ) := t^2 * (1+d.W*t)^k * Real.exp (-(m:ℝ)*H k d.u*t)
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have hc : Continuous (fun t => d.V/2*f t) := by unfold f; fun_prop
  have hi : ‖∫ t in (0:ℝ)..1, (F t-G t)‖ ≤ ∫ t in (0:ℝ)..1, d.V/2*f t := by
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hf.sub hg).norm.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    exact fun t ht => d.integrand_error hm ht.1 ht.2
  rw [intervalIntegral.integral_const_mul] at hi
  change ‖((m:ℂ)+1)*(∫ t in (0:ℝ)..1, F t)-((m:ℂ)+1)*(∫ t in (0:ℝ)..1, G t)‖ ≤
    ((m:ℝ)+1)*d.V/2 * ∫ t in (0:ℝ)..1, f t
  have hn : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by
    simpa using Complex.norm_natCast (m+1)
  rw [← mul_sub, norm_mul, hn, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (m:ℝ)+1)).trans_eq (by ring)

end
end Borcea.Far.Split
