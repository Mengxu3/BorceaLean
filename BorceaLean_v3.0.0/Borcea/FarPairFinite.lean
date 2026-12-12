import Borcea.FarPairMoments
import Borcea.FarNear

/-!
# From the chord to the finite-degree interpolation bound

The first integration is along the path replacing the far factors by
their arithmetic mean. The second is along the original primitive.
Neither step needs a nonvanishing condition on an individual factor.
-/
namespace Borcea.Far
open Finset MeasureTheory
noncomputable section
variable {m k h : ℕ}

set_option maxHeartbeats 600000 in
theorem chord_difference {x : Fin h → ℂ} {ξ : ℂ} {ω t : ℝ}
    (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 3 ≤ h)
    (hs : ∑ i, ‖x i‖ ≤ ω) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(∏ i, (1-(t:ℂ)+(t:ℂ)*x i)) - (1-(t:ℂ)+(t:ℂ)*ξ)^h‖ ≤
      t^2*variance x ξ/2 * chordSum h ω (1/(h:ℝ)+variance x ξ/ω^2) t := by
  let q := 1/(h:ℝ)+variance x ξ/ω^2
  let g (θ : ℝ) := 2*θ * mix q (profile h ω t θ 1) (profile h ω t θ 0)
  let K := t^2*variance x ξ/2
  have hcont : Continuous (pairDerivative x ξ t) := by
    unfold pairDerivative omitted factor
    fun_prop
  have hg : Continuous (fun θ => K*g θ) := by
    unfold g mix profile
    fun_prop
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun θ _ => interpolation hc (by omega) t θ) (hcont.intervalIntegrable _ _)
  simp only [factor, Complex.ofReal_zero,Complex.ofReal_one,zero_mul, add_zero, one_mul,
      add_sub_cancel,prod_const,card_univ,Fintype.card_fin] at hd
  have he : ‖∫ θ in (0:ℝ)..1, pairDerivative x ξ t θ‖ ≤
      ∫ θ in (0:ℝ)..1, K*g θ := by
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
    intro θ hθ
    exact (pairDerivative_chord hc hh hs ht ht' hθ.1 hθ.2).trans_eq
      (by unfold K g q; ring)
  rw [hd,intervalIntegral.integral_const_mul] at he
  unfold g at he
  rw [profile_integral] at he
  simpa [K,q] using he

namespace FiniteSplit
variable (d : FiniteSplit m k h)

theorem integrand_error_le {W ω : ℝ} (hW : d.W ≤ W) (hw : d.ω ≤ ω) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * (∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)) -
      (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * (1-(t:ℂ)+(t:ℂ)*d.ξ)^h‖ ≤
      d.V/2 * ((1-t+t*W)^k * t^2 * chordSum h ω (1/(h:ℝ)+d.V/ω^2) t) := by
  have hb := chord_difference d.x_center d.h_three (d.sum_x.trans hw) ht ht'
  have hf := fixed_bound (d.W_nonneg.trans hW) (d.sum_y.trans (mul_le_mul_of_nonneg_left hW (by positivity))) ht ht'
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul hf hb (norm_nonneg _) ((norm_nonneg _).trans hf)).trans_eq
    (by unfold variance V; ring)

set_option maxHeartbeats 800000 in
theorem interpolation_error_le {W ω : ℝ} (hW : d.W ≤ W) (hw : d.ω ≤ ω) :
    ‖d.Z-d.Z0‖ ≤ d.V/2 * errorFactor m k h W ω (1/(h:ℝ)+d.V/ω^2) := by
  let F (t : ℝ) := (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * ∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)
  let G (t : ℝ) := (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * (1-(t:ℂ)+(t:ℂ)*d.ξ)^h
  let f (t : ℝ) := (1-t+t*W)^k * t^2 * chordSum h ω (1/(h:ℝ)+d.V/ω^2) t
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have hc : Continuous (fun t => d.V/2*f t) := by unfold f chordSum; fun_prop
  have hi : ‖∫ t in (0:ℝ)..1, (F t-G t)‖ ≤ ∫ t in (0:ℝ)..1, d.V/2*f t := by
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hf.sub hg).norm.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    exact fun _ ht => d.integrand_error_le hW hw ht.1 ht.2
  rw [intervalIntegral.integral_const_mul] at hi
  rw [← integrated_error_factor d.size d.h_three]
  change ‖((m:ℂ)+1)*(∫ t in (0:ℝ)..1, F t)-((m:ℂ)+1)*(∫ t in (0:ℝ)..1, G t)‖ ≤
    d.V/2 * (((m:ℝ)+1) * ∫ t in (0:ℝ)..1, f t)
  have hn : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by simpa using Complex.norm_natCast (m+1)
  rw [← mul_sub, norm_mul, hn, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (m:ℝ)+1)).trans_eq (by ring)

theorem interpolation_error :
    ‖d.Z-d.Z0‖ ≤ d.V/2 * errorFactor m k h d.W d.ω (1/(h:ℝ)+d.V/d.ω^2) :=
  d.interpolation_error_le le_rfl le_rfl

end FiniteSplit
end
end Borcea.Far
