import Borcea.OffsetBounds

/-! Integration to any point of the two disks in Section 2. -/
open Polynomial Real MeasureTheory
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

theorem disk (hm : 0 < m) {l r : ℝ} (h₀ : 0 ≤ l) (hl : l < 1)
    (ht : (1-l)*d.energy ≤ l) (hr : 0 < r) {z : ℂ} (hz : ‖z-(l:ℂ)‖ ≤ r) :
    ‖d.P.eval z - d.P.eval (l:ℂ)‖ ≤ meanI m l r := by
  let u := (z-(l:ℂ))/(r:ℂ)
  have hu : ‖u‖ ≤ 1 := by
    rw [show u = _ from rfl, norm_div,Complex.norm_of_nonneg hr.le,div_le_one hr]
    exact hz
  let f (v : ℂ) := (l:ℂ)+v*u
  let g (v : ℝ) := d.P.derivative.eval (f v)*u
  have hc : Continuous g := by
    unfold g f
    exact (d.P.derivative.continuous.comp (by fun_prop : Continuous (fun v : ℝ => (l:ℂ)+(v:ℂ)*u))).mul continuous_const
  have hd (v : ℝ) : HasDerivAt (fun t : ℝ => d.P.eval (f t)) (g v) v := by
    have hf : HasDerivAt f u (v:ℂ) := by
      simpa [f] using ((hasDerivAt_id' (v:ℂ)).mul_const u).const_add (l:ℂ)
    exact ((d.P.hasDerivAt (f v)).comp (v:ℂ) hf).comp_ofReal
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 r)
  have hfr : f r = z := by
    unfold f u
    rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
    ring
  rw [hfr,Complex.ofReal_zero,show f 0 = (l:ℂ) by simp [f]] at he
  rw [← he,meanI,← intervalIntegral.integral_const_mul]
  have h1 := sub_pos.mpr hl
  apply intervalIntegral.norm_integral_le_of_norm_le hr.le
  · refine Filter.Eventually.of_forall fun v hv => ?_
    have hv' : 0 ≤ v := hv.1.le
    have hs : ‖f v-(l:ℂ)‖ ≤ v := by
      unfold f
      rw [add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg hv']
      exact mul_le_of_le_one_right hv' hu
    unfold g
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans ((d.deriv_bound hm h₀ hl ht _).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (add_le_add_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs 2) h1.le) _)
      (by positivity)) (by positivity)
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by positivity)))

theorem at_center (hm : 0 < m) {l : ℝ} (h₀ : 0 < l) (hl : l < 1)
    (ht : (1-l)*d.energy ≤ l) :
    ‖d.P.eval 0‖ - meanI m l l ≤ ‖d.P.eval (l:ℂ)‖ := by
  have he := d.disk hm h₀.le hl ht h₀ (z := 0) (by simp [abs_of_pos h₀])
  linarith [norm_sub_norm_le (d.P.eval 0) (d.P.eval (l:ℂ))]

theorem root_gap (hm : 0 < m) {l r : ℝ} (h₀ : 0 ≤ l) (hl : l < 1)
    (ht : (1-l)*d.energy ≤ l) (hr : 0 < r)
    (hb : meanI m l r < ‖d.P.eval (l:ℂ)‖) (i : Fin (m+1)) :
    r < ‖d.X i-(l:ℂ)‖ := by
  by_contra! h
  have he := d.disk hm h₀ hl ht hr h
  have hz : d.P.eval (d.X i) = 0 := by
    rw [d.factors,eval_mul,eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  rw [hz,zero_sub,norm_neg] at he
  exact (not_le.mpr hb) he

theorem product_gap (hm : 0 < m) {l r : ℝ} (h₀ : 0 ≤ l) (hl : l < 1)
    (ht : (1-l)*d.energy ≤ l) (hr : 0 < r)
    (hb : meanI m l r + d.mass < ‖d.P.eval (l:ℂ)‖)
    (p : ℂ) (hz : ‖p-(l:ℂ)‖ ≤ r) : d.R^(m+1) < ∏ i, ‖p-d.X i‖ := by
  have he := d.disk hm h₀ hl ht hr hz
  rw [norm_sub_rev] at he
  have ht' : d.mass < ‖d.P.eval p‖ := by
    linarith [norm_sub_norm_le (d.P.eval (l:ℂ)) (d.P.eval p)]
  simp only [mass, d.factors, eval_mul,eval_prod,eval_sub,eval_X,eval_C,norm_mul,norm_prod] at ht'
  rw [mul_comm] at ht'
  exact lt_of_mul_lt_mul_left ht' (norm_nonneg _)

theorem center_gap (hm : 0 < m) {l r : ℝ} (h₀ : 0 ≤ l) (hl : l < 1)
    (ht : (1-l)*d.energy ≤ l) (hr : 0 < r)
    (hb : meanI m l r + d.mass < ‖d.P.eval (l:ℂ)‖) : r < ‖d.z-(l:ℂ)‖ := by
  by_contra! h
  have hp := d.product_gap hm h₀ hl ht hr hb d.z h
  have he := amgm_fin_pow (Nat.succ_pos m) (fun i => ‖d.z-d.X i‖) (fun _ => norm_nonneg _)
  apply (not_le.mpr hp)
  apply le_trans he
  apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _)) (Nat.cast_nonneg _))
  rw [Nat.cast_succ,div_le_iff₀ (by positivity : 0 < (m:ℝ)+1),mul_comm]
  simpa only [norm_sub_rev d.z] using d.costs

end
end Borcea.Offset
