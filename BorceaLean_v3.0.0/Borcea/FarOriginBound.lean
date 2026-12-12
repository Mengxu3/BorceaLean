import Borcea.FarOrigin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The upper estimate for the primitive from §4

Use the chord of log between 1 and the cutoff directly. Thus the
monotonicity of the variable endpoint expression is unnecessary.
-/
open MeasureTheory Real Set
namespace Borcea
noncomputable section
variable {m : ℕ}

private theorem chord_log {x R t : ℝ} (ht : 2 < t) (hR : 0 ≤ R)
    (hx : 1 ≤ x) (ha : t-R ≤ x) :
    (1-R/(t-1))*log t ≤ log x := by
  have h : 0 < t-1 := by linarith
  have ht' : 0 < t := by linarith
  have hs : 0 ≤ R/(t-1) := by positivity
  by_cases he : 0 ≤ 1-R/(t-1)
  · have hc := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1:ℝ) ∈ Ioi (0:ℝ) from Set.mem_Ioi.mpr zero_lt_one)
      (show t ∈ Ioi (0:ℝ) from Set.mem_Ioi.mpr ht') hs he (by ring)
    simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at hc
    rw [show R/(t-1)+(1-R/(t-1))*t=t-R by field_simp; ring] at hc
    exact hc.trans (log_le_log (by rw [sub_nonneg,div_le_iff₀ h] at he; linarith) ha)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) (log_nonneg (by linarith))).trans
      (log_nonneg hx)

namespace Residual
variable (r : Residual m)

/-- The same normalization as the integral on the unit interval in §4. -/
theorem farZ_norm : ‖farZ r.a r.w‖ = endpointPi9 r.a r.w * ∏ i, ‖r.y i‖ := by
  have h := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (endpointF9 r.a r.w) r.pos.ne'
  rw [zero_mul, one_mul] at h
  have he : (∫ t in (0:ℝ)..1, ∏ j, (1-(t:ℂ)*(r.a:ℂ)*reciprocal8 r.a r.w j)) =
      r.a⁻¹ • ∫ x in (0:ℝ)..r.a, endpointF9 r.a r.w x := by
    simpa only [endpointF9,Complex.ofReal_mul] using h
  rw [farZ,degree_norm,he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr r.pos.le),
    mul_left_comm]
  have hp := primitive_norm r.factors r.closed 0
  rw [sub_zero, Complex.ofReal_zero, target_eval_product9, norm_mul, norm_prod] at hp
  simp only [zero_sub,norm_neg,Complex.norm_of_nonneg r.pos.le] at hp
  rw [hp]
  field_simp [r.pos.ne']

/-- The lower bound on the critical distance product using the compression budget. -/
theorem far_product {a₀ : ℝ} (h : 2 < a₀) (ha : a₀ ≤ r.a) :
    a₀^⌊(m:ℝ)*(a₀-2)/(a₀-1)⌋₊ ≤ ∏ j, ‖(r.a:ℂ)-r.w j‖ := by
  have hd : 0 < a₀-1 := by linarith
  have hv : 0 < a₀ := by linarith
  have ht : 0 ≤ a₀-2 := by linarith
  have hp (j : Fin m) := zero_lt_one.trans_le (r.closed j)
  rw [← Real.log_le_log_iff (by positivity) (Finset.prod_pos fun j _ => hp j),
    Real.log_pow, Real.log_prod _ _ (fun j _ => (hp j).ne')]
  have hlog (j : Fin m) : (1-‖r.w j‖/(a₀-1))*log a₀ ≤ log ‖(r.a:ℂ)-r.w j‖ := by
    apply chord_log h (norm_nonneg _) (r.closed j)
    apply le_trans (sub_le_sub ha (le_refl _))
    simpa only [Complex.norm_of_nonneg r.pos.le] using norm_sub_norm_le (r.a:ℂ) (r.w j)
  refine le_trans ?_ (Finset.sum_le_sum (fun j _ => hlog j))
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
  refine (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*(a₀-2)/(a₀-1))).trans ?_
  calc
    _ = (m:ℝ) - m/(a₀-1) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right r.sum_norm hd.le) _

/-- The estimate M before splitting off the closest critical points. -/
theorem far_origin (hm : 6 ≤ m) {a₀ : ℝ} (h : 2 < a₀) (ha : a₀ ≤ r.a) :
    ‖farZ r.a r.w‖ ≤ farM m a₀ := by
  have hp : 0 < m := by omega
  have hv : 0 < a₀ := by linarith
  rw [r.farZ_norm, endpointPi_eq_inv9, farM]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
  · simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (r.far_product h ha)
  refine (amgm_fin_pow hp (fun i => ‖r.y i‖) (fun i => norm_nonneg _)).trans ?_
  have hb := r.budget
  simp only [totalBudget,otherBudget,sub_zero,Complex.norm_of_nonneg r.pos.le] at hb
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (by linarith) (Nat.cast_nonneg m)) m

end Residual

/-- At m ≥ 80, even the fourth power of the lower cutoff suffices. -/
theorem farM_large (hm : 80 ≤ m) : farM m ((m:ℝ)/6) < 1/10000 := by
  have hn : (80:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have he : 4 ≤ ⌊(m:ℝ)*(m/6-2)/(m/6-1)⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith : 0 < (m:ℝ)/6-1)]
    push_cast
    nlinarith
  have hv : (13:ℝ)^4 ≤ ((m:ℝ)/6)^⌊(m:ℝ)*(m/6-2)/(m/6-1)⌋₊ :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : 13 ≤ (m:ℝ)/6) 4).trans
      (pow_le_pow_right₀ (by linarith) he)
  have hx : (((m:ℝ)+1)-m/6)/m ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  rw [farM]
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (div_nonneg (by linarith) hp.le) hx)).trans_lt ?_
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (lt_of_lt_of_le (by norm_num) hv)

theorem Residual.far_origin_large (r : Residual m) (hm : 80 ≤ m) (ha : (m:ℝ)/6 ≤ r.a) :
    ‖farZ r.a r.w‖ < 1/10000 := by
  have h : 80 ≤ (m:ℝ) := by exact_mod_cast hm
  exact (r.far_origin (by omega) (by linarith) ha).trans_lt (farM_large hm)

end
end Borcea
