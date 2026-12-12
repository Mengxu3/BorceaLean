import Borcea.FarFiniteLinear

/-! Direct comparison with a single retained critical factor. -/
namespace Borcea.Far.FiniteSplit
noncomputable section
variable {m h : ℕ} (d : FiniteSplit m 1 h)

theorem y_cost : ‖d.y 0‖ ≤ (m:ℝ)-d.U := by
  have hi := (d.near 0).1
  have hf := primitive_far_factor (a := d.a) (w := d.b) (fun i => (d.near i).1) 0
  rw [y,hf,U,sub_sub_cancel,Fin.sum_univ_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (primitive_reciprocal_le (fun i => (d.near i).1) _)

/-- The zeroth-order approximation here sets only the far factors'
endpoints to zero. The near factor is kept exactly. -/
theorem one_error :
    ‖d.Z - (1+d.y 0 / (m:ℂ))‖ ≤ d.ρ/(1-d.ρ) +
      ((m:ℝ)-d.U)/m * (((1-d.ρ)⁻¹)^2-1) - d.ρ/m := by
  have he : h+1=m := (Nat.add_comm h 1).trans d.size
  have hp : 0 < h := lt_of_lt_of_le (by decide) d.h_three
  have hx : ∑ i, ‖d.x i‖ ≤ (h:ℝ)*d.ρ := by
    rw [ρ,mul_div_cancel₀ _ (by positivity : (h:ℝ) ≠ 0)]
    exact d.sum_x
  let W := (m:ℝ)-d.U
  have hw : 0 ≤ W := (norm_nonneg _).trans d.y_cost
  let f := fun t : ℝ => ∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)
  let g := fun t : ℝ => 1-(t:ℂ)+(t:ℂ)*d.y 0
  have hZ : d.Z = ((m:ℂ)+1)*(∫ t in (0:ℝ)..1, g t*f t) := by
    simp only [Z,f,g,Fin.prod_univ_one]
  have H : ‖∫ t in (0:ℝ)..1, g t*f t-g t*(1-(t:ℂ))^h‖ ≤
      ∫ t in (0:ℝ)..1, (1-t+t*W)*((1-t+t*d.ρ)^h-(1-t)^h) := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      have h₁ : 0 ≤ t := ht.1.le
      have h₂ : t ≤ 1 := ht.2
      have h₃ : 0 ≤ 1-t := sub_nonneg.mpr h₂
      have hv : ‖g t‖ ≤ 1-t+t*W := (unit_bound h₁ h₂ (d.y 0)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left d.y_cost h₁))
      rw [← mul_sub,norm_mul]
      exact mul_le_mul hv (product_gap d.x d.ρ_nonneg hx h₁ h₂) (norm_nonneg _) (by positivity)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  rw [intervalIntegral.integral_sub ((hg.mul hf).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at H
  rw [hZ,← pure_linear he (d.y 0),← mul_sub,degree_norm]
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (m:ℝ)+1)).trans
    (linear_error he d.ρ_nonneg d.ρ_lt_one hw)

end
end Borcea.Far.FiniteSplit
