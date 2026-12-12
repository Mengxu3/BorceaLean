import Borcea.FarConnector
import Borcea.FarOriginConnector

/-! In the uniform large-degree range, the cost bounds each of the at
most eight near factors separately. The equal far factors supply decay. -/
open Real MeasureTheory
namespace Borcea.Far.Split
noncomputable section
variable {m k h : ℕ} (d : Split m k h)

theorem connector_point (hm : 80 ≤ m) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖d.connector t‖ ≤ (((4/3)*((m:ℝ)+1/4))^k*(1/4)^h*(1/3))*(1-t)^h := by
  let v := (1-d.ξ)⁻¹-1
  let p := 1+(t:ℂ)*v
  have he : v = d.ξ/(1-d.ξ) := by
    have hn := norm_pos_iff.mp (d.delta_pos hm)
    unfold v
    field_simp
    ring
  have hv : ‖v‖ ≤ 1/3 := by
    rw [he,norm_div,div_le_iff₀ (d.delta_pos hm)]
    linarith [d.ξ_le,d.ρ_le hm,d.delta_lower]
  have ht' : ‖(t:ℂ)*v‖ ≤ 1/3 := by
    rw [norm_mul,Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  have hp : ‖p‖ ≤ 4/3 := by
    have hn := norm_add_le (1:ℂ) ((t:ℂ)*v)
    rw [norm_one] at hn
    exact hn.trans (by linarith)
  have hnear (i) : ‖1-p+p*d.y i‖ ≤ (4/3)*((m:ℝ)+1/4) := by
    have hb : ‖d.b i‖ ≤ (m:ℝ) := by
      have ht₁ := Finset.single_le_sum (f := fun i => ‖d.b i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      linarith [d.budget, show 0 ≤ ∑ i, ‖d.w i‖ by positivity]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,show 1-p = -((t:ℂ)*v) by unfold p; ring,norm_neg]
    linarith only [ht', mul_le_mul hp ((d.y_le i).trans hb) (norm_nonneg _) (by norm_num)]
  have hfar : ‖1-p+p*d.ξ‖ ≤ (1/4)*(1-t) := by
    have hn := norm_pos_iff.mp (d.delta_pos hm)
    rw [show 1-p+p*d.ξ = d.ξ*((1-t:ℝ):ℂ) by
      unfold p; rw [he,Complex.ofReal_sub,Complex.ofReal_one]; field_simp; ring]
    rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_right (d.ξ_le.trans (d.ρ_le hm)) (sub_nonneg.mpr ht.2)
  have ha : ∏ i, ‖1-p+p*d.y i‖ ≤ ((4/3)*((m:ℝ)+1/4))^k := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hnear i)
  change ‖d.pathPoly.eval p * v‖ ≤ _
  rw [d.path_eval, norm_mul,norm_mul,norm_prod,norm_pow]
  refine (mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hfar h) (by positivity)
    (by positivity)) hv (norm_nonneg _) ?_).trans ?_
  · have := sub_nonneg.mpr ht.2
    positivity
  · exact le_of_eq (by rw [mul_pow (1/4:ℝ) (1-t)]; ring)

private theorem reverse_power (h : ℕ) :
    (∫ t in (0:ℝ)..1, (1-t)^h) = 1/((h:ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^h) (a := 0) (b := 1) 1]
  simp [integral_pow]

theorem connector_bound (hm : 80 ≤ m) : ‖d.Zstar - d.Z0‖ < 1/10000 := by
  have h₁ : (80:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ := d.size_real
  have h₃ : (k:ℝ) ≤ 8 := by exact_mod_cast d.k_le hm
  have h₄ : 0 < (m:ℝ)-7 := by linarith
  let A := ((4/3)*((m:ℝ)+1/4))^k*(1/4)^h*(1/3)
  have hi : ‖∫ t in (0:ℝ)..1, d.connector t‖ ≤ ∫ t in (0:ℝ)..1, A*(1-t)^h := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · exact Filter.Eventually.of_forall (fun t ht => d.connector_point hm t ⟨ht.1.le,ht.2⟩)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul,reverse_power] at hi
  rw [d.connect hm,degree_norm]
  have hr := one_div_le_one_div_of_le h₄ (by linarith : (m:ℝ)-7 ≤ (h:ℝ)+1)
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hr
    (show 0 ≤ A by unfold A; positivity))) (show (0:ℝ) ≤ m+1 by positivity)).trans ?_)
    (farC_large hm (d.k_le hm) d.size)
  unfold A
  exact le_of_eq (by rw [pow_succ]; ring)

end
end Borcea.Far.Split
