import Borcea.FarBridge
import Borcea.FarNear

/-! The connecting segment at a finite separator. The upper bound uses
the mean of the near factors, so no individual upper radius is needed. -/
open Real MeasureTheory
namespace Borcea.Far.FiniteSplit
noncomputable section
variable {m k h : ℕ} (d : FiniteSplit m k h)

private theorem sum_le (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) {δ : ℝ} (hp : 0 < δ)
    (hd : δ ≤ ‖1-d.ξ‖) :
    let p := 1+(t:ℂ)*((1-d.ξ)⁻¹-1)
    ∑ i, ‖1-p+p*d.y i‖ ≤ (k:ℝ)*max d.W ((d.W+d.ρ)/δ) := by
  intro p
  have hn := norm_pos_iff.mp d.delta_pos
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  have hu (i : Fin k) :
      ‖1-p+p*d.y i‖ ≤ (1-t)*‖d.y i‖ + (t/δ)*(‖d.y i‖+d.ρ) := by
    have hr : 1-p+p*d.y i = ((1-t:ℝ):ℂ)*d.y i+(t:ℂ)*((d.y i-d.ξ)/(1-d.ξ)) := by
      unfold p
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      field_simp
      ring
    rw [hr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_div,Complex.norm_of_nonneg h₁,Complex.norm_of_nonneg h₀,
      div_mul_eq_mul_div,← mul_div_assoc]
    have := d.ρ_nonneg
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add le_rfl d.ξ_le)
  refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  let M := max d.W ((d.W+d.ρ)/δ)
  have hA := d.sum_y.trans (mul_le_mul_of_nonneg_left (le_max_left d.W ((d.W+d.ρ)/δ))
    (Nat.cast_nonneg (α := ℝ) k))
  have hB : (∑ i, ‖d.y i‖)+(k:ℝ)*d.ρ ≤ k*(M*δ) := by
    have h := (div_le_iff₀ hp).mp (show (d.W+d.ρ)/δ ≤ M from le_max_right _ _)
    linarith only [d.sum_y,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
  have hC : (t/δ)*((k:ℝ)*(M*δ)) = t*(k*M) := by field_simp
  change _ ≤ k*M
  have ha : ∑ i, ‖d.y i‖ ≤ (k:ℝ)*M := hA
  linarith only [mul_le_mul_of_nonneg_left ha h₁,
    mul_le_mul_of_nonneg_left hB (div_nonneg h₀ hp.le),hC]

private theorem prod_le (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) {δ : ℝ} (hp : 0 < δ)
    (hd : δ ≤ ‖1-d.ξ‖) :
    let p := 1+(t:ℂ)*((1-d.ξ)⁻¹-1)
    ∏ i, ‖1-p+p*d.y i‖ ≤ (max d.W ((d.W+d.ρ)/δ))^k := by
  intro p
  by_cases hk : k = 0
  · subst k
    simp
  refine (amgm_fin_pow (Nat.pos_of_ne_zero hk) _ (fun _ => norm_nonneg _)).trans ?_
  apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)),mul_comm]
  exact d.sum_le t ht hp hd

def Cbound (δ : ℝ) :=
  ((m:ℝ)+1)*d.ρ^(h+1)/(((h:ℝ)+1)*δ)*(max d.W ((d.W+d.ρ)/δ))^k

theorem point_bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) {δ : ℝ} (hp : 0 < δ)
    (hd : δ ≤ ‖1-d.ξ‖) :
    ‖d.connector t‖ ≤ ((max d.W ((d.W+d.ρ)/δ))^k*d.ρ^h*(d.ρ/δ))*(1-t)^h := by
  let v := (1-d.ξ)⁻¹-1
  let p := 1+(t:ℂ)*v
  have hn := norm_pos_iff.mp d.delta_pos
  have he : v = d.ξ/(1-d.ξ) := by
    unfold v
    field_simp
    ring
  have hv : ‖v‖ ≤ d.ρ/δ := by
    rw [he,norm_div]
    exact (div_le_div_of_nonneg_right d.ξ_le d.delta_pos.le).trans (div_le_div_of_nonneg_left d.ρ_nonneg hp hd)
  have hfar : ‖1-p+p*d.ξ‖ ≤ d.ρ*(1-t) := by
    rw [show 1-p+p*d.ξ = d.ξ*((1-t:ℝ):ℂ) by
      unfold p; rw [he,Complex.ofReal_sub,Complex.ofReal_one]; field_simp; ring]
    rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_right d.ξ_le (sub_nonneg.mpr ht.2)
  have ha := d.prod_le t ht hp hd
  change ‖d.pathPoly.eval p * v‖ ≤ _
  rw [d.path_eval, norm_mul,norm_mul,norm_prod,norm_pow]
  have := sub_nonneg.mpr ht.2
  have hr := d.ρ_nonneg
  have hw := d.W_nonneg
  refine (mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hfar h) (by positivity)
    (by positivity)) hv (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by rw [mul_pow d.ρ (1-t)]; ring)

theorem bridge_bound {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ ‖1-d.ξ‖) :
    ‖d.Zstar - d.Z0‖ ≤ d.Cbound δ := by
  let A := (max d.W ((d.W+d.ρ)/δ))^k*d.ρ^h*(d.ρ/δ)
  have hi : ‖∫ t in (0:ℝ)..1, d.connector t‖ ≤ ∫ t in (0:ℝ)..1, A*(1-t)^h := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · exact Filter.Eventually.of_forall (fun t ht => d.point_bound t ⟨ht.1.le,ht.2⟩ hp hd)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hv : (∫ t in (0:ℝ)..1, (1-t)^h) = 1/((h:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^h) (a := 0) (b := 1) 1]
    simp [integral_pow]
  rw [intervalIntegral.integral_const_mul,hv] at hi
  rw [d.connect,degree_norm]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (m:ℝ)+1)).trans_eq ?_
  unfold A Cbound
  rw [pow_succ]
  field_simp

end
end Borcea.Far.FiniteSplit
