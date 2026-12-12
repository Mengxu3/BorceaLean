import Borcea.FarSplit
import Borcea.Centering

/-!
# Size and variance of the separated factors

The estimate for z uses the chosen near index as the distinguished
one in the sum of distances. Thus it does not require a sorted list.
-/

namespace Borcea.Far.Split
noncomputable section

private theorem norm_factor (a : ℝ) {b : ℂ} (hb : 0 < ‖(a:ℂ)-b‖) :
    ‖1-(a:ℂ)*((a:ℂ)-b)⁻¹‖ = ‖b‖/‖(a:ℂ)-b‖ := by
  have h : 1-(a:ℂ)*((a:ℂ)-b)⁻¹ = -b/((a:ℂ)-b) := by
    field_simp [norm_pos_iff.mp hb]
    ring
  rw [h,norm_div,norm_neg]

variable {m k h : ℕ} (d : Split m k h)

theorem x_le (i : Fin h) : ‖d.x i‖ ≤ ‖d.w i‖/4 := by
  have hi := d.far i
  rw [x,reciprocal8,norm_factor _ (by linarith)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hi

theorem y_le (i : Fin k) : ‖d.y i‖ ≤ ‖d.b i‖ := by
  have hi := (d.near i).1
  rw [y,reciprocal8,norm_factor _ (by linarith)]
  exact div_le_self (norm_nonneg _) hi

theorem sum_x : ∑ i, ‖d.x i‖ ≤ d.ω := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.x_le i)).trans ?_
  simp only [ω, div_eq_mul_inv,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right d.far_cost (by norm_num)

theorem sum_y : ∑ i, ‖d.y i‖ ≤ (k:ℝ)*d.W := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.y_le i)).trans ?_
  by_cases hk : k = 0
  · subst k
    simp
  rw [W,U,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0), sub_sub_cancel]

theorem W_nonneg : 0 ≤ d.W := by
  rw [W,U,sub_sub_cancel]
  positivity

theorem W_le : d.W ≤ m := by
  by_cases hk : k = 0
  · simp [W,hk]
  refine (div_le_self (by rw [U,sub_sub_cancel]; positivity)
    (by exact_mod_cast (show 1 ≤ k by omega) : (1:ℝ) ≤ k)).trans ?_
  exact sub_le_self _ d.U_nonneg

theorem ξ_le : ‖d.ξ‖ ≤ d.ρ := by
  rw [ξ,ρ,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans d.sum_x) (by positivity)

theorem delta_lower : 1-d.ρ ≤ ‖1-d.ξ‖ := by
  have hn := norm_sub_norm_le (1:ℂ) d.ξ
  rw [norm_one] at hn
  exact (sub_le_sub_left d.ξ_le _).trans hn

theorem delta_upper : ‖1-d.ξ‖ ≤ 1+d.ρ := by
  have hn := norm_sub_le (1:ℂ) d.ξ
  rw [norm_one] at hn
  exact hn.trans (add_le_add_left d.ξ_le _)

theorem delta_pos (hm : 80 ≤ m) : 0 < ‖1-d.ξ‖ := by
  linarith [d.ρ_le hm,d.delta_lower]

theorem x_center (hm : 80 ≤ m) : ∑ i, d.x i = (h:ℂ)*d.ξ := by
  have hh : 0 < h := lt_of_lt_of_le (by decide : 0 < 72) (d.h_le hm)
  rw [ξ,mul_div_cancel₀ _ (by exact_mod_cast hh.ne' : (h:ℂ) ≠ 0)]

theorem V_le (hm : 80 ≤ m) : d.V ≤ d.ω^2 := by
  have he := centered_norm_shift12 (fun i => d.x i - d.ξ) d.ξ
    (mean_centered_sum12 d.x d.ξ (d.x_center hm))
  simp only [sub_add_cancel] at he
  calc
    d.V ≤ ∑ i, ‖d.x i‖^2 := by
      rw [he,V]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ (∑ i, ‖d.x i‖)^2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ d.ω^2 := pow_le_pow_left₀ (by positivity) d.sum_x 2

set_option maxHeartbeats 500000 in
private theorem selected_distance (i : Fin k) :
    (k:ℝ)*d.a ≤ ((m:ℝ)-d.U+4*k-3)*‖(d.a:ℂ)-d.b i‖ := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := i.isLt; omega)
  have hi := (d.near i).1
  have ht := Finset.single_le_sum (f := fun j => ‖d.b j‖-(d.a-4))
    (fun j _ => sub_nonneg.mpr (d.near_lower j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hx := norm_sub_norm_le (d.a:ℂ) (d.b i)
  rw [Complex.norm_of_nonneg d.a_nonneg] at hx
  have hs : (0:ℝ) ≤ ∑ j, ‖d.b j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hs' : 0 ≤ (∑ j, ‖d.b j‖)+4*(k:ℝ)-4 := by linarith only [hk,hs]
  have hr := mul_le_mul_of_nonneg_left hi hs'
  rw [U,sub_sub_cancel]
  linarith only [ht,hx,hr]

private theorem radius_loss (hm : 80 ≤ m) (hk : 1 ≤ k) :
    (m:ℝ)-d.U+4*k-3 ≤ (m:ℝ)*(1+(4*(k:ℝ)-3)/80)*‖1-d.ξ‖ := by
  have h₀ : (80:ℝ) ≤ m := by exact_mod_cast hm
  have hk₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : (k:ℝ) ≤ 8 := by exact_mod_cast d.k_le hm
  have hh : 0 < (h:ℝ) := by linarith [d.size_real]
  let A := (m:ℝ)*(1+(4*(k:ℝ)-3)/80)
  have hA : (m:ℝ)+4*k-3 ≤ A := by
    unfold A
    linarith only [mul_nonneg (show 0 ≤ (m:ℝ)-80 by linarith) (show 0 ≤ 4*(k:ℝ)-3 by linarith)]
  have hA' : A ≤ 4*h := by
    unfold A
    linarith [d.size_real,mul_le_mul_of_nonneg_left hk₁ (Nat.cast_nonneg (α:=ℝ) m)]
  have he : 4*(h:ℝ)*d.ρ = d.U := by
    rw [ρ,ω,mul_assoc,mul_div_cancel₀ _ hh.ne']
    ring
  have he' := mul_le_mul_of_nonneg_right hA' d.ρ_nonneg
  rw [he] at he'
  have hn : 0 ≤ A := by linarith
  change _ ≤ A * ‖1-d.ξ‖
  linarith only [hA,he',mul_le_mul_of_nonneg_left d.delta_lower hn]

theorem z_le (hm : 80 ≤ m) (i : Fin k) : ‖d.z i‖ ≤ (m:ℝ)*r k := by
  have h₀ : (80:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 1 ≤ k := by have := i.isLt; omega
  have hk' : 0 < (k:ℝ) := by positivity
  have hd := (d.near i).1
  have hd' : 0 < ‖(d.a:ℂ)-d.b i‖ := by linarith
  have he := d.delta_pos hm
  rw [z,reciprocal8,norm_div,norm_mul,norm_inv,Complex.norm_of_nonneg d.a_nonneg,
    ← div_eq_mul_inv,r,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · rw [div_le_iff₀ he,div_le_iff₀ hd',← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
      le_div_iff₀ hk']
    linarith only [d.selected_distance i,mul_le_mul_of_nonneg_right (d.radius_loss hm hk) hd'.le]
  · refine (div_le_div_of_nonneg_right (div_le_self d.a_nonneg hd) he.le).trans ?_
    rw [div_le_iff₀ he]
    have hh : 3/4 ≤ ‖1-d.ξ‖ := by linarith [d.delta_lower,d.ρ_le hm]
    linarith only [d.outer,h₀,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)]

end
end Borcea.Far.Split
