import Borcea.FarNear

/-!
# Two radii for the retained factors, Section 4

The largest near distance has a separate estimate. It uses the endpoint
condition when the cut is above the lower threshold.
-/

namespace Borcea.Far.FiniteSplit
noncomputable section
variable {m k h : ℕ} (d : FiniteSplit m k h)

theorem D_one : 1 ≤ d.D := le_max_left _ _

theorem D_pos : 0 < d.D := zero_lt_one.trans_le d.D_one

theorem E_ge : d.D ≤ d.E := le_trans (le_max_left _ _) (le_max_left _ _)

theorem E_pos : 0 < d.E := d.D_pos.trans_le d.E_ge

theorem D_le (i : Fin k) : d.D ≤ d.nearD i := by
  refine max_le (d.nearD_one i) ?_
  have ht := Finset.single_le_sum (f := fun j => d.T-d.nearD j)
    (fun j _ => sub_nonneg.mpr (d.nearD_le j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  linarith only [ht,d.sum_nearD]

theorem E_le (i : Fin k) (hi : ∀ j, j ≤ i) : d.E ≤ d.nearD i := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := i.isLt; omega)
  have he (j : Fin k) : d.nearD j ≤ d.nearD i := d.ordered j i (hi j)
  refine max_le (max_le (d.D_le i) ?_) ?_
  · have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he j)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    rw [sub_le_comm,le_div_iff₀ hk]
    linarith only [ht,d.sum_nearD]
  · unfold J
    split
    · rename_i hh
      obtain ⟨j,hj⟩ := d.hit hh
      change d.nearD j = d.T at hj
      rw [one_mul, ← hj]
      exact he j
    · rw [zero_mul]
      exact (d.nearD_pos i).le

theorem D_ratio (hk : 0 < k) :
    d.a/d.D ≤ ((m:ℝ)+1-d.U+(k-1:ℝ)*d.T)/k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 0 ≤ (m:ℝ)-d.U := by rw [U,sub_sub_cancel]; positivity
  have hc := add_nonneg hm (mul_nonneg (sub_nonneg.mpr hk') d.T_pos.le)
  have hD : (k:ℝ)*d.a-m+d.U-(k-1:ℝ)*d.T ≤ d.D := le_max_right _ _
  rw [div_le_div_iff₀ d.D_pos (by positivity)]
  linarith only [hD,mul_le_mul_of_nonneg_left d.D_one hc]

theorem z_norm (i : Fin k) : ‖d.z i‖ = d.a/d.nearD i/‖1-d.ξ‖ := by
  rw [z,reciprocal8,norm_div,norm_mul,norm_inv,Complex.norm_of_nonneg d.a_nonneg,
    ← div_eq_mul_inv,nearD]

theorem z_le_R {δ : ℝ} (hδ : 0 < δ) (he : δ ≤ ‖1-d.ξ‖) (i : Fin k) :
    ‖d.z i‖ ≤ d.R δ := by
  have hk : 0 < k := by have := i.isLt; omega
  have ha := d.a_nonneg
  have hb := d.nearD_pos i
  rw [d.z_norm,R]
  refine (div_le_div_of_nonneg_left (by positivity) hδ he).trans ?_
  exact div_le_div_of_nonneg_right
    ((div_le_div_of_nonneg_left ha d.D_pos (d.D_le i)).trans
      (le_min le_rfl (d.D_ratio hk))) hδ.le

theorem z_le_S {δ : ℝ} (hδ : 0 < δ) (he : δ ≤ ‖1-d.ξ‖) (i : Fin k) (hi : ∀ j, j ≤ i) :
    ‖d.z i‖ ≤ d.S δ := by
  apply le_min (d.z_le_R hδ he i)
  rw [d.z_norm,div_div]
  exact div_le_div_of_nonneg_left d.a_nonneg (mul_pos d.E_pos hδ)
    (mul_le_mul (d.E_le i hi) he hδ.le (d.nearD_pos i).le)

theorem z_last {δ : ℝ} (hδ : 0 < δ) (he : δ ≤ ‖1-d.ξ‖) (hk : 0 < k) :
    ‖d.z ⟨k-1,by omega⟩‖ ≤ d.S δ :=
  d.z_le_S hδ he _ (fun j => show j.val ≤ k-1 by omega)

end
end Borcea.Far.FiniteSplit
