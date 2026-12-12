import Borcea.FarFiniteBounds

/-! The first k factors of a variable separator in Section 4. -/
namespace Borcea.Far.FiniteSplit
noncomputable section
variable {m k h : ℕ} (d : FiniteSplit m k h)

def nearD (i : Fin k) : ℝ := ‖(d.a:ℂ)-d.b i‖

theorem nearD_le (i : Fin k) : d.nearD i ≤ d.T := (d.near i).2
theorem nearD_one (i : Fin k) : 1 ≤ d.nearD i := (d.near i).1
theorem nearD_pos (i : Fin k) : 0 < d.nearD i := zero_lt_one.trans_le (d.nearD_one i)

theorem sum_nearD : (k:ℝ)*d.a - m + d.U ≤ ∑ i, d.nearD i := by
  have he (i : Fin k) : d.a - ‖d.b i‖ ≤ d.nearD i := by
    simpa only [Complex.norm_of_nonneg d.a_nonneg] using norm_sub_norm_le (d.a:ℂ) (d.b i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [U]
  linarith only [h]

theorem H_le : d.H ≤ ∑ i, (d.nearD i-1) := by
  have h i := sub_nonneg.mpr (d.nearD_one i)
  have h₀ := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h i)
  refine max_le (max_le h₀ ?_) ?_
  · rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [d.sum_nearD]
  · unfold J
    split
    · rename_i hhit
      obtain ⟨i,hi⟩ := d.hit hhit
      change d.nearD i = d.T at hi
      rw [one_mul,← hi]
      exact Finset.single_le_sum (f := fun j => d.nearD j-1) (fun j _ => h j) (Finset.mem_univ i)
    · rw [zero_mul]
      exact h₀

theorem y_norm (i : Fin k) : ‖d.y i‖ = ‖d.b i‖/d.nearD i := by
  have he : d.y i = -d.b i/((d.a:ℂ)-d.b i) := by
    unfold y reciprocal8
    have hn : (d.a:ℂ)-d.b i ≠ 0 := norm_pos_iff.mp (d.nearD_pos i)
    field_simp
    ring
  rw [he,norm_div,norm_neg]
  rfl

theorem coeff_nonneg : 0 ≤ d.a/d.T-1 := by
  rw [sub_nonneg,le_div_iff₀ d.T_pos]
  linarith only [d.T_le]

theorem y_refined (i : Fin k) :
    ‖d.y i‖ ≤ ‖d.b i‖ - (d.a/d.T-1)*(d.nearD i-1) := by
  have ht : d.a/d.T-1 ≤ ‖d.b i‖/d.nearD i := by
    rw [le_div_iff₀ (d.nearD_pos i)]
    have hd := mul_le_mul_of_nonneg_left (d.nearD_le i) d.coeff_nonneg
    rw [sub_mul _ _ d.T,div_mul_cancel₀ _ d.T_pos.ne',one_mul] at hd
    exact hd.trans (d.near_lower i)
  have he := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (d.nearD_one i))
  rw [mul_sub (‖d.b i‖/_),div_mul_cancel₀ _ (d.nearD_pos i).ne'] at he
  rw [d.y_norm]
  linarith only [he]

theorem sum_y : ∑ i, ‖d.y i‖ ≤ (k:ℝ)*d.W := by
  by_cases hk : k = 0
  · subst k
    simp
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => d.y_refined i)).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,W,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    U,sub_sub_cancel]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left d.H_le d.coeff_nonneg) _

theorem W_nonneg : 0 ≤ d.W := by
  by_cases hk : k = 0
  · simp [W,hk]
  have hs : 0 ≤ ∑ i, ‖d.y i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  exact nonneg_of_mul_nonneg_right (hs.trans d.sum_y) (by positivity : 0 < (k:ℝ))

end
end Borcea.Far.FiniteSplit
