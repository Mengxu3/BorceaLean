import Borcea.CentralLarge
import Borcea.CentralRadialCode
import Borcea.CentralKernelRound

/-!
# Rounding the improved lower bound for large radii

The input to the division may be truncated to zero. In that case
nonnegativity alone is sufficient.
-/

namespace Borcea.Central.Box
noncomputable section

private theorem round_weight {d : Box} (h : 0 < d.weight) :
    1 < val d.a ∧ val d.weight * val d.b ≤ 1-2*val d.b*val d.r/(1-1/val d.a) := by
  have ha : S < d.a := by
    by_contra he
    simp [weight,he] at h
  have ha' : 1 < val d.a := by
    unfold val
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 10000000000),one_mul]
    unfold S at ha
    exact_mod_cast ha
  have hn : 2*d.b*d.r*d.a ≤ S^2*(d.a-S) := by
    by_contra! he
    simp [weight,ha,Nat.sub_eq_zero_of_le he.le] at h
  have hc : d.weight * (d.b*(d.a-S)) ≤ S^2*(d.a-S) - 2*d.b*d.r*d.a := by
    rw [weight,if_pos ha]
    exact Nat.div_mul_le_self _ _
  have he := (Nat.cast_le (α:=ℝ)).mpr hc
  rw [Nat.cast_sub hn] at he
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha.le] at he
  have hp : 0 < val d.a := zero_lt_one.trans ha'
  have ht : 0 < 1-1/val d.a := sub_pos.mpr ((div_lt_one hp).mpr ha')
  refine ⟨ha',?_⟩
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ ht,
    ← mul_le_mul_iff_left₀ hp,mul_assoc _ (1-1/val d.a),sub_mul 1 (1/val d.a),div_mul_cancel₀ _ hp.ne']
  unfold val
  unfold S at he
  push_cast at he
  linarith only [he]

theorem large_moment {d : Box} {m : ℕ} {r : Residual m} (hd : d.Inside r) :
    val d.weight ≤ (∑ i, ‖reciprocal8 r.a r.w i‖^2)/(m:ℝ) := by
  by_cases h : 0 < d.weight
  · obtain ⟨ha,hw⟩ := round_weight h
    have ha' := ha.trans_le hd.a
    refine le_trans ?_ (r.radial_lower_large ha')
    rw [le_div_iff₀ r.pos]
    apply le_trans ((mul_le_mul_of_nonneg_left hd.b (vnonneg _)).trans hw)
    apply sub_le_sub_left
    have hp := zero_lt_one.trans ha
    have hμ : 0 ≤ (primitiveMean r.a r.w).re := (vnonneg _).trans hd.l
    have hnum := mul_le_mul (mul_le_mul_of_nonneg_left hd.b (by norm_num : (0:ℝ) ≤ 2))
      hd.re hμ (mul_nonneg (by norm_num) (vnonneg _))
    exact div_le_div₀ (by have := r.pos; positivity) hnum
      (sub_pos.mpr ((div_lt_one hp).mpr ha))
      (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hp hd.a) _)
  · rw [Nat.eq_zero_of_not_pos h,val,Nat.cast_zero,zero_div]
    positivity

end
end Borcea.Central.Box
