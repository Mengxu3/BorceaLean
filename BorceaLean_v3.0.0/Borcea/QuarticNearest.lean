import Borcea.AngleConfigProof

/-! The closed version of the nearby-zero argument uses strictness
of the boundary estimate at any fixed point. -/
namespace Borcea.Small.Quartic
open Finset

private theorem nearby {m : ℕ} {a : ℂ} {y : Fin m → ℂ} (hm : 0 < m) (hdeg : 3 ≤ m)
    (hb : totalBudget a y 0 = (m:ℝ)+1) (hout : 2*‖a‖ ≤ (m:ℝ)+3)
    (hd : ∀ z, Critical a y z → 1 ≤ ‖z-a‖) :
    ∃ i, ‖a-y i‖ ≤ 2 := by
  by_contra! hsep
  have hsum : ‖a‖ + ∑ i, ‖y i‖ = (m : ℝ) + 1 := by
    simpa [totalBudget, otherBudget] using hb
  have ha : 1 < ‖a‖ := by
    by_contra! h
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
    have hs := sum_lt_sum_of_nonempty hn
      (fun i _ => show 2 - ‖a‖ < ‖y i‖ by linarith only [norm_sub_le a (y i), hsep i])
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith only [hs, hsum, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]

  have hy : ∃ i, y i ≠ 0 := by
    by_contra! he
    simp only [he,norm_zero,Finset.sum_const_zero] at hsum
    linarith only [hsum,hout,show (3:ℝ) ≤ m by exact_mod_cast hdeg]
  have hl (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) : 1 < ‖a - w - y i‖ := by
    rw [sub_right_comm]
    linarith only [hw, hsep i, norm_sub_norm_le (a - y i) w]
  have hne (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) : a - w - y i ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans (hl w hw i))
  let S (w : ℂ) := ∑ i, y i / (a - w - y i)
  let F (w : ℂ) := a - w * S w
  have hf (w : ℂ) (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ F w := by
    have ds : DifferentiableAt ℂ S w := by
      apply DifferentiableAt.fun_sum
      intro i _
      exact (differentiableAt_const _).div
        (((differentiableAt_const _).sub differentiableAt_fun_id).sub_const (y i)) (hne w hw i)
    exact (differentiableAt_const _).sub (differentiableAt_fun_id.mul ds)
  have hb' (w : ℂ) (hw : ‖w‖ = 1) : ‖F w‖ < (m : ℝ) + 1 := by
    apply lt_of_le_of_lt (norm_sub_le a (w * S w))
    rw [norm_mul, hw, one_mul, ← hsum]
    apply add_lt_add_left
    refine lt_of_le_of_lt (norm_sum_le _ _) (sum_lt_sum ?_ ?_)
    · intro i _
      rw [norm_div]
      exact div_le_self (norm_nonneg _) (hl w hw.le i).le
    · obtain ⟨i, hi⟩ := hy
      refine ⟨i, mem_univ i, ?_⟩
      rw [norm_div]
      exact div_lt_self (norm_pos_iff.mpr hi) (hl w hw.le i)
  obtain ⟨w, hw, he⟩ := disk_zero_of_boundary hf hb'
  have hn : a - w ≠ 0 := sub_ne_zero.mpr (by intro h'; rw [h'] at ha; exact ha.not_ge hw)

  have hcrit := critical_from_disk_zero a w y (hne w hw) hn he
  have hw' : 1 ≤ ‖w‖ := by simpa using hd _ hcrit
  have hw1 := le_antisymm hw hw'
  have h := hb' w hw1
  rw [he,norm_mul,hw1,mul_one,Complex.norm_of_nonneg (by positivity)] at h
  exact lt_irrefl _ h

private theorem three {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x ≤ 2) (hs : y+z ≤ 4+x) :
    7/6 ≤ x⁻¹+y⁻¹+z⁻¹ := by
  have aux (u : ℝ) (hu : 0 < u) : (6-u)/9 ≤ u⁻¹ := by
    rw [← one_div,le_div_iff₀ hu]
    linarith only [sq_nonneg (u-3)]
  have hx' : 1/2 ≤ x⁻¹ := by rw [← one_div x,le_div_iff₀ hx];linarith
  linarith only [aux y hy,aux z hz,h,hs,hx']

theorem sum_lower (r : Residual 3) (hy : ∀ i, 1 ≤ ‖(r.a:ℂ)-r.y i‖) :
    7/6 ≤ ‖(r.a:ℂ)-r.y 0‖⁻¹+‖(r.a:ℂ)-r.y 1‖⁻¹+‖(r.a:ℂ)-r.y 2‖⁻¹ := by
  have hout : 2*‖(r.a:ℂ)‖ ≤ ((3:ℕ):ℝ)+3 := by
    rw [Complex.norm_of_nonneg r.pos.le];exact r.outer
  obtain ⟨i,hi⟩ := nearby r.positive_degree r.degree r.budget hout r.missed
  have hb := r.budget
  simp only [totalBudget,otherBudget,sub_zero,Fin.sum_univ_three,Nat.cast_ofNat] at hb
  have hl (j : Fin 3) := norm_sub_norm_le (r.a:ℂ) (r.y j)
  have hu (j : Fin 3) := norm_sub_le (r.a:ℂ) (r.y j)
  have hp (j : Fin 3) := zero_lt_one.trans_le (hy j)
  fin_cases i
  · exact three (hp 0) (hp 1) (hp 2) hi (by linarith only [hb,hl 0,hu 1,hu 2])
  · rw [add_comm ‖(r.a:ℂ)-r.y 0‖⁻¹]
    exact three (hp 1) (hp 0) (hp 2) hi (by linarith only [hb,hl 1,hu 0,hu 2])
  · rw [add_comm _ ‖(r.a:ℂ)-r.y 2‖⁻¹,← add_assoc]
    exact three (hp 2) (hp 0) (hp 1) hi (by linarith only [hb,hl 2,hu 0,hu 1])
end Borcea.Small.Quartic
