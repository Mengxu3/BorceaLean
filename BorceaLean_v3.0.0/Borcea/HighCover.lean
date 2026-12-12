import Borcea.HighStart
import Borcea.CentralKernelRound
import Borcea.SevenRegion
import Borcea.LargeMean
import Borcea.FarComplete

/-! Coverage of the remaining radial intervals for degrees 16 to 31. -/

namespace Borcea.Seven.Weighted
open Central
variable {m : ℕ}

/-- The large-degree near-centre estimate excludes radii through 9/25
already for degrees 7 to 31. Bound log(m+1) from below using log x ≤ x−1
at x = 16/(m+1), then use the chord of 16/t on [7,31]. -/
theorem high_lower (r : Residual m) (hm : 6 ≤ m) (hu : m ≤ 30) : 9/25 < r.a := by
  by_contra! ha
  have hp : 1 ≤ ∏ j, ‖(r.a : ℂ) - r.w j‖ := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => zero_le_one) (fun j _ => r.closed j)
  have hl : (m : ℝ) + 1 ≤ ∏ i, ‖(r.a : ℂ) - r.y i‖ := by
    rw [← critical_product_identity (r.a : ℂ) r.y r.w r.factors]
    exact le_mul_of_one_le_right (by positivity) hp
  have hlog := (Real.log_le_iff_le_exp (by positivity)).mpr
    (hl.trans (smallScale_product r.pos ha r.budget r.median.relaxed))
  have ha2 := pow_le_pow_left₀ r.pos.le ha 2
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hu' : (m:ℝ) ≤ 30 := by exact_mod_cast hu
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^4/((m:ℝ)+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
  have hv : (2:ℝ)^4/((m:ℝ)+1) ≤ 16*(37-(m:ℝ))/217 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hu')]
  have ht := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ (3:ℝ)/5*m-5/3 by linarith)
  linarith only [ht,hlog,Real.log_two_gt_d9,h,hv,hu']

private theorem high_cap (r : Residual m) (hm : 15 ≤ m) (hu : m ≤ 30) :
    r.a < val (highCap m) ∧ 5*val (highCap m) ≤ (highCount m:ℝ) := by
  have hh := r.radius_lt (by omega)
  have h₀ : (m:ℝ) ≤ 30 := by exact_mod_cast hu
  unfold outerCut at hh
  unfold highCount highCap val
  split_ifs at hh ⊢ <;> first | omega | (push_cast;constructor <;> linarith)

theorem high_cover (r : Residual m) (hm : 15 ≤ m) (hu : m ≤ 30) :
    ∃ i : ℕ, 1 ≤ i ∧ i < highCount m ∧ (highStart m i).Fits r := by
  have hn := r.primitiveMean_lt (by omega)
  have ha := high_lower r (by omega) hu
  obtain ⟨hb,hcount⟩ := high_cap r hm hu
  let i := ⌊5*r.a⌋₊
  have hi : (i:ℝ) ≤ 5*r.a := Nat.floor_le (by have := r.pos; positivity)
  have hj : 5*r.a < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hil : 1 ≤ i := by
    have hi' : (0:ℝ) < i := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast hi')
  have hiv : i < highCount m := by
    exact_mod_cast (show (i:ℝ) < (highCount m:ℝ) by linarith)
  have hl : 0 ≤ (primitiveMean r.a r.w).re := by
    linarith only [r.mean_disk,mul_nonneg r.pos.le (add_nonneg
      (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]
  refine ⟨i,hil,hiv,?_,?_,?_,?_,?_,?_,rfl,rfl,by change 0 ≤ 15000000000;decide,by omega⟩
  · change val (max 3600000000 (2000000000*i)) ≤ r.a
    rcases max_choice 3600000000 (2000000000*i) with h|h <;>
      rw [h] <;> unfold val <;> push_cast <;> linarith
  · change r.a ≤ val (min (highCap m) (2000000000*(i+1)))
    rw [Central.Box.vmin]
    apply le_min
    · exact hb.le
    · unfold val; push_cast;linarith
  · simpa [val,highStart] using hl
  · exact ((Complex.re_le_norm _).trans hn.le).trans (by norm_num [highStart,val])
  · simp [val,highStart]
  · exact ((Complex.abs_im_le_norm _).trans hn.le).trans (by norm_num [highStart,val])

end Borcea.Seven.Weighted
