import Borcea.CentralRadialRound
import Borcea.CentralNodes

/-! Every ratio bound applies also at zero by multiplication by x². -/
namespace Borcea.Central.Box
variable {d : Box} {m : ℕ} {r : Residual m}

private theorem ratio_compare {l L x y a A : ℝ} (hl : 0 ≤ l) (hu : l ≤ L)
    (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) (ha : y ≤ a) (hb : a ≤ A)
    (k : ℕ) :
    l*(1-y/a)/(y*(1+y)^k)*x^2 ≤ L*x*(1-x/A)/(1+x)^k := by
  have hp := hy.trans_le ha
  have hp' := hp.trans_le hb
  have hya := sub_nonneg.mpr ((div_le_one hp).mpr ha)
  have hxA : 1-y/a ≤ 1-x/A := sub_le_sub_left (div_le_div₀ hy.le hxy hp hb) _
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = l * (1-y/a) * x * x * (1+x)^k := by ring
    _ ≤ L * (1-x/A) * x * y * (1+y)^k := by
      have hn := hl.trans hu
      have hn' := hya.trans hxA
      gcongr
    _ = _ := by ring

theorem q_with_variance (hd : d.Inside r)
    (hv : val d.variance ≤ radialMoment r.a r.w)
    {y : ℕ} (hy : 0 < y) (hy' : y ≤ d.a) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ val y) :
    Bound r x (val (d.q y)*x^2) := by
  have hy0 : 0 < val y := by unfold val; positivity
  have hya : val y ≤ val d.a := by unfold val; gcongr
  have hxa := hx'.trans (hya.trans hd.a)
  have h₂ : Bound r x ((primitiveMean r.a r.w).re*x*(1-x/r.a)/(1+x)) :=
    radial_second r.positive_degree r.pos r.closed r.sum_norm hx hxa
  have h₀ : Bound r x 0 := h₂.weaken (div_nonneg (mul_nonneg
    (mul_nonneg (mean_nonneg r) hx) (sub_nonneg.mpr ((div_le_one r.pos).mpr hxa))) (by positivity))
  unfold q
  dsimp only
  rw [vmax,vmax,max_mul_of_nonneg _ _ (sq_nonneg _),max_mul_of_nonneg _ _ (sq_nonneg _)]
  apply Bound.max
  · by_cases hp : S/2 ≤ d.l*S/y
    · have h₁ : Bound r x ((primitiveMean r.a r.w).re*x-x^2/2) :=
        radial_first r.positive_degree r.closed hx
      apply h₁.weaken
      have hh : val (d.l*S/y-S/2) = val (d.l*S/y) - 1/2 := by
        unfold val
        rw [Nat.cast_sub hp,sub_div]
        have he : S/2 = 5000000000 := by decide
        rw [he]
        norm_num
      rw [hh,sub_mul]
      have he : val (d.l*S/y)*x^2 ≤ (primitiveMean r.a r.w).re*x := by
        refine le_trans (mul_le_mul_of_nonneg_right (rad_first_round d.l hy) (sq_nonneg _)) ?_
        rw [div_mul_eq_mul_div,div_le_iff₀ hy0,sq,←mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hd.l hx) hx' hx
          (mul_nonneg (mean_nonneg r) hx)
      linarith only [he]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hp),show val 0 = 0 by norm_num [val],zero_mul]
      exact h₀
  apply Bound.max
  · apply h₂.weaken
    refine le_trans (mul_le_mul_of_nonneg_right (rad_second_round d.l hy hy') (sq_nonneg _)) ?_
    simpa only [pow_one] using ratio_compare (vnonneg _) hd.l hx hy0 hx' hya hd.a 1
  · have h₃ : Bound r x (radialMoment r.a r.w*x^2/(2*(1+2*x/3)) +
        (primitiveMean r.a r.w).re*x*(1-x/r.a)/(1+x)^2) :=
      radial_third r.positive_degree r.pos r.closed r.sum_norm hx hxa
    apply h₃.weaken
    refine le_trans (mul_le_mul_of_nonneg_right
      (rad_third_round d.variance d.l hy hy') (sq_nonneg _)) ?_
    rw [add_mul,div_mul_eq_mul_div]
    refine add_le_add ?_ (ratio_compare (vnonneg _) hd.l hx hy0 hx' hya hd.a 2)
    have hv0 := vnonneg d.variance
    have hv1 := hv0.trans hv
    gcongr

end Borcea.Central.Box
