import Borcea.MeanRadiusCubic
import Mathlib.Tactic.IntervalCases

/-!
# The two radii for degrees four through six

We compare at the upper endpoint by convexity for the larger radius,
and by homogeneity followed by monotonicity for the smaller radius.
-/
open Real
namespace Borcea
noncomputable section

private theorem two_eval {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH 2 l a = l+a+2*l := by
  rw [show 2=2*0+2 by rfl, meanH_even 0 hl ha, show 2*0=0 by rfl,meanH_zero]
  norm_num

private theorem four_eval {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH 4 l a = (l+a)^2 + (4/3)*l*(l+a+2*l) := by
  rw [show 4=2*1+2 by rfl, meanH_even 1 hl ha, show 2*1=2 by rfl, two_eval hl ha]
  norm_num

private theorem three_bound {l a s D : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hs : 0 < s)
    (h : 4/(2*s) * (s^2 * (l+a+2*l) / 3 + ((l+a)^2 + (4/3)*l*(l+a+2*l))/5) ≤ D) :
    meanH 3 l a ≤ D := by
  have hh := meanH_odd 2 hl ha hs
  rw [show 2+2=4 by rfl, four_eval hl ha, two_eval hl ha] at hh
  norm_num at hh
  exact hh.trans h

private theorem five_bound {l a s D : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hs : 0 < s)
    (h : 6/(2*s) * (s^2 * ((l+a)^2 + (4/3)*l*(l+a+2*l)) / 5 +
      ((l+a)^3 + (6/5)*l*((l+a)^2+(4/3)*l*((l+a)+2*l)))/7) ≤ D) :
    meanH 5 l a ≤ D := by
  have hh := meanH_odd 4 hl ha hs
  rw [show 4+2=6 by rfl, meanH_six hl ha, four_eval hl ha] at hh
  norm_num at hh
  exact hh.trans h

private def maxL (m : ℕ) : ℝ := if m=3 then 10/100 else 12/100

private theorem endpoint {m : ℕ} (hlm : 3 ≤ m) (hum : m ≤ 5) :
    meanH m (maxL m) (1-187/100*maxL m) ≤ 1+8/10*maxL m := by
  interval_cases m
  · exact three_bound (by norm_num [maxL]) (by norm_num [maxL])
      (by norm_num : (0:ℝ) < 7276/10000) (by norm_num [maxL])
  · rw [four_eval (by norm_num [maxL]) (by norm_num [maxL])]
    norm_num [maxL]
  · exact five_bound (by norm_num [maxL]) (by norm_num [maxL])
      (by norm_num : (0:ℝ) < 79/100) (by norm_num [maxL])

private theorem outer_estimate {m : ℕ} (hlm : 3 ≤ m) (hum : m ≤ 5)
    {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ maxL m) :
    meanI m l (1-145/100*l) ≤ 1-65/100*l := by
  have hp : 0 < maxL m := by unfold maxL; split <;> norm_num
  have hh : maxL m ≤ 12/100 := by unfold maxL; split <;> norm_num
  let q := l/maxL m
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : 0 ≤ 1-q := sub_nonneg.mpr ((div_le_one hp).mpr hu)
  have hc := meanH_convex (show 2 ≤ m by omega) (le_refl (0:ℝ)) zero_le_one hp.le
    (show 0 ≤ 1-187/100*maxL m by linarith) hq' hq (by ring)
  have hq₁ : q*maxL m = l := div_mul_cancel₀ _ hp.ne'
  rw [meanH_at_zero, show (1-q)*0+q*maxL m=l by linarith,
    show (1-q)*1+q*(1-187/100*maxL m)=1-187/100*l by linarith] at hc
  have hd : 0 < 1-l := by linarith
  have ha : (1-145/100*l)^2/(1-l) ≤ 1-187/100*l := by
    rw [div_le_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_right (hu.trans hh) hl]
  have hb : meanH m l ((1-145/100*l)^2/(1-l)) ≤ 1+8/10*l := by
    refine (meanH_mono m hl (by positivity) le_rfl ha).trans (hc.trans ?_)
    linarith only [hq₁,mul_le_mul_of_nonneg_left (endpoint hlm hum) hq]
  rw [meanI_eq]
  refine (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-145/100*l)).trans ?_
  linarith [sq_nonneg l]

private theorem homogeneity (m : ℕ) {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH m l (l*a) = (√l)^m * meanH m 1 a := by
  unfold meanH
  rw [mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp
  rw [show l+l*a*v^2 = l*(1+a*v^2) by ring, Real.mul_rpow hl (by positivity),
    show (m:ℝ)/2 = 1/2*(m:ℝ) by ring,Real.rpow_mul hl,
    ← Real.sqrt_eq_rpow,Real.rpow_natCast]

private def smallH (m : ℕ) : ℝ :=
  if m=3 then 5186/1000 else if m=4 then 7167/1000 else 955/100

private theorem small_end {m : ℕ} (hlm : 3 ≤ m) (hum : m ≤ 5) :
    meanH m 1 ((49/100)/(1-maxL m)) ≤ smallH m := by
  interval_cases m
  · exact three_bound zero_le_one (by norm_num [maxL])
      (by norm_num : (0:ℝ) < 1097/1000) (by norm_num [maxL,smallH])
  · rw [four_eval zero_le_one (by norm_num [maxL])]
    norm_num [maxL,smallH]
  · exact five_bound zero_le_one (by norm_num [maxL])
      (by norm_num : (0:ℝ) < 111/100) (by norm_num [maxL,smallH])

private theorem inner_estimate {m : ℕ} (hlm : 3 ≤ m) (hum : m ≤ 5)
    {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ maxL m) :
    meanI m l (7/10*√l) ≤ (if m=3 then 364/1000 else if m=4 then 209/1000 else 97/1000)*l := by
  have hh : maxL m ≤ 12/100 := by unfold maxL; split <;> norm_num
  have hd : 0 < 1-maxL m := by linarith
  have hd' : 0 < 1-l := by linarith
  have h₁ : (49/100)/(1-l) ≤ (49/100)/(1-maxL m) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  have h₂ := (meanH_mono m zero_le_one (by positivity) le_rfl h₁).trans (small_end hlm hum)
  rw [meanI_eq, mul_pow, Real.sq_sqrt hl,
    show (7/10:ℝ)^2*l/(1-l) = l*((49/100)/(1-l)) by ring,homogeneity _ hl (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (√l)^m)) (by positivity : 0 ≤ 7/10*√l)).trans ?_
  rw [show 7/10*√l*((√l)^m*smallH m) = 7/10*smallH m*(√l)^(m+1) by ring]
  interval_cases m
  · rw [show 3+1=2*2 by rfl,pow_mul, Real.sq_sqrt hl]
    norm_num [smallH,maxL] at hu ⊢
    linarith only [hl,mul_le_mul_of_nonneg_right hu hl]
  · rw [show 4+1=2*2+1 by rfl,pow_succ,pow_mul, Real.sq_sqrt hl]
    norm_num [smallH,maxL] at hu ⊢
    have he : √l ≤ 347/1000 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
    linarith only [hl,mul_le_mul_of_nonneg_right hu hl, mul_le_mul_of_nonneg_left he (sq_nonneg l)]
  · rw [show 5+1=2*3 by rfl,pow_mul, Real.sq_sqrt hl]
    norm_num [smallH,maxL] at hu ⊢
    linarith only [hl,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) hl]

/-- Both radial integral bounds in the degree-four through degree-six table. -/
theorem meanI_small {m : ℕ} (hlm : 3 ≤ m) (hum : m ≤ 5)
    {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ if m=3 then 10/100 else 12/100) :
    meanI m l (1-145/100*l) ≤ 1-65/100*l ∧
    meanI m l (7/10*√l) ≤ (if m=3 then 364/1000 else if m=4 then 209/1000 else 97/1000)*l :=
  ⟨outer_estimate hlm hum hl hu,inner_estimate hlm hum hl hu⟩

end
end Borcea
