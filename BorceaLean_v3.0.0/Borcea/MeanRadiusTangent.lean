import Borcea.MeanRadiusCubic

/-! # Three integral estimates in the small-deficit case of §2 -/
open Set MeasureTheory Real
namespace Borcea
noncomputable section
variable {m : ℕ} {l : ℝ}

/-- Integral needed to move the center from zero to l. -/
theorem meanI_diag (hm : 6 ≤ m) (hl : 0 < l) (hu : l ≤ 19/100) :
    meanI m l l < 62/1000*l := by
  have hd : 0 < 1-l := by linarith
  have ha : l^2/(1-l) ≤ (19/81)*l := by
    rw [div_le_iff₀ hd]
    nlinarith
  rw [meanI_eq, mul_comm (62/1000:ℝ) l]
  apply mul_lt_mul_of_pos_left _ hl
  refine ((meanH_mono m hl.le (by positivity) le_rfl ha).trans
    (meanH_reduce hm hl.le (by positivity) (by linarith))).trans_lt ?_
  refine (meanH_mono 6 hl.le (by positivity) hu
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 19/81))).trans_lt ?_
  rw [meanH_six (by norm_num) (by norm_num)]
  norm_num

/-- Integral needed for the smaller disk. -/
theorem meanI_half (hm : 6 ≤ m) (hl : 0 < l) (hu : l ≤ 19/100) :
    meanI m l (√l/2) < 76/1000*l := by
  have hd : 0 < 1-l := by linarith
  have ha : (√l/2)^2/(1-l) ≤ (25/81)*l := by
    rw [div_le_iff₀ hd, div_pow, sq_sqrt hl.le]
    nlinarith
  have hs : √l ≤ 436/1000 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  rw [meanI_eq]
  have ht := (meanH_mono m hl.le (by positivity) le_rfl ha).trans
    (meanH_reduce hm hl.le (by positivity) (by linarith))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ √l/2))
  rw [meanH_six hl.le (by positivity)]
  have hh : √l*l^3 ≤ 436/1000 * (19/100)^2 * l := by
    rw [mul_assoc (436/1000:ℝ)]
    rw [show l^3=l^2*l by ring]
    exact mul_le_mul hs (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hu 2) hl.le) (by positivity) (by norm_num)
  linarith only [hh,hl]

private theorem outer_endpoint (hm : 6 ≤ m) :
    meanH m (19/100) (7017/10000) ≤ 1 := by
  have hs : meanH 6 (19/100) (7017/10000) ≤ 964/1000 := by
    rw [meanH_six (by norm_num) (by norm_num)]
    norm_num
  have he : meanH 8 (19/100) (7017/10000) ≤ 85/100 := by
    rw [show 8=2*3+2 by rfl, meanH_even 3 (by norm_num) (by norm_num),
      show 2*3=6 by rfl]
    norm_num
    linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 6
    · subst m; linarith
    by_cases h' : m = 7
    · subst m
      have ho := meanH_odd 6 (by norm_num : (0:ℝ) ≤ 19/100)
        (by norm_num : (0:ℝ) ≤ 7017/10000) (by norm_num : (0:ℝ) < 1)
      norm_num at ho
      linarith
    obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
    have hi := ih n (by omega) (by omega)
    rw [meanH_rec n (by norm_num) (by norm_num)]
    have hn : 6 ≤ (n:ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
    have hp : (19/100+7017/10000:ℝ)^(((n:ℝ)+2)/2) ≤ (19/100+7017/10000:ℝ)^4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by push_cast; linarith)
    have hq : ((n:ℝ)+2)/((n:ℝ)+1) ≤ 8/7 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hq' := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ ((n:ℝ)+2)/((n:ℝ)+1)*(19/100) by positivity)
    linarith only [hp,hq,hq']

/-- Integral needed to exclude all roots from the larger disk. -/
theorem meanI_outer (hm : 6 ≤ m) (hl : 0 < l) (hu : l ≤ 19/100) :
    meanI m l (1-13/10*l) ≤ 1-13/10*l := by
  let q := l/(19/100)
  have hq : 0 ≤ q := by unfold q; positivity
  have hp : 0 ≤ 1-q := by unfold q; linarith
  have h := meanH_convex (show 2 ≤ m by omega) (le_refl (0:ℝ)) zero_le_one
    (by norm_num : (0:ℝ) ≤ 19/100) (by norm_num : (0:ℝ) ≤ 7017/10000)
    hp hq (by ring)
  rw [meanH_at_zero, show (1-q)*0+q*(19/100)=l by unfold q; ring,
    show (1-q)*1+q*(7017/10000)=1-157/100*l by unfold q; ring] at h
  have hd : 0 < 1-l := by linarith
  have ha : (1-13/10*l)^2/(1-l) ≤ 1-157/100*l := by
    rw [div_le_iff₀ hd]; nlinarith
  rw [meanI_eq]
  apply mul_le_of_le_one_right (by linarith)
  refine (meanH_mono m hl.le (by positivity) le_rfl ha).trans (h.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (outer_endpoint hm) hq]

end
end Borcea
