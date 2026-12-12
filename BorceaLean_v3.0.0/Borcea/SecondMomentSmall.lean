import Borcea.MeanCoeffSmall
import Borcea.MeanRadiusCubic

/-!
# Two columns of the first-moment table in degrees four to six

We bound the constant coefficient error and the integral to the
offset separately. The derivative bound at radius 0.7√l is checked
after squaring, so that only integer powers remain.
-/
open Real
namespace Borcea
noncomputable section
namespace SmallDegree

private theorem price {R l L r q : ℝ} (hR : 0 < R) (he : l = 1-R^2)
    (hl : 0 ≤ l) (ht : l ≤ L) (hu : L < 1) (hr : 0 < r) (h₁ : r^2 ≤ 1-L)
    (hq : 0 ≤ q) (h₂ : L/(1-L) ≤ q^2) :
    let s := (1-R^2)/R^2
    2*(1/R-1)^2 ≤ (2*L/(r*(1+r))^2)*l ∧
    s*√s ≤ (q/(1-L))*l ∧ s^2 ≤ (L/(1-L)^2)*l ∧ s^2*√s ≤ (q*L/(1-L)^2)*l := by
  intro s
  have hL := hl.trans ht
  have hp : 0 < 1-L := by linarith
  have ha : 1-L ≤ R^2 := by linarith
  have hb : r ≤ R := le_of_sq_le_sq (h₁.trans ha) hR.le
  have hs : 0 ≤ s := div_nonneg (by linarith) (sq_nonneg _)
  have hd : s ≤ l/(1-L) := by
    unfold s
    rw [← he]
    exact div_le_div_of_nonneg_left hl hp ha
  have hv : √s ≤ q := by
    rw [Real.sqrt_le_iff]
    exact ⟨hq, hd.trans ((div_le_div_of_nonneg_right ht hp.le).trans h₂)⟩
  have hw : s^2 ≤ (L/(1-L)^2)*l := by
    refine (pow_le_pow_left₀ hs hd 2).trans ?_
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine ⟨?_,?_,hw,?_⟩
  · have hκ : 1/R-1 = l/(R*(1+R)) := by rw [he]; field_simp; ring
    have hle : r*(1+r) ≤ R*(1+R) :=
      mul_le_mul hb (by linarith) (by positivity) (by positivity)
    rw [hκ, div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity)
      (pow_le_pow_left₀ (by positivity) hle 2)
  · refine (mul_le_mul hd hv (sqrt_nonneg _) (by positivity)).trans_eq ?_
    ring
  · refine (mul_le_mul hw hv (sqrt_nonneg _) (by positivity)).trans_eq ?_
    ring

private theorem j_bound (m : ℕ) (hm : 1 ≤ m) {l L c : ℝ} (hl : 0 ≤ l) (ht : l ≤ L)
    (hu : L < 1) (hc : 0 ≤ c) (hx : L^(m-1)*(1+(7/10)^2/(1-L))^m ≤ c^2) :
    (l+(7/10*√l)^2/(1-l))^((m:ℝ)/2) ≤ c*√l := by
  have hL := hl.trans ht
  have hp : 0 < 1-L := by linarith
  have hq : 0 < 1-l := by linarith
  have hu' : 1+(7/10)^2/(1-l) ≤ 1+(7/10)^2/(1-L) :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hp (by linarith))
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show (m:ℝ)/2*(↑(2:ℕ):ℝ) = m by push_cast; ring,
    Real.rpow_natCast, mul_pow c, mul_pow (7/10:ℝ), Real.sq_sqrt hl,
    show l+(7/10)^2*l/(1-l) = l*(1+(7/10)^2/(1-l)) by ring, mul_pow,
    show l^m = l^(m-1)*l by rw [← pow_succ, Nat.sub_add_cancel hm], mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (pow_le_pow_left₀ hl ht _)
    (pow_le_pow_left₀ (by positivity) hu' _) (by positivity) (pow_nonneg (hl.trans ht) _)).trans hx) hl

private theorem two {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH 2 l a = (l+a)+2*l := by
  rw [show 2=2*0+2 by rfl, meanH_even 0 hl ha, show 2*0=0 by rfl, meanH_zero]
  norm_num

private theorem four {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH 4 l a = (l+a)^2 + (4/3)*l*((l+a)+2*l) := by
  rw [show 4=2*1+2 by rfl, meanH_even 1 hl ha, show 2*1=2 by rfl, two hl ha]
  norm_num

private theorem diagonal (m : ℕ) {l L : ℝ} (hl : 0 ≤ l) (ht : l ≤ L) (hu : L < 1) :
    meanI m l l ≤ l * meanH m L (L^2/(1-L)) := by
  rw [meanI_eq]
  have hd : 0 < 1-l := by linarith
  exact mul_le_mul_of_nonneg_left (meanH_mono m hl (by positivity) ht
    (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hl ht _) (by linarith) (by linarith))) hl

private theorem H3 :
    meanH 3 (10/100) ((10/100)^2/(1-10/100)) ≤ 134/1000 := by
  have h := meanH_odd 2 (by norm_num : (0:ℝ) ≤ 10/100)
    (by norm_num : (0:ℝ) ≤ (10/100)^2/(1-10/100)) (by norm_num : (0:ℝ) < 322/1000)
  rw [show 2+2=4 by rfl, two (by norm_num) (by norm_num), four (by norm_num) (by norm_num)] at h
  exact h.trans (by norm_num)

private theorem H4 :
    meanH 4 (12/100) ((12/100)^2/(1-12/100)) ≤ 789/10000 := by
  rw [four (by norm_num) (by norm_num)]
  norm_num

private theorem H5 :
    meanH 5 (12/100) ((12/100)^2/(1-12/100)) ≤ 34/1000 := by
  have h := meanH_odd 4 (by norm_num : (0:ℝ) ≤ 12/100)
    (by norm_num : (0:ℝ) ≤ (12/100)^2/(1-12/100)) (by norm_num : (0:ℝ) < 355/1000)
  rw [show 4+2=6 by rfl, four (by norm_num) (by norm_num), meanH_six (by norm_num) (by norm_num)] at h
  exact h.trans (by norm_num)

end SmallDegree
open SmallDegree

/-- The first and last columns of the first-moment table of Section 3. -/
theorem smallE_and_J {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 5) {R l : ℝ}
    (hR : 0 < R) (he : l = 1-R^2) (hl : 0 ≤ l)
    (ht : l ≤ if m = 3 then 10/100 else 12/100) :
    smallE m R + meanI m l l ≤
      (if m = 3 then 563/1000 else if m = 4 then 550/1000 else 459/1000)*l ∧
    (l+(7/10*√l)^2/(1-l))^((m:ℝ)/2) ≤
      (if m = 3 then 192/1000 else if m = 4 then 101/1000 else 44/1000)*√l := by
  interval_cases m
  · simp only [smallE, if_true] at ht ⊢
    obtain ⟨hκ,h₃,_,_⟩ := price hR he hl ht (by norm_num)
      (by norm_num : (0:ℝ) < 94868/100000) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
    have hi := (diagonal 3 hl ht (by norm_num)).trans (mul_le_mul_of_nonneg_left H3 hl)
    exact ⟨by linarith only [hκ,h₃,hi,hl],
      j_bound 3 (by decide) hl ht (by norm_num) (by norm_num) (by norm_num)⟩
  · simp only [smallE, if_true, if_neg (by decide : ¬(4:ℕ) = 3)] at ht ⊢
    obtain ⟨hκ,h₃,h₄,_⟩ := price hR he hl ht (by norm_num)
      (by norm_num : (0:ℝ) < 93808/100000) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 36928/100000) (by norm_num)
    have hi := (diagonal 4 hl ht (by norm_num)).trans (mul_le_mul_of_nonneg_left H4 hl)
    exact ⟨by linarith only [hκ,h₃,h₄,hi,hl],
      j_bound 4 (by decide) hl ht (by norm_num) (by norm_num) (by norm_num)⟩
  · simp only [smallE, if_neg (by decide : ¬(5:ℕ) = 3), if_neg (by decide : ¬(5:ℕ) = 4)] at ht ⊢
    obtain ⟨hκ,h₃,h₄,h₅⟩ := price hR he hl ht (by norm_num)
      (by norm_num : (0:ℝ) < 93808/100000) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 36928/100000) (by norm_num)
    have hi := (diagonal 5 hl ht (by norm_num)).trans (mul_le_mul_of_nonneg_left H5 hl)
    exact ⟨by linarith only [hκ,h₃,h₄,h₅,hi,hl],
      j_bound 5 (by decide) hl ht (by norm_num) (by norm_num) (by norm_num)⟩

end
end Borcea
