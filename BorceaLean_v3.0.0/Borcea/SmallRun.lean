import Borcea.SmallRunCode
import Borcea.SmallMean
import Borcea.WeightedRule

/-! Every remaining configuration in degrees five and six lies in the
closed set covered by the signed quadrature certificates. -/
namespace Borcea.Seven.SmallRun
open Central
variable {m : ℕ} {r : Residual m} {d : Region}

theorem no_skip (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 94/100)
    (hs : skip d = true) : False := by
  have hh : val d.l^2+val d.i^2 ≤
      (primitiveMean r.a r.w).re^2+(primitiveMean r.a r.w).im^2 := by
    have hi := pow_le_pow_left₀ (show 0 ≤ val d.i by unfold val; positivity) hd.i 2
    rw [sq_abs] at hi
    exact add_le_add (pow_le_pow_left₀ (by unfold val;positivity) hd.l _) hi
  have hj := (mul_le_mul hd.a hh (by positivity) r.pos.le).trans r.mean_disk
  have hu := mul_le_mul_of_nonneg_left hd.re (by norm_num : (0:ℝ) ≤ 2)
  have hk := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hk
  simp only [skip,Bool.or_eq_true,decide_eq_true_eq] at hs
  rcases hs with h | h
  · have he : (88360000000000000000:ℝ) < (d.l:ℝ)^2+d.i^2 := by exact_mod_cast h
    unfold val at hh
    linarith only [hh,hk,he]
  · have he : 2*(d.r:ℝ)*10000000000^2 < (d.a:ℝ)*((d.l:ℝ)^2+d.i^2) := by
      unfold S at h
      exact_mod_cast h
    unfold val at hj hu
    linarith only [he,hj,hu]

theorem run_sound
    (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 94/100)
    {t : Run} (h : runcheck d t = true) : False := by
  induction t generalizing d with
  | «omit» => exact no_skip hd hn h
  | leaf b e u ts =>
    rw [runcheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Weighted.contra (d := {d with β := b}) {hd with β := h.1} h.2
  | cutA u v ih jh =>
    simp only [runcheck,Bool.and_eq_true] at h
    rcases le_total r.a (val ((d.a+d.b)/2)) with h₁|h₁
    · exact ih (d := {d with b := (d.a+d.b)/2}) {hd with b := h₁} h.1
    · exact jh (d := {d with a := (d.a+d.b)/2}) {hd with a := h₁} h.2
  | cutL u v ih jh =>
    simp only [runcheck,Bool.and_eq_true] at h
    rcases le_total (primitiveMean r.a r.w).re (val ((d.l+d.r)/2)) with h₁|h₁
    · exact ih (d := {d with r := (d.l+d.r)/2}) {hd with re := h₁} h.1
    · exact jh (d := {d with l := (d.l+d.r)/2}) {hd with l := h₁} h.2
  | cutI u v ih jh =>
    simp only [runcheck,Bool.and_eq_true] at h
    rcases le_total |(primitiveMean r.a r.w).im| (val ((d.i+d.j)/2)) with h₁|h₁
    · exact ih (d := {d with j := (d.i+d.j)/2}) {hd with j := h₁} h.1
    · exact jh (d := {d with i := (d.i+d.j)/2}) {hd with i := h₁} h.2

theorem above_quarter (r : Residual m) (hm : 4 ≤ m) (hu : m ≤ 5) :
    1/4 < r.a := by
  have h := closed_exclusion_power_bound r.positive_degree _ _ 0 1 zero_le_one r.missed
  rw [one_pow,mul_one,r.budget,sub_zero,Complex.norm_of_nonneg r.pos.le] at h
  by_contra! he
  have hl : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ha := r.pos
  have hk : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr hl
  have h' : (m:ℝ)+1 ≤ (((m:ℝ)+1+((m:ℝ)-1)*(1/4))/m)^m := by
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ m)
    gcongr
  interval_cases m <;> norm_num at h'

private theorem mean_bound (r : Residual m) (hm : 4 ≤ m) (hu : m ≤ 5) :
    ‖primitiveMean r.a r.w‖ ≤ 94/100 := by
  have h := r.mean_le_R.trans (r.small_mean_lt hu).le
  rwa [smallThreshold,if_neg (by omega : m ≠ 3)] at h

theorem cover (r : Residual m) (hm : 4 ≤ m) (hu : m ≤ 5) :
    ∃ i : ℕ, 1 ≤ i ∧ i < (if m=4 then 18 else 20) ∧ (initial m i).Fits r := by
  have hn := mean_bound r hm hu
  have ha := above_quarter r hm hu
  have hb : r.a ≤ (if m=4 then (7:ℝ)/2 else 4) := by
    have h := r.outer
    interval_cases m <;> norm_num at h ⊢ <;> linarith
  -- Clamp the top endpoint to the final closed interval when a = 4.
  let i := min ⌊5*r.a⌋₊ 19
  have hi : (i:ℝ) ≤ 5*r.a := by
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hi' : 5*r.a ≤ (i:ℝ)+1 := by
    unfold i
    rcases min_choice ⌊5*r.a⌋₊ 19 with h|h
    · rw [h]
      exact (Nat.lt_floor_add_one _).le
    · rw [h]
      push_cast
      split_ifs at hb <;> linarith
  have hil : 1 ≤ i := by
    have h : (0:ℝ) < i := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast h)
  have hiv : i < (if m=4 then 18 else 20) := by
    split_ifs at hb ⊢
    · exact_mod_cast (show (i:ℝ) < 18 by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (by decide : 19 < 20)
  have hl : 0 ≤ (primitiveMean r.a r.w).re := by
    linarith only [r.mean_disk,mul_nonneg r.pos.le (add_nonneg
      (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]
  refine ⟨i,hil,hiv,?_,?_,?_,?_,?_,?_,rfl,rfl,by change 0 ≤ 15000000000;decide,by omega⟩
  · change val (max 2500000000 (2000000000*i)) ≤ r.a
    rcases max_choice 2500000000 (2000000000*i) with h|h <;>
      rw [h] <;> unfold val <;> push_cast <;> linarith
  · change r.a ≤ val (min (if m=4 then 35000000000 else 40000000000) (2000000000*(i+1)))
    rw [Central.Box.vmin]
    apply le_min
    · split_ifs at hb ⊢ <;> unfold val <;> push_cast <;> linarith
    · unfold val; push_cast;linarith
  · simpa [val,initial] using hl
  · exact ((Complex.re_le_norm _).trans hn).trans (by norm_num [initial,val])
  · simp [val,initial]
  · exact ((Complex.abs_im_le_norm _).trans hn).trans (by norm_num [initial,val])

theorem degree_of_runs (hm : 4 ≤ m) (hu : m ≤ 5)
    (h : ∀ {i}, 1 ≤ i → i < (if m=4 then 18 else 20) → Solved (initial m i)) :
    Residual m → False := by
  intro r
  obtain ⟨i,hi,hj,hd⟩ := cover r hm hu
  obtain ⟨t,ht⟩ := h hi hj
  exact run_sound hd (mean_bound r hm hu) ht

end Borcea.Seven.SmallRun
