import Borcea.CentralBox
import Borcea.CentralKernelCode
import Borcea.NearExp

/-! # Rounding lemmas for central kernels -/

namespace Borcea.Central.Box
noncomputable section

theorem vnonneg (n : ℕ) : 0 ≤ val n := by unfold val; positivity

theorem vadd (x y : ℕ) : val (x+y) = val x + val y := by
  unfold val; push_cast; ring

theorem vmin (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (show val x ≤ val y by unfold val;gcongr)]
  · rw [min_eq_right h,min_eq_right (show val y ≤ val x by unfold val;gcongr)]

theorem vmax (x y : ℕ) : val (max x y) = max (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (show val x ≤ val y by unfold val;gcongr)]
  · rw [max_eq_left h,max_eq_left (show val y ≤ val x by unfold val;gcongr)]

theorem sub_cast_upper (x y : ℕ) : (x:ℝ)-y ≤ ((x-y:ℕ):ℝ) := by
  rcases le_total x y with h|h
  · exact (sub_nonpos.mpr (by exact_mod_cast h : (x:ℝ) ≤ y)).trans (Nat.cast_nonneg _)
  · exact (Nat.cast_sub h).symm.le

theorem vquo (p q : ℕ) (hq : 0 < q) :
    (p:ℝ)/q/10000000000 ≤ val (p/q+1) :=
  div_le_div_of_nonneg_right (Near.div_upper _ _ hq) (by norm_num)

private theorem root_pos (n : ℕ) {z : ℕ} (hz : 0 < z) (k : ℕ) : 0 < rootSteps n z k := by
  cases k with
  | zero => exact hz
  | succ k => exact Nat.succ_pos _

private theorem root_sq (n : ℕ) {z : ℕ} (hz : 0 < z) (k : ℕ) :
    (n:ℝ) ≤ (rootSteps n z (k+1):ℝ)^2 := by
  let u := rootSteps n z k
  have hu : 0 < u := root_pos n hz k
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hupp := Near.div_upper (u*u+n) (2*u) (by positivity)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at hupp
  change (n:ℝ) ≤ (((u*u+n)/(2*u)+1:ℕ):ℝ)^2
  linarith only [hupp, sq_nonneg ((u:ℝ) - (((u*u+n)/(2*u)+1:ℕ):ℝ))]

theorem hyp_sq (x y : ℕ) : val x^2+val y^2 ≤ val (hyp x y)^2 := by
  have h := root_sq (x*x+y*y) (show 0 < x+y+1 by omega) 3
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h
  unfold val hyp
  linarith only [h]

theorem hyp_norm {z : ℂ} {x y : ℕ} (hx : |z.re| ≤ val x) (hy : |z.im| ≤ val y) :
    ‖z‖ ≤ val (hyp x y) := by
  apply le_of_sq_le_sq _ (vnonneg _)
  refine le_trans ?_ (hyp_sq _ _)
  rw [Complex.sq_norm,Complex.normSq_apply, ← sq, ← sq, ← sq_abs z.re, ← sq_abs z.im]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx 2) (pow_le_pow_left₀ (abs_nonneg _) hy 2)

variable {m : ℕ} {r : Residual m} {d : Box}

theorem imax_bound (hd : d.Inside r) :
    |(primitiveMean r.a r.w).im| ≤ val d.imax := by
  let μ := primitiveMean r.a r.w
  have ha : 0 < d.a := lt_of_lt_of_le (by norm_num) hd.amin
  have ha' : 0 < (d.a:ℝ) := by exact_mod_cast ha
  have hl₀ := vnonneg d.l
  have hl : val d.l ^2 ≤ μ.re ^2 := pow_le_pow_left₀ hl₀ hd.l 2
  have hs : μ.re^2+μ.im^2 ≤ (9/10)^2 := by
    have hh : ‖μ‖^2 ≤ (9/10)^2 := pow_le_pow_left₀ (norm_nonneg _) hd.norm 2
    rw [Complex.sq_norm,Complex.normSq_apply] at hh
    simpa only [sq] using hh
  have ht : μ.re^2+μ.im^2 ≤ (((2*d.r*S*S/d.a+1:ℕ):ℝ))/(10000000000^2) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (Near.div_upper (2*d.r*S*S) d.a ha) (by norm_num))
    rw [← div_mul_eq_div_div, le_div_iff₀ (by positivity)]
    have h := (mul_le_mul_of_nonneg_right hd.a
      (show 0 ≤ μ.re^2+μ.im^2 by positivity)).trans r.mean_disk
    change val d.a*(μ.re^2+μ.im^2) ≤ 2*μ.re at h
    have he : μ.re ≤ val d.r := hd.re
    unfold val at h he
    unfold S
    push_cast
    linarith only [h,he]
  let n := min 81000000000000000000 (2*d.r*S*S/d.a+1)-d.l*d.l
  have h₁ : μ.im^2 ≤ (n:ℝ)/10000000000^2 := by
    unfold n
    refine le_trans ?_ (div_le_div_of_nonneg_right (sub_cast_upper _ _) (by norm_num))
    rw [sub_div, Nat.cast_mul, Nat.cast_min, ← min_div_div_right (by norm_num : (0:ℝ) ≤ 10000000000^2)]
    unfold val at hl
    rw [le_sub_iff_add_le]
    apply le_min
    · push_cast; linarith only [hs,hl]
    · linarith only [ht,hl]
  have h₂ : (n:ℝ) ≤ (d.imax:ℝ)^2 := by
    change (n:ℝ) ≤ ((if n=0 then 0 else rootSteps n S 20:ℕ):ℝ)^2
    split
    · simp [‹n = 0›]
    · exact root_sq n (by decide : 0 < S) 19
  apply le_of_sq_le_sq _ (vnonneg _)
  rw [sq_abs, val, div_pow]
  exact h₁.trans (div_le_div_of_nonneg_right h₂ (by norm_num))

end
end Borcea.Central.Box
