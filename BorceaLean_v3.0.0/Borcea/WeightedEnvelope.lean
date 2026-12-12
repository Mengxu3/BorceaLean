import Borcea.WeightedBands
import Borcea.SevenNode

/-! A single directed rounding argument for both disks. -/
namespace Borcea.Seven.Weighted
open Central Central.Box Real

variable {m : ℕ} {d : Region} {r : Residual m} {b : Band} {j M : ℕ}

private theorem low (m x y : ℕ) : val (m*x*y/S) ≤ m*val x*val y := by
  refine (rad_floor _ _ (by decide : 0 < S)).trans_eq ?_
  unfold val S
  push_cast
  ring

private theorem high (m x y : ℕ) : m*val x*val y ≤ val (m*x*y/S+1) := by
  refine le_trans ?_ (vquo _ _ (by decide : 0 < S))
  unfold val S
  push_cast
  exact le_of_eq (by ring)

private theorem vmul (m n : ℕ) : val (m*n) = m*val n := by
  unfold val
  push_cast
  ring

private theorem vsub (x y : ℕ) : val x-val y ≤ val (x-y) := by
  unfold val
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (sub_cast_upper _ _) (by norm_num)

private theorem phase_bound (hd : d.Fits r) {t : ℝ} (hl : val b.low ≤ t) (hh : t ≤ val b.high)
    {w : ℂ} (hv : |w.im+(m:ℝ)*t*(primitiveMean r.a r.w).im| ≤ (m:ℝ)*val b.rad) :
    |d.angle r + w.im| ≤ val (b.theta d) := by
  apply le_trans (phase_abs (β:=val d.β) (t:=(m:ℝ)*t)
    (l:=(m:ℝ)*val d.i*val b.low) (h:=(m:ℝ)*val d.j*val b.high) _ _ hv)
  · rw [Band.theta,hd.M,vadd,vmax,vmul m b.rad]
    exact add_le_add (max_le_max
      ((sub_le_sub_left (low _ _ _) _).trans (vsub _ _))
      ((sub_le_sub_right (high _ _ _) _).trans (vsub _ _))) le_rfl
  · rw [mul_right_comm (m:ℝ) t]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd.i (Nat.cast_nonneg m)) hl
      (vnonneg _) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  · rw [mul_right_comm (m:ℝ) t]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd.j (Nat.cast_nonneg m)) hh
      ((vnonneg _).trans hl) (mul_nonneg (Nat.cast_nonneg _) (vnonneg _))

private theorem modulus_bound (hd : d.Fits r) {t u x : ℝ}
    (hl : val b.low ≤ t) (hh : t ≤ val b.high)
    (ha : val b.lower ≤ u) (hb : u ≤ val b.upper)
    (hx : |x-(m:ℝ)*(u-t*(primitiveMean r.a r.w).re)| ≤ (m:ℝ)*val b.rad)
    (hM : exp x ≤ val M) :
    val (b.modulusLo d) ≤ exp x ∧ exp x ≤ val (b.modulusHi d M) ∧ b.modulusHi d M ≤ M := by
  have hr : m*(primitiveMean r.a r.w).re*t ≤ val (m*d.r*b.high/S+1) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hd.re (Nat.cast_nonneg m)) hh
      ((vnonneg _).trans hl) (mul_nonneg (Nat.cast_nonneg _) (vnonneg _))).trans (high _ _ _)
  have hL : val (m*d.l*b.low/S) ≤ m*(primitiveMean r.a r.w).re*t :=
    (low _ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hd.l (Nat.cast_nonneg m)) hl
      (vnonneg _) (mul_nonneg (Nat.cast_nonneg _) ((vnonneg _).trans hd.l)))
  constructor
  · rw [Band.modulusLo]
    split
    next h =>
      have he : -x ≤ val (b.expCost d) := by
        rw [Band.expCost,hd.M]
        apply le_trans _ (vsub _ _)
        rw [vadd,vmul m b.rad,vmul m b.lower]
        linarith only [(abs_le.mp hx).1,hr,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m)]
      have hu : exp (-x) ≤ val (expUp (b.expCost d) 0) := by
        apply expUp_bound (by simpa using h)
        simpa only [Nat.cast_zero,sub_zero] using he
      have hq : 0 < expUp (b.expCost d) 0 := Nat.succ_pos _
      refine (rad_floor _ _ hq).trans (le_trans ?_ ((one_div_le_one_div_of_le
        (exp_pos _) hu).trans_eq (by rw [one_div,exp_neg, inv_inv])))
      unfold val S
      push_cast
      field_simp
      norm_num
    next => simpa only [val,Nat.cast_zero,zero_div] using (exp_pos x).le
  · rw [Band.modulusHi,hd.M]
    split
    next h =>
      refine ⟨?_,min_le_left _ _⟩
      rw [vmin]
      refine le_min hM (expUp_bound (h.trans (Nat.le_add_left _ _)) ?_)
      rw [sub_div]
      change x ≤ val (m*(b.upper+b.rad))-val (m*d.l*b.low/S)
      rw [vmul m,vadd]
      linarith only [(abs_le.mp hx).2,hL,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)]
    next => exact ⟨hM,le_rfl⟩

theorem estimate_bound (hd : d.Fits r) (hj : j ≤ 90)
    (he : b.Encloses r ((j:ℝ)/100)) (hM : ‖endpointF9 r.a r.w ((j:ℝ)/100)‖ ≤ val M)
    (hM' : M ≤ S) : val (b.estimate d M)-1 ≤ d.proj r ((j:ℝ)/100) := by
  obtain ⟨t,u,hl,hh,ha,hb,hv,hx⟩ := he
  let w := primitiveLog r.a r.w ((j:ℝ)/100)
  have hy : (j:ℝ)/100 < 1 := by linarith only [show (j:ℝ) ≤ 90 by exact_mod_cast hj]
  have hw : Complex.exp w = endpointF9 r.a r.w ((j:ℝ)/100) :=
    primitiveLog_exp r.closed (by positivity) hy
  have hm : exp w.re ≤ val M := by rw [← Complex.norm_exp,hw]; exact hM
  obtain ⟨hl',hh',hc⟩ := modulus_bound hd hl hh ha hb hx hm
  rw [Region.proj,← hw,← Complex.exp_add,Complex.exp_re,mul_comm,
    Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,
    Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_add]
  exact Region.signedLower_le (cLo_le (phase_bound hd hl hh hv)) hl' hh' (hc.trans hM')

theorem loNode_bound (hd : d.Fits r) {j M : ℕ}
    (hM : ‖endpointF9 r.a r.w ((j:ℝ)/100)‖ ≤ val M) (hM' : M ≤ S) :
    val (loNode d j M)-1 ≤ d.proj r ((j:ℝ)/100) := by
  have h := Region.loNode_bound hd hM hM'
  have hmax {x y : ℕ} {u : ℝ} (hx : val x-1 ≤ u) (hy : val y-1 ≤ u) :
      val (max x y)-1 ≤ u := by
    rcases max_choice x y with h|h <;> rw [h] <;> assumption
  simp only [loNode]
  refine hmax h ?_
  by_cases hj : j ≤ 90
  · rw [if_pos hj]
    have h₁ : val (if j%5 = 0 then d.loNode j M else (direct j).estimate d M)-1 ≤
        d.proj r ((j:ℝ)/100) := by
      split
      · exact h
      · exact estimate_bound hd hj (direct_encloses r hj) hM hM'
    by_cases ha : S < d.a
    · rw [if_pos ha]
      exact hmax h₁ (estimate_bound hd hj (second_encloses hd hj ha) hM hM')
    · rwa [if_neg ha]
  · rwa [if_neg hj]

end Borcea.Seven.Weighted
