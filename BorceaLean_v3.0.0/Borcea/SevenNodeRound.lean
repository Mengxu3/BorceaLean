import Borcea.SevenNodeCode
import Borcea.SevenCos
import Borcea.SevenRegion
import Borcea.CentralKernelRound
import Borcea.CentralExp

/-! # Directed rounding for projected products -/

namespace Borcea.Seven.Region
open Borcea.Central Borcea.Central.Box Real

private theorem floor_val (n p : ℕ) (hp : 0 < p) :
    val (n/p) ≤ (n:ℝ)/p/10000000000 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [le_div_iff₀ (by exact_mod_cast hp : 0 < (p:ℝ))]
  exact_mod_cast Nat.div_mul_le_self n p

private theorem prod_lo (m x y : ℕ) : val (m*x*y/S) ≤ m*val x*val y := by
  refine (floor_val _ _ (by decide : 0 < S)).trans_eq ?_
  unfold val S
  push_cast
  ring

private theorem prod_hi (m x y : ℕ) : m*val x*val y ≤ val (m*x*y/S+1) := by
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

variable {m : ℕ} {d : Region} {r : Residual m} {j M : ℕ} {x : ℝ}

theorem theta_bound (hd : d.Fits r) (j : ℕ) :
    max (val d.β-m*val d.i*val (arcLo j)) (m*val d.j*val (arcHi j)-val d.β) +
      m*val (radHi j) ≤ val (d.theta j) := by
  rw [theta,hd.M,vadd,vmax,vmul m (radHi j)]
  exact add_le_add (max_le_max
    ((sub_le_sub_left (prod_lo _ _ _) _).trans (vsub _ _))
    ((sub_le_sub_right (prod_hi _ _ _) _).trans (vsub _ _))) le_rfl

theorem modulusLo_le (hd : d.Fits r)
    (hx : -(m*val d.r*val (arcHi j)+m*val (radHi j)) ≤ x) :
    val (d.modulusLo j) ≤ exp x := by
  rw [modulusLo]
  split
  next h =>
    have he : -x ≤ val (d.expCost j) := by
      rw [expCost,hd.M,vadd,vmul m (radHi j)]
      exact (neg_le.mp hx).trans (add_le_add (prod_hi _ _ _) le_rfl)
    have hu : exp (-x) ≤ val (expUp (d.expCost j) 0) := by
      apply expUp_bound (by simpa using h)
      simpa only [Nat.cast_zero,sub_zero] using he
    have hq : 0 < expUp (d.expCost j) 0 := Nat.succ_pos _
    refine (floor_val _ _ hq).trans (le_trans ?_ ((one_div_le_one_div_of_le
      (exp_pos _) hu).trans_eq (by rw [one_div,exp_neg, inv_inv])))
    unfold val S
    push_cast
    field_simp
    <;> norm_num
  next => simpa only [val,Nat.cast_zero,zero_div] using (exp_pos x).le

theorem le_modulusHi (hd : d.Fits r) (hM : exp x ≤ val M)
    (hx : x ≤ m*val (radHi j)-m*val d.l*val (arcLo j)) :
    exp x ≤ val (d.modulusHi j M) := by
  rw [modulusHi,hd.M]
  split
  next h =>
    rw [vmin]
    refine le_min hM (expUp_bound (h.trans (Nat.le_add_left _ _)) ?_)
    rw [sub_div]
    change x ≤ val (m*radHi j)-val (m*d.l*arcLo j/S)
    rw [vmul m (radHi j)]
    exact hx.trans (sub_le_sub_left (prod_lo _ _ _) _)
  next => exact hM

theorem modulusHi_le (d : Region) (j M : ℕ) : d.modulusHi j M ≤ M := by
  unfold modulusHi
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem signedLower_le {c L U : ℕ} {t y : ℝ}
    (hc : val c-1 ≤ t) (hl : val L ≤ y) (hu : y ≤ val U) (hs : U ≤ S) :
    val (signedLower c L U)-1 ≤ t*y := by
  have hy := (vnonneg _).trans hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hy)
  unfold signedLower
  split
  next h =>
    have he : 1 ≤ val c := by
      unfold val
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<10000000000), one_mul]
      unfold S at h
      exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he))
    rw [vadd, add_sub_right_comm]
    have h₀ : val S = 1 := by norm_num [val,S]
    rw [h₀,sub_self,zero_add]
    refine (floor_val _ _ (by decide : 0 < S)).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold val S
    push_cast
    ring
  next h =>
    have he : val c ≤ 1 := by
      unfold val
      rw [div_le_one (by norm_num : (0:ℝ)<10000000000)]
      unfold S at h
      exact_mod_cast (le_of_not_ge h)
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr he))
    refine le_trans (sub_le_sub_right (floor_val _ _ (by decide : 0 < S)) _) ?_
    rw [Nat.cast_sub (Nat.mul_le_mul (Nat.sub_le S c) hs),Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (le_of_not_ge h)]
    unfold val S
    push_cast
    exact le_of_eq (by ring)

end Borcea.Seven.Region
