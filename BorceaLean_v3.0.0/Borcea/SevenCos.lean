import Borcea.SevenCosPoly

/-! # Correctness of the scaled trigonometric bounds -/

namespace Borcea.Seven
open Borcea.Central

private theorem lower {z : ℝ} {a b : ℕ} (hz : -1 ≤ z)
    (he : |z-(((a:ℝ)-b)/trigDen/10000000000-1)| ≤ 500/10000000000) :
    val ((a-b)/trigDen - 500) - 1 ≤ z := by
  by_cases hp : 500 ≤ (a-b)/trigDen
  · have hb : b ≤ a := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_div] at hp
      omega
    have hd : 0 < trigDen := by decide
    have hs : (((a-b)/trigDen:ℕ):ℝ) ≤ ((a:ℝ)-b)/trigDen := by
      rw [le_div_iff₀ (by exact_mod_cast hd : 0 < (trigDen:ℝ)), ← Nat.cast_sub hb]
      exact_mod_cast Nat.div_mul_le_self _ _
    rw [val, Nat.cast_sub hp, Nat.cast_ofNat]
    linarith only [hs,(abs_le.mp he).1]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hp)]
    simpa [val] using hz

private theorem upper {z : ℝ} {a b : ℕ}
    (he : |z-(((a:ℝ)-b)/trigDen/10000000000-1)| ≤ 500/10000000000) :
    z ≤ val ((a-b)/trigDen + 501) - 1 := by
  have hd : 0 < trigDen := by decide
  have hb : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
    rcases le_total b a with h|h
    · rw [Nat.cast_sub h]
    · exact (sub_nonpos.mpr (by exact_mod_cast h : (a:ℝ) ≤ b)).trans (Nat.cast_nonneg _)
  have hs : ((a:ℝ)-b)/trigDen ≤ (((a-b)/trigDen+1:ℕ):ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hd : 0 < (trigDen:ℝ))]
    refine hb.trans ?_
    exact_mod_cast (Nat.lt_mul_div_succ (a-b) hd).le.trans_eq (Nat.mul_comm _ _)
  rw [Nat.cast_add,Nat.cast_one] at hs
  rw [val,Nat.cast_add,Nat.cast_ofNat]
  linarith only [hs,(abs_le.mp he).2]

theorem cLo_le {x : ℕ} {y : ℝ} (hy : |y| ≤ val x) :
    val (cLo x)-1 ≤ Real.cos y := by
  unfold cLo
  split
  next hx =>
    have hu : val x ≤ Real.pi := by
      unfold val
      linarith only [show (x:ℝ) ≤ 31400000000 by exact_mod_cast hx, Real.pi_gt_d2]
    rw [← Real.cos_abs]
    exact (lower (Real.neg_one_le_cos _) (cos_error hx)).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hu hy)
  next => simpa [val] using Real.neg_one_le_cos y

theorem cos_le_cHi {x : ℕ} (hx : x ≤ 15000000000) :
    Real.cos (val x) ≤ val (cHi x)-1 :=
  upper (cos_error (le_trans hx (by decide)))

theorem sLo_le {x : ℕ} (hx : x ≤ 15000000000) :
    val (sLo x)-1 ≤ Real.sin (val x) :=
  lower (Real.neg_one_le_sin _) (sin_error (le_trans hx (by decide)))

theorem sin_le_sHi {x : ℕ} (hx : x ≤ 15000000000) :
    Real.sin (val x) ≤ val (sHi x)-1 :=
  upper (sin_error (le_trans hx (by decide)))

end Borcea.Seven
