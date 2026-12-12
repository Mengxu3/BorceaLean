import Borcea.CentralPrefixCode
import Borcea.CentralKernelK
import Borcea.CentralComparison
import Borcea.CentralRate

/-! Directed rounding of the absolute-value trapezoids and of the
boundary contribution in integration by parts. -/
namespace Borcea.Central.Box
open Real

private theorem abs_cast (X h : ℕ) :
    |val X-val h| = ((X-h+(h-X):ℕ):ℝ)/10000000000 := by
  unfold val
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10000000000)]
  rcases le_total h X with hl | hu
  · rw [Nat.sub_eq_zero_of_le hl,add_zero,Nat.cast_sub hl,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl))]
  · rw [Nat.sub_eq_zero_of_le hu,zero_add,Nat.cast_sub hu,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hu)),neg_sub]

theorem trap_round (X Y h K E : ℕ) :
    (val Y-val X)*(|val X-val h|+|val Y-val h|)/2 * (val K * val E) ≤
      val (trap X Y h K E) := by
  refine le_trans ?_ (vquo _ (2*S^3) (by decide))
  rw [abs_cast,abs_cast, ← add_div,← Nat.cast_add]
  have hd : val Y - val X ≤ val (Y-X) := by
    unfold val
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (sub_cast_upper Y X) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤
      ((X-h+(h-X)+(Y-h+(h-Y)):ℕ):ℝ)/10000000000)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (vnonneg K) (vnonneg E))) ?_
  unfold val S
  push_cast
  exact le_of_eq (by ring)

variable {d : Box} {m : ℕ} {r : Residual m}

theorem boundary_bound (hd : d.Inside r) {c g : ℕ} (hc : c ≤ 8000000000)
    (hb : Bound r (val c) (val g)) :
    (1-d.t r*val c)*‖endpointF9 r.a r.w (val c)‖ ≤ val (d.boundary c g) := by
  have ht := t_bound hd
  have htc : d.t r*val c ≤ 1 := mul_le_one₀ ht.2 (vnonneg _) (by
    have h : (c:ℝ) ≤ 8000000000 := by exact_mod_cast hc
    unfold val
    linarith)
  have he : ‖endpointF9 r.a r.w (val c)‖ ≤ val (expUp 0 (d.M*g)) := by
    refine hb.trans (expUp_bound (Nat.zero_le _) ?_)
    have hh : (d.M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hd.M
    rw [Nat.cast_zero,zero_sub,Nat.cast_mul,neg_div,mul_div_assoc,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hh (vnonneg g))
  have hs : 1-d.t r*val c ≤ ((S*S-d.tlo*c:ℕ):ℝ)/(10000000000*10000000000) := by
    refine (sub_le_sub_left (mul_le_mul_of_nonneg_right ht.1 (vnonneg _)) (1:ℝ)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (sub_cast_upper (S*S) (d.tlo*c)) (by norm_num))
    unfold S val
    push_cast
    exact le_of_eq (by ring)
  refine le_trans (mul_le_mul hs he (norm_nonneg _) (by positivity)) ?_
  refine le_trans ?_ (vquo _ (S*S) (by decide))
  unfold val S
  push_cast
  exact le_of_eq (by ring)

end Borcea.Central.Box
