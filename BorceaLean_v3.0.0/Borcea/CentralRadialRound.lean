import Borcea.CentralKernelRound
import Borcea.CentralRadialCode

/-! Lower rounding at a radial node. The mesh size is unrestricted. -/
namespace Borcea.Central.Box

theorem rad_floor (p q : ℕ) (hq : 0 < q) :
    val (p/q) ≤ (p:ℝ)/q/10000000000 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [le_div_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))]
  exact_mod_cast Nat.div_mul_le_self p q

theorem rad_sub {p q : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : val p - val q ≤ z) :
    val (p-q) ≤ z := by
  rcases le_total p q with h'|h'
  · rw [Nat.sub_eq_zero_of_le h']
    simpa only [val,Nat.cast_zero,zero_div] using hz
  unfold val at *
  rw [Nat.cast_sub h',sub_div]
  exact h

theorem rad_first_round (l : ℕ) {y : ℕ} (hy : 0 < y) :
    val (l*S/y) ≤ val l/val y := by
  refine (rad_floor _ _ hy).trans_eq ?_
  unfold S val
  push_cast
  field_simp

theorem rad_second_round (l : ℕ) {a y : ℕ} (hy : 0 < y) (ha : y ≤ a) :
    val (l*(a-y)*S^2/(a*y*(S+y))) ≤
      val l*(1-val y/val a)/(val y*(1+val y)) := by
  have hp := hy.trans_le ha
  have hs : 0 < S := by decide
  refine (rad_floor _ _ (by positivity)).trans_eq ?_
  unfold S val
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha]
  push_cast
  field_simp
  ring

theorem rad_third_round (v l : ℕ) {a y : ℕ} (hy : 0 < y) (ha : y ≤ a) :
    val (v*3*S/(6*S+4*y) + l*(a-y)*S^3/(a*y*(S+y)^2)) ≤
      val v/(2*(1+2*val y/3)) + val l*(1-val y/val a)/(val y*(1+val y)^2) := by
  have hp := hy.trans_le ha
  have hs : 0 < S := by decide
  rw [vadd]
  apply add_le_add
  · refine (rad_floor _ _ (by positivity)).trans_eq ?_
    unfold S val
    push_cast
    field_simp
    ring
  · refine (rad_floor _ _ (by positivity)).trans_eq ?_
    unfold S val
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha]
    push_cast
    field_simp
    ring

end Borcea.Central.Box
