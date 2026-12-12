import Borcea.WeightedTable
import Borcea.WeightedJBounds
import Borcea.SevenRegion
import Borcea.CentralRadialRound

/-! Enclosure of each log disk in a Band. -/
namespace Borcea.Seven.Weighted
open Central Central.Box Real
variable {m j : ℕ} {r : Residual m} {d : Region}

def Band.Encloses (b : Band) (r : Residual m) (x : ℝ) : Prop :=
  let μ := primitiveMean r.a r.w
  let z := primitiveLog r.a r.w x
  ∃ t u : ℝ, val b.low ≤ t ∧ t ≤ val b.high ∧ val b.lower ≤ u ∧ u ≤ val b.upper ∧
    |z.im+(m:ℝ)*t*μ.im| ≤ (m:ℝ)*val b.rad ∧
    |z.re-(m:ℝ)*(u-t*μ.re)| ≤ (m:ℝ)*val b.rad

theorem direct_encloses (r : Residual m) (hj : j ≤ 90) :
    (direct j).Encloses r ((j:ℝ)/100) := by
  obtain ⟨hl,hh,hR⟩ := log_bounds hj
  have hy : (j:ℝ)/100 < 1 := by linarith only [show (j:ℝ) ≤ 90 by exact_mod_cast hj]
  have he := (disk r (by positivity) hy).trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _))
  refine ⟨_,0,hl,hh,by simp [direct,val],by simp [direct,val],?_,?_⟩
  · refine le_trans ?_ ((Complex.abs_im_le_norm _).trans he)
    apply le_of_eq
    congr 1
    simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.natCast_im,
      Complex.natCast_re,Complex.ofReal_im,Complex.ofReal_re]
    ring
  · refine le_trans ?_ ((Complex.abs_re_le_norm _).trans he)
    apply le_of_eq
    congr 1
    simp only [Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.natCast_im,
      Complex.natCast_re,Complex.ofReal_im,Complex.ofReal_re]
    ring

private theorem hi_div (x y : ℕ) (hy : 0 < y) :
    val x / val y ≤ val (S*x/y + 1) := by
  refine le_trans ?_ (vquo _ _ hy)
  unfold S val
  push_cast
  exact le_of_eq (by ring)

private theorem low_sq (x y : ℕ) (hy : 0 < y) :
    val (x*x/(2*y)) ≤ (val x)^2/2 / val y := by
  refine (rad_floor _ _ (by positivity : 0 < 2*y)).trans_eq ?_
  unfold val
  push_cast
  ring

private theorem moment_intervals (hd : d.Fits r) (hj : j ≤ 90) (ha : S < d.a) :
    let y := (j:ℝ)/100
    val (vLo d j) ≤ weightedJ 1 r.a y ∧ weightedJ 1 r.a y ≤ val (vHi d j) ∧
      val (bLo d j) ≤ weightedJ 2 r.a y ∧ weightedJ 2 r.a y ≤ val (bHi d j) := by
  intro y
  have ha' : 1 < val d.a := by
    unfold S at ha
    unfold val
    rw [one_lt_div (by norm_num)]
    exact_mod_cast ha
  have hr := ha'.trans_le hd.a
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y < 1 := by
    unfold y
    linarith only [show (j:ℝ) ≤ 90 by exact_mod_cast hj]
  have hX : val (X j) = y := by unfold val X y; push_cast;ring
  have hXa : X j < d.a := by
    unfold S at ha
    unfold X
    omega
  have hD : val (d.a-X j) = val d.a-y := by
    rw [← hX]; unfold val;rw [Nat.cast_sub hXa.le,sub_div]
  have hB := hr.trans_le hd.b
  have hb : 0 < d.b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hB
    norm_num [val] at hB
  have hdpos := Nat.sub_pos_of_lt hXa
  have hw : 0 < val d.b := by linarith only [hB]
  have hm : 0 < val d.a-y := sub_pos.mpr (hy'.trans ha')
  obtain ⟨h₁,h₂⟩ := moment_one hr hy hy'
  obtain ⟨h₃,h₄⟩ := moment_two hr hy hy'
  have hn := weightedJ_nonneg hr hy hy' 1
  have hq := weightedJ_nonneg hr hy hy' 2
  obtain ⟨hl,hh,hR⟩ := log_bounds hj
  refine ⟨?_,?_,?_,?_⟩
  · apply (low_sq (X j) d.b hb).trans
    rw [hX,div_le_iff₀ hw,mul_comm (weightedJ _ _ _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right hd.b hn)
  · apply le_trans _ (hi_div _ _ hdpos)
    rw [hD,le_div_iff₀ hm,mul_comm]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hd.a y) hn).trans (h₂.trans hR)
  · unfold bLo
    rw [mul_comm S]
    apply (rad_first_round _ hb).trans
    rw [div_le_iff₀ hw,mul_comm (weightedJ _ _ _)]
    apply rad_sub (mul_nonneg hw.le hq)
    rw [hX]
    exact (sub_le_sub_right hl y).trans (h₄.trans (mul_le_mul_of_nonneg_right hd.b hq))
  · apply le_trans _ (hi_div _ _ hdpos)
    rw [hD,le_div_iff₀ hm,mul_comm]
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_right hd.a y) hq).trans
      (h₃.trans ((sub_le_sub_right hh y).trans ?_))
    rw [← hX]
    unfold val
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_cast_upper _ _) (by norm_num)

theorem second_encloses (hd : d.Fits r) (hj : j ≤ 90) (ha : S < d.a) :
    (second d j).Encloses r ((j:ℝ)/100) := by
  let y := (j:ℝ)/100
  have hr : 1 < r.a := by
    apply lt_of_lt_of_le _ hd.a
    unfold S at ha
    unfold val
    rw [one_lt_div (by norm_num)]
    exact_mod_cast ha
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y < 1 := by
    unfold y
    linarith only [show (j:ℝ) ≤ 90 by exact_mod_cast hj]
  obtain ⟨hl,hh,_⟩ := log_bounds hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := moment_intervals hd hj ha
  have he := primitiveLog_second_disk r.positive_degree hr r.closed r.sum_norm hy hy'
    ((m:ℝ)*val (vHi d j)) (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  refine ⟨r.a*weightedJ 0 r.a y,weightedJ 2 r.a y,?_,?_,h₃,h₄,?_,?_⟩
  · rw [moment_zero hr hy hy']
    exact (vadd _ _).le.trans (add_le_add hl h₁)
  · rw [moment_zero hr hy hy']
    exact (add_le_add hh h₂).trans (vadd _ _).ge
  · refine le_trans ?_ ((Complex.abs_im_le_norm _).trans he)
    apply le_of_eq
    congr 1
    rw [Complex.sub_im]
    dsimp only [y]
    ring
  · refine le_trans ?_ ((Complex.abs_re_le_norm _).trans he)
    apply le_of_eq
    congr 1
    rw [Complex.sub_re]
    dsimp only [y]
    ring

end Borcea.Seven.Weighted
