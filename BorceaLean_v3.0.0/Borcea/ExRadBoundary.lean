import Borcea.ExRadSound
import Borcea.ExRadCert

/-! The radial bound on the critical circle, including the unbounded tail. -/
namespace Borcea.Exterior.Boundary
open Real

theorem large (s : Bool) {y p j : ℝ} (hy : 12 ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hj : -1 ≤ j) (hj' : j ≤ 1) :
    poly y p j ≤ Real.exp (2*lin s y p j) := by
  have hy₀ : 1 ≤ y := by linarith
  have hbase : 45/100*y ≤ lin s y p (-1) := by
    unfold lin
    linarith only [mul_nonneg (show 0 ≤ y-p by linarith)
      (sub_nonneg.mpr (slope_le s hy₀)),
      mul_nonneg hp (show 0 ≤ y/2-p-145/100 by linarith)]
  have h := hbase.trans (lin_right s hy₀ hp hj)
  have H : 1+y ≤ Real.exp (lin s y p j) := by
    have hl : 1+y ≤ (1+lin s y p j/2)^2 := by
      apply le_trans _ (pow_le_pow_left₀ (by linarith : 0 ≤ 1+45/100*y/2)
        (by linarith : 1+45/100*y/2 ≤ 1+lin s y p j/2) 2)
      nlinarith
    apply hl.trans
    apply le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ 1+lin s y p j/2)
      (by linarith [Real.add_one_le_exp (lin s y p j/2)] :
        1+lin s y p j/2 ≤ Real.exp (lin s y p j/2)) 2)
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show 2*(lin s y p j/2) = lin s y p j by ring]

  rw [two_mul,Real.exp_add,← sq]
  apply le_trans _ (pow_le_pow_left₀ (by linarith) H 2)
  unfold poly
  linarith only [mul_nonneg hp (show 0 ≤ 1-j^2 by nlinarith),mul_nonneg (by linarith : 0 ≤ y)
    (sub_nonneg.mpr hj')]

theorem bound {a y j : ℝ} (ha : 2 ≤ a) (hy : 1 ≤ y)
    (hy' : y ≤ a - (if a ≤ 3 then 3/10 else 0)) (hj : -1 ≤ j) (hj' : j ≤ 1) :
    poly y (y/a) j ≤ Real.exp (2*lin (decide (1/a ≤ 3/10)) y (y/a) j) := by
  classical
  have ha₀ : 0 < a := by linarith
  have hya : y ≤ a := by split at hy' <;> linarith
  have hp : 0 ≤ y/a := div_nonneg (by linarith) ha₀.le
  have hp' : y/a ≤ 1 := (div_le_one ha₀).mpr hya
  rcases le_total 12 y with h|h
  · exact large _ h hp hp' hj hj'
  by_cases h₀ : 1/a ≤ 3/10
  · rw [decide_eq_true h₀]
    rw [div_le_iff₀ ha₀] at h₀
    apply initial_sound _ h1
    refine ⟨hy,h,hp,hp',hj,hj',by decide,by decide,by decide,?_,?_,?_⟩ <;>
      norm_num <;> field_simp <;> nlinarith
  rw [decide_eq_false h₀]
  have h₀' := (lt_div_iff₀ ha₀).mp (not_le.mp h₀)
  by_cases ha' : a ≤ 3
  · rw [if_pos ha'] at hy'
    apply initial_sound _ h3
    refine ⟨hy,h,hp,hp',hj,hj',by decide,by decide,by decide,?_,?_,?_⟩ <;>
      norm_num <;> field_simp <;> nlinarith
  · apply initial_sound _ h2
    refine ⟨hy,h,hp,hp',hj,hj',by decide,by decide,by decide,?_,?_,?_⟩ <;>
      norm_num <;> field_simp <;> nlinarith

end Borcea.Exterior.Boundary
