import Borcea.ExRadReal

/-! # Reduction to the two real rays and the critical circle -/

namespace Borcea.Exterior
open Real
noncomputable section

private theorem radius_identity {a y : ℝ} {ζ : ℂ}
    (ha : 0 < a) (hd : 1 ≤ ‖(a:ℂ)-ζ‖) :
    ‖1-(y:ℂ)*((a:ℂ)-ζ)⁻¹‖^2 =
    1-y/a + (y/a*(‖ζ‖^2-a*(a-y)))/‖(a:ℂ)-ζ‖^2 := by
  have hp := zero_lt_one.trans_le hd
  have he : (1-(y:ℂ)*((a:ℂ)-ζ)⁻¹)*((a:ℂ)-ζ) = (a:ℂ)-ζ-y := by
    rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ (norm_pos_iff.mp hp),mul_one]
  apply mul_right_cancel₀ (pow_pos hp 2).ne'
  rw [← mul_pow,← norm_mul,he,add_mul,div_mul_cancel₀ _ (pow_pos hp 2).ne']
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring

theorem geo {a y : ℝ} {ζ : ℂ} (ha : 2 ≤ a) (hy : 1 ≤ y) (hy' : y ≤ a)
    (hd : 1 ≤ ‖(a:ℂ)-ζ‖) (G : ℝ → ℝ) (hG : Monotone G)
    (hleft : ∀ R : ℝ, 0 ≤ R → 1-y/(a+R) ≤ Real.exp (G R))
    (hright : ∀ R : ℝ, 0 ≤ R → R ≤ a-1 → y/(a-R)-1 ≤ Real.exp (G R))
    (hcircle : ∀ j : ℝ, -1 ≤ j → j ≤ 1 →
      Boundary.poly y (y/a) j ≤ Real.exp (2*G (a+j))) :
    ‖1-(y:ℂ)*((a:ℂ)-ζ)⁻¹‖ ≤ Real.exp (G ‖ζ‖) := by
  let R := ‖ζ‖
  let d := ‖(a:ℂ)-ζ‖
  have hR : 0 ≤ R := norm_nonneg _
  have ha' : 0 < a := by linarith
  have hy₀ : 0 < y := by linarith
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hh : 1 ≤ d := hd
  by_cases hg : a+1 ≤ R
  · have he := hcircle 1 (by norm_num) le_rfl
    rw [two_mul,Real.exp_add,← sq] at he
    have hb : 1+y ≤ Real.exp (G (a+1)) := by
      apply le_of_sq_le_sq _ (Real.exp_pos _).le
      unfold Boundary.poly at he
      linarith
    refine (norm_sub_le _ _).trans (le_trans ?_ (hb.trans (Real.exp_le_exp.mpr (hG hg))))
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hy₀.le,norm_inv]
    exact add_le_add le_rfl (mul_le_of_le_one_right hy₀.le (inv_le_one_of_one_le₀ hd))
  let q := y/a*(R^2-a*(a-y))
  have he : ‖1-(y:ℂ)*((a:ℂ)-ζ)⁻¹‖^2 = 1-y/a+q/d^2 := radius_identity ha' hd
  rcases le_total q 0 with hq|hq
  · refine le_trans ?_ (hleft R hR)
    apply le_of_sq_le_sq _ (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
    have hu : d ≤ a+R := by
      simpa [d,R,abs_of_pos ha'] using norm_sub_le (a:ℂ) ζ
    have ht : q/d^2 ≤ q/(a+R)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hd'.le hu 2) hq
    rw [he]
    refine (add_le_add le_rfl ht).trans_eq ?_
    unfold q
    field_simp
    ring
  rcases le_total R (a-1) with hr|hr
  · have hs : 0 < a-R := by linarith
    have hu : a-R ≤ d := by
      simpa [d,R,abs_of_pos ha'] using norm_sub_norm_le (a:ℂ) ζ
    have hv : a-R ≤ y := by
      have ht := nonneg_of_mul_nonneg_right hq (by positivity : 0 < y/a)
      apply le_of_mul_le_mul_left _ ha'
      nlinarith
    refine le_trans ?_ (hright R hR hr)
    apply le_of_sq_le_sq _ (sub_nonneg.mpr ((one_le_div hs).mpr hv))
    rw [he]
    have ht := div_le_div_of_nonneg_left hq (pow_pos hs 2) (pow_le_pow_left₀ hs.le hu 2)
    refine (add_le_add le_rfl ht).trans_eq ?_
    unfold q
    field_simp
    ring
  · have hb := hcircle (R-a) (by linarith) (by linarith)
    rw [show a+(R-a)=R by ring,two_mul,Real.exp_add,← sq] at hb
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [he]
    have ht := div_le_self hq (one_le_pow₀ hh (n:=2))
    refine (add_le_add le_rfl ht).trans (le_trans (le_of_eq ?_) hb)
    unfold q Boundary.poly
    field_simp
    ring
end
end Borcea.Exterior
