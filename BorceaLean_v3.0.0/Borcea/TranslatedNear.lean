import Borcea.Translated
import Borcea.TranslatedQuadratic

/-! # The endpoint z = .15a for the small-radius comparison -/

namespace Borcea
noncomputable section

private theorem near_support {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 36/100) :
    DoubleSupport (15/100*a) (a/5) 0 (a/5) (48/100*a)
      1 (-1+528/10000*a^2) (a/20) 0 := by
  intro R d f hR hdf
  have hd : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith [sq_nonneg f]
  have hd' : -a ≤ a*d ∧ a*d ≤ a := by
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hd.1 ha, mul_le_mul_of_nonneg_left hd.2 ha]
  have hdf' : a^2*d^2+a^2*f^2 = a^2 := by rw [← mul_add, hdf, mul_one]
  have hw : -(6/100) ≤ R-15/100*a*d := by linarith
  have hs : (15/100*a)^2*f^2 ≤ (6/100)^2 := by
    nlinarith only [hdf', sq_nonneg (a*d), mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 36/100+a by linarith)]
  have hh : 0 ≤ (15/100*a)^2*f^2 := by positivity
  constructor
  · refine (Translation.quadratic (v := a/5*d) (by linarith) (by linarith)
      hw hh hs).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hdf', sq_nonneg (a*f)]
  · let q := a/5 + a/10*d
    have hq : 0 ≤ q := by dsimp [q]; linarith
    have hq' : q ≤ 3/10*a := by dsimp [q]; linarith
    have hq'' : q ≤ 12/100 := by linarith
    refine (Translation.quadratic (v := q) (by linarith) hq''
      hw hh hs).trans (Real.exp_le_exp.mpr ?_)
    have hq₂ : q^2 ≤ 12/100*(3/10*a) := by
      rw [sq]
      exact mul_le_mul hq'' hq' hq (by norm_num)
    have hdq : 15/100*a*d*q ≤ 6/100*(3/10*a) :=
      mul_le_mul (by linarith) hq' hq (by norm_num)
    have hqp : q - a/5*d ≤ 3/10*a := by dsimp [q]; linarith
    dsimp only [q] at hq₂ hdq hqp ⊢
    linarith only [hdf', sq_nonneg (a*d), sq_nonneg a, hq₂, hdq, hqp, ha]

theorem Residual.near_endpoint {m : ℕ} (r : Residual m) (ha : r.a ≤ 36/100)
    (hu : (primitiveMean r.a r.w).re / r.a ≤ 55/100) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval ((15/100*r.a:ℝ):ℂ)‖ ≤
      85/100*r.a * Real.exp (1-37/1000*((m:ℝ)*r.a^2)) := by
  have hp := r.pos
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast r.positive_degree
  have hl : ((m:ℝ)+1)*(r.a/5)*(2-(2:ℝ)⁻¹) ≤ m*Real.log 2 := by
    have h : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hm, mul_le_mul_of_nonneg_left ha (show 0 ≤ (m:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ) by positivity)]
  refine (r.translated (by linarith) (le_refl _) (by positivity) (by simp)
    (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_left ha hp.le]) hl
    (near_support hp.le ha)).trans ?_
  rw [show r.a-15/100*r.a = 85/100*r.a by ring]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have huu := (div_le_iff₀ hp).mp hu
  linarith only [mul_le_mul_of_nonneg_left huu
    (show 0 ≤ ((m:ℝ)+1)*r.a by positivity), mul_le_mul_of_nonneg_left ha hp.le,
    mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (sq_nonneg r.a), hp]

end
end Borcea
