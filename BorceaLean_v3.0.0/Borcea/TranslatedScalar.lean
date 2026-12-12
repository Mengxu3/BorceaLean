import Borcea.Remaining

/-! # One critical point in the translated product estimate

The positive part is multiplied throughout by the norm bound X, which
also accommodates the unweighted case X = 0.
-/

namespace Borcea.Translation
noncomputable section

def excess (x y X C : ℝ) (w : ℂ) : ℝ :=
  max 0 (X*‖w‖ - (x*w.re + y*w.im)/2 - C)

private theorem log_comparison {H Y : ℝ} (hH : 2 ≤ H) (hY : 1 ≤ Y) (hle : Y ≤ H) :
    Real.log H * (Y-Y⁻¹) ≤ Real.log Y * (H-H⁻¹) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    refine convexOn_of_deriv2_nonneg' (convex_Ici _) Real.differentiable_sinh.differentiableOn
      ?_ ?_
    · rw [Real.deriv_sinh]
      exact Real.differentiable_cosh.differentiableOn
    · intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_one, Real.deriv_sinh, Real.deriv_cosh]
      exact Real.sinh_nonneg_iff.mpr hx
  have hp := Real.log_pos (show 1 < H by linarith)
  have hq := Real.log_nonneg hY
  have hy : 0 < Y := by linarith
  have hh : 0 < H := by linarith
  let t := Real.log Y / Real.log H
  have ht : 0 ≤ t := div_nonneg hq hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr (Real.log_le_log hy hle)
  have e : t * Real.log H = Real.log Y := div_mul_cancel₀ _ hp.ne'
  have hc := hconv.2 (Set.left_mem_Ici (a := (0:ℝ))) (Set.mem_Ici.mpr hp.le)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  rw [smul_eq_mul, mul_zero, zero_add, smul_eq_mul, e, Real.sinh_zero, smul_zero, zero_add, smul_eq_mul,
    Real.sinh_log hy, Real.sinh_log hh] at hc
  have hx := mul_le_mul_of_nonneg_left hc hp.le
  have e' := congrArg (fun r => r*((H-H⁻¹)/2)) e
  dsimp only at e'
  linarith only [hx, e']

private theorem critical_log {m H Y X v Z : ℝ}
    (hm : 0 ≤ m) (hH : 2 ≤ H) (hY : 1 ≤ Y) (hX : 0 ≤ X)
    (hv : v ≤ X) (hZ : 0 ≤ Z)
    (hbound : X*Y + v*Y/2 - 3*H*X/2 ≤ Z)
    (hlog : (m+1)*X*(H-H⁻¹) ≤ m*Real.log H) :
    (m+1)*((Y-Y⁻¹)*v-Z) ≤ m*Real.log Y := by
  have hYp : 0 < Y := by linarith
  have hi : Y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hY
  have hHp : 0 < H := by linarith
  have hm' : 0 ≤ m+1 := by positivity
  by_cases h : Y ≤ H
  · have hratio := log_comparison hH hY h
    have hp : 0 < H-H⁻¹ := by linarith [inv_le_one_of_one_le₀ (show 1 ≤ H by linarith)]
    calc
      _ ≤ (m+1)*(Y-Y⁻¹)*X := by
        rw [mul_assoc (m+1) (Y-Y⁻¹)]
        exact mul_le_mul_of_nonneg_left ((sub_le_self _ hZ).trans
          (mul_le_mul_of_nonneg_left hv (by linarith))) hm'
      _ ≤ _ := by
        apply le_of_mul_le_mul_right _ hp
        linarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ Y-Y⁻¹ by linarith),
          mul_le_mul_of_nonneg_left hratio hm]
  · have h' := le_of_not_ge h
    have htail : 3*H/2-Y/2-Y⁻¹ ≤ H-H⁻¹ := by
      have hi' : 2 ≤ H*Y := by nlinarith
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr h')]
    calc
      _ ≤ (m+1)*X*(H-H⁻¹) := by
        rw [mul_assoc (m+1)]
        apply mul_le_mul_of_nonneg_left _ hm'
        linarith only [hbound, mul_le_mul_of_nonneg_left htail hX,
          mul_le_mul_of_nonneg_left hv (show 0 ≤ Y/2-Y⁻¹ by linarith)]
      _ ≤ _ := hlog.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hHp h') hm)


theorem projection_le {x y X : ℝ} (hX : 0 ≤ X) (hxy : x^2+y^2 ≤ X^2) (w : ℂ) :
    x*w.re+y*w.im ≤ X*‖w‖ := by
  have hsq : (x*w.re+y*w.im)^2 ≤ (X*‖w‖)^2 := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    linarith only [sq_nonneg (x*w.im-y*w.re),
      mul_le_mul_of_nonneg_right hxy (show 0 ≤ w.re*w.re+w.im*w.im by nlinarith [sq_nonneg w.re, sq_nonneg w.im])]
  exact le_of_sq_le_sq hsq (by positivity)

theorem critical {m a H x y X C : ℝ} (w : ℂ)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hd : 1 ≤ ‖(a:ℂ)-w‖)
    (hH : 2 ≤ H) (hX : 0 ≤ X) (hxy : x^2+y^2 ≤ X^2)
    (hC : C ≤ 3*H*X/2-X*a-x*a/2)
    (hlog : (m+1)*X*(H-H⁻¹) ≤ m*Real.log H) :
    (m+1)*(x*(a-((a:ℂ)-w)⁻¹.re)+y*((a:ℂ)-w)⁻¹.im -
      (x*w.re+y*w.im) - excess x y X C w) ≤ m*Real.log ‖(a:ℂ)-w‖ := by
  let Y := ‖(a:ℂ)-w‖
  have hY : 0 < Y := lt_of_lt_of_le zero_lt_one hd
  let v := (x*(a-w.re) - y*w.im) / Y
  have hvY : v*Y = x*(a-w.re) - y*w.im := div_mul_cancel₀ _ hY.ne'
  have hv : v ≤ X := by
    rw [← mul_le_mul_iff_left₀ hY, hvY]
    simpa [Y, sub_eq_add_neg] using projection_le hX hxy ((a:ℂ)-w)
  have hZ : X*Y + v*Y/2 - 3*H*X/2 ≤ excess x y X C w := by
    have h : Y ≤ a + ‖w‖ := by
      simpa only [Complex.norm_of_nonneg ha] using norm_sub_le (a:ℂ) w
    refine le_trans ?_ (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_left h hX, hC, hvY]
  have he : (Y-Y⁻¹)*v =
      x*(a-((a:ℂ)-w)⁻¹.re)+y*((a:ℂ)-w)⁻¹.im - (x*w.re+y*w.im) := by
    rw [Complex.inv_re, Complex.inv_im, ← Complex.sq_norm, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    change (Y-Y⁻¹)*v = x*(a-(a-w.re)/Y^2) + y*(-(0-w.im)/Y^2) - (x*w.re+y*w.im)
    dsimp only [v]
    field_simp
    ring
  rw [← he]
  exact critical_log hm hH hd hX hv (le_max_left _ _) hZ hlog

end
end Borcea.Translation
