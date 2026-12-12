import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A one-dimensional derivative bound for the real component of
the translated unit vector. -/
namespace Borcea.Exterior
open Real Set
noncomputable section

def direction (j s : ℝ) := (j-s)/√(1-2*s*j+s^2)

theorem ray_pos {s j : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 3/4) (hj' : j ≤ 1) :
    0 < 1-2*s*j+s^2 := by
  nlinarith [sq_nonneg (s-3/4)]

private theorem cubic {x : ℝ} (hx : 0 ≤ x) :
    243/256*x^2 ≤ (1/16+3*x/2)^3 := by
  linarith only [mul_nonneg (sq_nonneg (12*x-1)) (by positivity : 0 ≤ 96*x+1)]

private theorem scalar_bound {j s d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 3/4)
    (hj : -1 ≤ j) (hj' : j ≤ 1) (hd : 0 ≤ d) (hd' : d^2=1-2*s*j+s^2) :
    1-j^2 ≤ 21/10*d^3 := by
  rcases le_total j (3/4) with h|h
  · have hd1 : 1/2 ≤ d := by nlinarith [sq_nonneg (s-3/4)]
    have hu : 1-j^2 ≤ d^2 := by nlinarith [sq_nonneg (s-j)]
    linarith only [hu,mul_le_mul_of_nonneg_right hd1 (sq_nonneg d),
      show 0 ≤ d^3 by positivity]
  · have hx : 0 ≤ 1-j := by linarith
    have h₁ : 1/16+3*(1-j)/2 ≤ d^2 := by
      linarith only [hd',mul_nonneg (sub_nonneg.mpr hs') (by linarith : 0 ≤ 2*j-3/4-s)]
    have h₂ := (cubic hx).trans (pow_le_pow_left₀ (by positivity) h₁ 3)
    have hu : 1-j^2 ≤ 2*(1-j) := by nlinarith [sq_nonneg (j-1)]
    refine hu.trans (le_of_sq_le_sq ?_ (by positivity))
    linarith only [h₂,sq_nonneg (1-j)]

private theorem direction_deriv {j s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 3/4)
    (hj' : j ≤ 1) :
    HasDerivAt (direction j) ((j^2-1)/(√(1-2*s*j+s^2))^3) s := by
  have hp := ray_pos hs hs' hj'
  have hd := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  have hf : HasDerivAt (fun x : ℝ => 1-2*x*j+x^2) (-2*j+2*s) s := by
    convert ((((hasDerivAt_id' s).const_mul 2).mul_const j).const_sub 1).add
      (hasDerivAt_pow 2 s) using 1
    norm_num
  have hh := ((hasDerivAt_id' s).const_sub j).div (hf.sqrt hp.ne') hd.ne'
  unfold direction
  convert hh using 1
  set d := √(1-2*s*j+s^2)
  field_simp
  linarith only [he]

theorem direction_compare {t s j : ℝ} (ht : 0 ≤ t) (ht' : t ≤ s) (hs : s ≤ 3/4)
    (hj : -1 ≤ j) (hj' : j ≤ 1) :
    direction j t - direction j s ≤ 21/10*(s-t) := by
  have hv (x : ℝ) (hx : x ∈ Icc t s) :=
    direction_deriv (ht.trans hx.1) (hx.2.trans hs) hj'
  have hc : ContinuousOn (direction j) (Icc t s) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (direction j) (interior (Icc t s)) :=
    fun x hx => (hv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have he (x : ℝ) (hx : x ∈ interior (Icc t s)) : -(21/10) ≤ deriv (direction j) x := by
    have hh : x ∈ Icc t s := interior_subset hx
    have hp := ray_pos (ht.trans hh.1) (hh.2.trans hs) hj'
    rw [(hv x hh).deriv,le_div_iff₀ (by positivity)]
    linarith only [scalar_bound (ht.trans hh.1) (hh.2.trans hs) hj hj'
      (Real.sqrt_nonneg _) (Real.sq_sqrt hp.le)]
  have h := (convex_Icc t s).mul_sub_le_image_sub_of_le_deriv hc hd he
    t (left_mem_Icc.mpr ht') s (right_mem_Icc.mpr ht') ht'
  linarith only [h]

end
end Borcea.Exterior
