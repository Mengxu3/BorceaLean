import Borcea.ExteriorAngle
import Borcea.ExteriorParts
import Borcea.ExteriorBoxCode
import Borcea.ProjectionGrid

/-! Rational enclosures of the two scaled factors in the exterior comparison. -/
namespace Borcea.Exterior
open Real
noncomputable section
variable {m : ℕ} (r : Residual m)

private theorem Jscalar {x y Y h b u t T : ℝ} (hy : 0 ≤ y) (hlo : y ≤ x)
    (hhi : x ≤ Y) (hY : Y ≤ 9/10) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hu : 0 ≤ u) (hb : u ≤ b) (ht : 0 ≤ t) (ht' : t ≤ T) :
    (1+x*h+(x+h)*(u-1)+t^2/2)/((1-x^2)*(1-h^2)) ≤
      1/((1+y)*(1+h)) + ((Y+h)*b+T^2/2)/((1-Y^2)*(1-h^2)) := by
  have hx := hy.trans hlo
  have h₁ : 0 < 1-h^2 := by nlinarith
  have h₂ : 0 < 1-x^2 := by nlinarith
  have h₃ : 0 < 1-Y^2 := by nlinarith
  have he : (1+x*h+(x+h)*(u-1)+t^2/2)/((1-x^2)*(1-h^2)) =
      1/((1+x)*(1+h)) + ((x+h)*u+t^2/2)/((1-x^2)*(1-h^2)) := by
    field_simp
    ring
  rw [he]
  refine add_le_add (one_div_le_one_div_of_le (by positivity) (by gcongr)) ?_
  have hY₀ := hx.trans hhi
  have hb₀ := hu.trans hb
  refine div_le_div₀ (by positivity) ?_ (mul_pos h₃ h₁) ?_
  · gcongr
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ hx hhi 2) _) h₁.le

theorem Jbox_bound (ha : 2 ≤ r.a) {x : ℝ} {y Y h T B : ℚ} (hy : 0 ≤ y)
    (hlo : (y:ℝ) ≤ x) (hhi : x ≤ (Y:ℝ)) (hY : Y ≤ 9/10)
    (hh : 0 ≤ h) (hh' : h ≤ 1/4) (ht : 1/r.a ≤ (T:ℝ))
    (hb : r.a*(primitiveMean r.a r.w).re ≤ (B:ℝ)) :
    partsK r.a r.w (1/r.a) h x ≤ ((m:ℝ)/r.a)*(Jbox y Y h T B:ℝ) := by
  have hp := r.pos
  have hy₀ : 0 ≤ (y:ℝ) := by exact_mod_cast hy
  have hh₀ : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  have hY₁ : (Y:ℝ) ≤ 9/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hY
  have hh₁ : (h:ℝ) ≤ 1/4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hh'
  refine (K_refined r ha (hy₀.trans hlo) (hhi.trans hY₁) hh₀ hh₁).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold Jbox
  push_cast
  exact Jscalar hy₀ hlo hhi hY₁ hh₀ hh₁ (alpha_bounds r).1 hb (by positivity) ht

private theorem Mscalar {t T u b h : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T)
    (hu : 0 ≤ u) (hb : u ≤ b) (hh : 0 ≤ h) (hh' : h ≤ 1/4) :
    ((1+t)*(1-h^2)-1)^2 + 2*((1+t)*(1-h^2))*u ≤
    (max (h^2) (T-(1+T)*h^2))^2 + 2*((1+T)*(1-h^2))*b := by
  have hv : 0 ≤ 1-h^2 := by nlinarith
  have hv' := mul_le_mul_of_nonneg_right (add_le_add_right ht' 1) hv
  have hd : |(1+t)*(1-h^2)-1| ≤ max (h^2) (T-(1+T)*h^2) := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith only [mul_nonneg ht hv])
    · exact le_trans (by linarith only [hv']) (le_max_right _ _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs
  have hT := ht.trans ht'
  exact add_le_add hs (mul_le_mul (by gcongr) hb hu (by positivity))

theorem Mbox_bound {h T B L : ℚ} (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (ht : 1/r.a ≤ (T:ℝ)) (hb : r.a*(primitiveMean r.a r.w).re ≤ (B:ℝ))
    (hL : 0 < L) (hl : (L:ℝ) ≤ (m:ℝ)/r.a) :
    ‖partsD r.a r.w (1/r.a) h‖ ≤ ((m:ℝ)/r.a)*(Mbox h T B L:ℝ) := by
  have hp := r.pos
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have hh₀ : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  have hh₁ : (h:ℝ) ≤ 1/4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hh'
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast hL
  have hu : 1/(m:ℝ) ≤ (T:ℝ)/(L:ℝ) := by
    have ht₀ := le_trans (by positivity) ht
    have hs := div_le_div₀ ht₀ ht hL₀ hl
    rw [div_div_div_cancel_right₀ hp.ne'] at hs
    exact hs
  have hs := Mscalar (by positivity) hu (alpha_bounds r).1 hb hh₀ hh₁
  let d := max (h^2) (T/L-(1+T/L)*h^2)
  let s := d^2+2*((1+T/L)*(1-h^2))*B
  have hd : (s:ℝ) ≤ (ceilSqrt s:ℝ)^2 := Projection.sqrtUpper_sq s
  have hd' : 0 ≤ (ceilSqrt s:ℝ) := Projection.sqrtUpper_nonneg s
  refine (prefactor_refined r hh₀ (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change _ ≤ (((ceilSqrt s+h)/(1-h^2):ℚ):ℝ)
  push_cast
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (by nlinarith)
  apply Real.sqrt_le_iff.mpr
  refine ⟨hd',le_trans ?_ hd⟩
  unfold s d
  push_cast
  exact hs
end
end Borcea.Exterior
