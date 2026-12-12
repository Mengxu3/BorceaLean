import Borcea.FarFiniteZero

/-! Two elementary integrals for the single retained factor. -/
namespace Borcea.Far
noncomputable section
variable {m h : ℕ}

theorem moment_one (he : h+1=m) :
    ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, t*(1-t)^h) = 1/(m:ℝ) := by
  have heq : (∫ t in (0:ℝ)..1, t*(1-t)^h) =
      ∫ t in (0:ℝ)..1, (1-t)^h-(1-t)^m := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp
    rw [← he,pow_succ]
    ring
  rw [heq,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),reverse_integral,reverse_integral,← he,
    Nat.cast_succ]
  field_simp
  ring

theorem moment_linear (he : h+1=m) {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ < 1) :
    1/(m:ℝ) ≤ ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, t*(1-t+t*ρ)^h) ∧
    ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, t*(1-t+t*ρ)^h) ≤ ((1-ρ)⁻¹)^2/m := by
  constructor
  · rw [← moment_one he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht.2)
      (le_add_of_nonneg_right (mul_nonneg ht.1 hr)) _) ht.1
  · have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hd := sub_pos.mpr hu
    have heq : (1-ρ)*(∫ t in (0:ℝ)..1, t*(1-t+t*ρ)^h) =
        ∫ t in (0:ℝ)..1, (1-t+t*ρ)^h-(1-t+t*ρ)^m := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      rw [← he,pow_succ]
      ring
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),linear_integral _ hu,linear_integral _ hu,
      he,show (h:ℝ)+1 = m by exact_mod_cast he,pow_succ ρ m] at heq
    apply le_of_mul_le_mul_left _ hd
    rw [mul_left_comm,heq]
    have hp : 0 ≤ ρ^m * ((m:ℝ)*(1-ρ)+1) := by positivity
    field_simp
    linarith only [hp]

theorem pure_linear (he : h+1=m) (y : ℂ) :
    ((m:ℂ)+1)*(∫ t in (0:ℝ)..1, (1-(t:ℂ)+(t:ℂ)*y)*(1-(t:ℂ))^h) =
      1+y/(m:ℂ) := by
  have heq : (∫ t in (0:ℝ)..1, (1-(t:ℂ)+(t:ℂ)*y)*(1-(t:ℂ))^h) =
      ∫ t in (0:ℝ)..1, (1-(t:ℂ))^m+y*((t:ℂ)*(1-(t:ℂ))^h) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp
    rw [← he,pow_succ]
    ring
  have hh := congrArg Complex.ofReal (moment_one he)
  rw [Complex.ofReal_mul,← intervalIntegral.integral_ofReal] at hh
  simp only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_div] at hh
  rw [heq,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),pure_integral,
    intervalIntegral.integral_const_mul,mul_add,mul_div_cancel₀ _ (degree_complex_ne_zero m),
    mul_left_comm _ y,hh]
  ring

theorem linear_error (he : h+1=m) {ρ W : ℝ} (hr : 0 ≤ ρ) (hu : ρ < 1) (hw : 0 ≤ W) :
    ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, (1-t+t*W)*((1-t+t*ρ)^h-(1-t)^h)) ≤
      ρ/(1-ρ)+W/m*(((1-ρ)⁻¹)^2-1)-ρ/m := by
  let L := fun t : ℝ => 1-t+t*ρ
  have hv : (∫ t in (0:ℝ)..1, (1-t+t*W)*((1-t+t*ρ)^h-(1-t)^h)) =
      ∫ t in (0:ℝ)..1, (L t)^m - (1-t)^m + W*(t*(L t)^h-t*(1-t)^h) - ρ*(t*(L t)^h) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [L]
    rw [← he,pow_succ,pow_succ]
    ring
  have hc : Continuous L := by unfold L; fun_prop
  have heq : ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, (1-t+t*W)*((1-t+t*ρ)^h-(1-t)^h)) =
      ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, L t^m)-1+
      W*(((m:ℝ)+1)*(∫ t in (0:ℝ)..1, t*L t^h)-1/(m:ℝ))-
      ρ*(((m:ℝ)+1)*(∫ t in (0:ℝ)..1, t*L t^h)) := by
    rw [hv,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),reverse_integral,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),← moment_one he]
    have hn : ((m:ℝ)+1) * (1/((m:ℝ)+1)) = 1 := mul_div_cancel₀ _ (by positivity)
    linear_combination -hn
  rw [heq]
  unfold L
  have hd := sub_pos.mpr hu
  have hl : ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, (1-t+t*ρ)^m)-1 ≤ ρ/(1-ρ) := by
    rw [linear_integral _ hu,mul_left_comm,mul_div_cancel₀ _ (by positivity)]
    field_simp
    linarith only [pow_nonneg hr (m+1)]
  obtain ⟨h₁,h₂⟩ := moment_linear he hr hu
  linear_combination hl + W*h₂ + ρ*h₁

end
end Borcea.Far
