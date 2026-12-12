import Borcea.MeanCoeff
import Borcea.TailCoeffBounds

/-!
# Scalar consequences of the constant coefficient estimates

The tail bounds below are in terms of actual energy. Retaining that
dependence permits the simple estimate D ≤ R for the scaled leading
coefficient, without interpolation in the energy.
-/
open Polynomial Finset
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

theorem energy_scaled (hm : 0 < m) :
    (81/100)*d.energy ≤ 1-d.R^2 ∧ d.energy ≤ 19/81 := by
  have h₀ : 81/100 ≤ d.R^2 := by nlinarith [d.lower]
  have h₁ := d.energy_bound hm
  have h₂ := mul_le_mul_of_nonneg_right h₀ d.energy_nonneg
  constructor <;> linarith only [h₀,h₁,h₂]

private theorem kappa_bound :
    2*(1/d.R-1)^2 ≤ (13/100)*(1-d.R^2) := by
  have ht := d.posR
  have ha : 2*(1-d.R) ≤ (13/100)*(1+d.R)*d.R^2 := by
    have h₀ : 81/100 ≤ d.R^2 := by nlinarith [d.lower]
    have h₁ := mul_le_mul (show (19/10:ℝ) ≤ 1+d.R by linarith [d.lower]) h₀
      (by norm_num) (by linarith)
    linarith only [d.lower,h₁]
  have hb := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr d.upper.le)
  field_simp
  linarith only [hb]

theorem base_of_tail (hm : 2 ≤ m) {T : ℝ}
    (ht : (∑ j ∈ Icc 3 m,
      ‖(∏ i, (1+Polynomial.X*C (d.ε i))).coeff j / (m.choose j : ℂ)‖) ≤ T)
    (h₁ : T ≤ (343/1000)*d.energy)
    (h₂ : T ≤ (145/1000+1/((m:ℝ)-1))*d.energy) :
    1 - 56/100*(1-d.R^2) ≤ ‖d.P.eval 0‖ ∧
    19/100*(1-d.R^2) < ‖d.P.eval 0‖ - d.mass := by
  have hn : 0 < m := by omega
  have hk : (m:ℝ) ≥ 2 := by exact_mod_cast hm
  have he := (d.energy_scaled hn).1
  have hb : 0 < 1-d.R^2 := by nlinarith [d.posR, d.upper]
  have hu := d.constant_lower hm ht
  have hh : 1 + (d.energy / ((m:ℝ)-1) - 2*(1/d.R-1)^2) - T ≤ ‖d.P.eval 0‖ :=
    (sub_le_sub (add_le_add le_rfl (le_max_right _ _)) le_rfl).trans hu
  constructor
  · have h₀ : 0 ≤ d.energy / ((m:ℝ)-1) := div_nonneg d.energy_nonneg (by linarith)
    linarith only [h₀,he,hb,hh,h₁,d.kappa_bound]
  · have hD := (d.mass_linear hm).trans (mul_le_of_le_one_right d.posR.le (d.energy_bound hn))
    rw [add_mul,one_div,inv_mul_eq_div] at h₂
    linarith only [he,hb,hh,h₂,d.kappa_bound,hD,sq_nonneg (1-d.R)]

theorem base_loss_of_tail (hm : 2 ≤ m)
    (ht : (∑ j ∈ Icc 3 m,
      ‖(∏ i, (1+Polynomial.X*C (d.ε i))).coeff j / (m.choose j : ℂ)‖) ≤ 25/1000) :
    1-2/81-25/1000 ≤ ‖d.P.eval 0‖ := by
  have hk : (m:ℝ) ≥ 2 := by exact_mod_cast hm
  have h₀ : 0 ≤ d.energy / ((m:ℝ)-1) := div_nonneg d.energy_nonneg (by linarith)
  have h₁ : 1/d.R - 1 ≤ 1/9 := by
    rw [sub_le_iff_le_add, div_le_iff₀ d.posR]
    linarith [d.lower]
  have h₂ : 0 ≤ 1/d.R - 1 := by rw [sub_nonneg,le_div_iff₀ d.posR]; linarith [d.upper]
  refine le_trans ?_ (d.constant_lower hm ht)
  refine sub_le_sub (add_le_add le_rfl ?_) le_rfl
  exact le_max_of_le_right (by nlinarith [pow_le_pow_left₀ h₂ h₁ 2])

theorem energy_scaled_loss (hm : 0 < m) (hl : 1/2 ≤ d.loss) :
    d.energy ≤ (1-1/(2*(m:ℝ)))/(81/100) - 1 := by
  rw [d.loss_eq hm] at hl
  have h₀ : 81/100 ≤ d.R^2 := by nlinarith [d.lower]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (add_nonneg zero_le_one d.energy_nonneg)
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 81/100),
    le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m)]


/-- Both constant coefficient bounds for the tangent case, in all
degrees m+1 with m ≥ 6. -/
theorem base (hm : 6 ≤ m) :
    1 - 56/100*(1-d.R^2) ≤ ‖d.P.eval 0‖ ∧
    19/100*(1-d.R^2) < ‖d.P.eval 0‖ - d.mass := by
  have hp : 0 < m := by omega
  obtain ⟨h₁,h₂,_⟩ := TailCoeff.tail_bounds hm d.ε d.centered
    (d.energy_eq hp).le (d.energy_scaled hp).2
  exact d.base_of_tail (by omega) (le_refl (TailCoeff.tail d.ε)) h₁ h₂

/-- A uniform constant coefficient bound when the loss is at least 1/2. -/
theorem base_loss (hm : 6 ≤ m) (hl : 1/2 ≤ d.loss) :
    1-2/81-25/1000 ≤ ‖d.P.eval 0‖ := by
  have hp : 0 < m := by omega
  obtain ⟨_,_,h⟩ := TailCoeff.tail_bounds hm d.ε d.centered
    (d.energy_eq hp).le (d.energy_scaled hp).2
  exact d.base_loss_of_tail (by omega) (h (d.energy_scaled_loss hp hl))

end
end Borcea.Offset
