import Borcea.OffsetDisk
import Borcea.SecondMoment

/-! The centroid identity, its loss bound, and logarithmic differentiation
on the small circle of Section 2. -/
open Polynomial Real
open scoped ComplexConjugate
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

theorem centroid_identity {l : ℝ} (hl : l = 1-d.R^2) :
    (m:ℂ)*(∑ i, (d.X i-(l:ℂ))) =
    -((m:ℂ)+1)*∑ j, (((1-‖d.Q j‖^2:ℝ):ℂ)/(1+d.ε j)) := by
  have he (j : Fin m) : d.ε j/(1+d.ε j) =
      (l:ℂ) - (d.R:ℂ)^2 * conj (d.ε j) - ((1-‖d.Q j‖^2:ℝ):ℂ)/(1+d.ε j) := by
    rw [hl, d.Q_norm,mul_pow,Complex.ofReal_sub, Complex.ofReal_one,Complex.ofReal_pow,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add,map_one]
    field_simp [d.eps_ne]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_succ, mul_sub, d.centroid]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul, ← Finset.mul_sum, ← map_sum, d.centered,map_zero]
  ring

theorem centroid_estimate (hm : 6 ≤ m) (hx : d.loss ≤ 1/2) {l : ℝ} (hl : l = 1-d.R^2) :
    ‖∑ i, (d.X i-(l:ℂ))‖ ≤ ((m:ℝ)+1)*(d.R*√2*min l (1/12)) := by
  have hn : 0 < m := by omega
  have h₆ : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hr := d.posR
  have ha (j : Fin m) : 1 ≤ √2*‖d.Q j‖ := by
    have hh : 1 - ‖d.Q j‖^2 ≤ d.loss :=
      Finset.single_le_sum (f := fun k => 1-‖d.Q k‖^2)
        (fun i _ => d.loss_term i) (Finset.mem_univ j)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hc (j : Fin m) :
      ‖((1-‖d.Q j‖^2:ℝ):ℂ)/(1+d.ε j)‖ ≤ d.R*√2*(1-‖d.Q j‖^2) := by
    rw [norm_div, Complex.norm_of_nonneg (d.loss_term j), div_le_iff₀ (norm_pos_iff.mpr (d.eps_ne j))]
    have h := ha j
    rw [d.Q_norm] at h
    linarith only [mul_le_mul_of_nonneg_right h (d.loss_term j)]
  have hb : d.loss ≤ (m:ℝ)*min l (1/12) := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    apply le_min
    · rw [d.loss_eq hn,hl]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_nonneg (sq_nonneg d.R) d.energy_nonneg]
    · linarith
  have he := congrArg norm (d.centroid_identity hl)
  rw [norm_mul,Complex.norm_natCast,norm_mul,norm_neg,
      show ‖(m:ℂ)+1‖ = (m:ℝ)+1 by
        rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
          Complex.norm_of_nonneg (by positivity)]] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i _ => hc i))) (by positivity : (0:ℝ) ≤ m+1)).trans ?_
  rw [← Finset.mul_sum]
  change ((m:ℝ)+1)*(d.R*√2*d.loss) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ ((m:ℝ)+1)*(d.R*√2) by positivity)]

private theorem scalar_bound (hm : 6 ≤ m) {l x : ℝ} (h₀ : 0 ≤ l) (hl : l ≤ 19/100)
    (he : x^2 = l) :
    (l+(x/2)^2/(1-l))^((m:ℝ)/2) ≤ 3*x^6*(1-698/1000*l) := by
  have hn : (6:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < 1-l := by linarith
  have h2 : l+(x/2)^2/(1-l) ≤ (1+1/(4*(81/100)))*l := by
    rw [← le_sub_iff_add_le', div_le_iff₀ h1]
    nlinarith
  have h3 : 0 ≤ l+(x/2)^2/(1-l) := by positivity
  have h := Real.rpow_le_rpow_of_exponent_ge' h3 (by linarith)
    (by norm_num : (0:ℝ) ≤ (↑(3:ℕ):ℝ)) (by push_cast; linarith : (↑(3:ℕ):ℝ) ≤ (m:ℝ)/2)
  rw [Real.rpow_natCast] at h
  refine (h.trans (pow_le_pow_left₀ h3 h2 3)).trans ?_
  rw [show x^6 = l^3 by rw [← he]; ring]
  linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg h₀ 3), pow_nonneg h₀ 3]

theorem log_on_circle (hm : 6 ≤ m) {l x : ℝ} (h₀ : 0 ≤ l) (hl : l ≤ 19/100)
    (ht : (1-l)*d.energy ≤ l) (hx : 0 < x) (he : x^2 = l)
    (hc : 1-698/1000*l ≤ ‖d.P.eval (l:ℂ)‖ - meanI m l (x/2)) (p : ℂ)
    (hp : ‖p-(l:ℂ)‖ = x/2) :
    ‖∑ i, (p-d.X i)⁻¹‖ ≤ ((m:ℝ)+1)*(3*x^6) := by
  have hn : 0 < m := by omega
  have hl' : l < 1 := by linarith
  have hd := d.disk hn h₀ hl' ht (by positivity : 0 < x/2) hp.le
  rw [norm_sub_rev] at hd
  have hb : 1-698/1000*l ≤ ‖d.P.eval p‖ := by
    linarith [norm_sub_norm_le (d.P.eval (l:ℂ)) (d.P.eval p)]
  have hv : 0 < ‖d.P.eval p‖ := by linarith
  have hu := d.deriv_bound hn h₀ hl' ht p
  rw [hp] at hu
  apply le_of_mul_le_mul_right _ hv
  rw [BoxCheck.first_moment d.factors (norm_pos_iff.mp hv), mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left ((scalar_bound hm h₀ hl he).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))) (by positivity))

end
end Borcea.Offset
