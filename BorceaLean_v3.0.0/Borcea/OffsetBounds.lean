import Borcea.Offset
import Borcea.MeanRadius

/-! Arithmetic of the centered factors, and the derivative on shifted disks. -/
open Polynomial Real
open scoped ComplexConjugate
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

def loss := ∑ i, (1 - ‖d.Q i‖^2)
def energy := (∑ i, ‖d.ε i‖^2) / (m:ℝ)
def mass := d.R^(m+1)*‖d.A‖

theorem posR : 0 < d.R := by linarith [d.lower]

theorem eps_ne (i : Fin m) : 1 + d.ε i ≠ 0 := by
  intro h
  have := d.Q_norm i
  rw [h,norm_zero,mul_zero] at this
  exact d.Q_ne i (norm_eq_zero.mp this)

theorem eps_norm (i : Fin m) : ‖1 + d.ε i‖ ≤ 1 / d.R := by
  rw [le_div_iff₀ d.posR, mul_comm, ← d.Q_norm]
  exact d.Q_le i

theorem energy_eq (hm : 0 < m) : ∑ i, ‖d.ε i‖^2 = (m:ℝ)*d.energy := by
  rw [energy, mul_div_cancel₀ _ (by positivity)]

theorem energy_nonneg : 0 ≤ d.energy := by unfold energy; positivity

theorem sum_affine_sq (hm : 0 < m) (x y : ℂ) :
    ∑ i, ‖x+y*d.ε i‖^2 = (m:ℝ)*(‖x‖^2+d.energy*‖y‖^2) := by
  have hp (e : ℂ) : ‖x+y*e‖^2 = ‖x‖^2 + 2*(conj x*y*e).re + ‖y‖^2*‖e‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, d.centered, d.energy_eq hm]
  simp
  ring

theorem loss_term (i : Fin m) : 0 ≤ 1 - ‖d.Q i‖^2 := by
  nlinarith [d.Q_le i, norm_nonneg (d.Q i)]

theorem loss_nonneg : 0 ≤ d.loss := Finset.sum_nonneg fun i _ => d.loss_term i

theorem sum_Q_sq (hm : 0 < m) :
    ∑ i, ‖d.Q i‖^2 = (m:ℝ)*(d.R^2*(1+d.energy)) := by
  simp_rw [d.Q_norm, mul_pow]
  rw [← Finset.mul_sum]
  have h := d.sum_affine_sq hm 1 1
  simp only [one_mul,norm_one,one_pow,mul_one] at h
  rw [h]
  ring

theorem loss_eq (hm : 0 < m) :
    d.loss = (m:ℝ)*(1-d.R^2*(1+d.energy)) := by
  rw [loss, Finset.sum_sub_distrib, d.sum_Q_sq hm]
  simp
  ring

theorem energy_bound (hm : 0 < m) : d.R^2*(1+d.energy) ≤ 1 := by
  have h := d.loss_nonneg
  rw [d.loss_eq hm] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity : 0 < (m:ℝ)))

theorem mass_eq : d.mass = d.R * ∏ i, ‖d.Q i‖ := by
  simp_rw [mass,d.coeff,norm_prod,d.Q_norm]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ]
  ring

theorem prod_energy (hm : 0 < m) (f : Fin m → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∑ i, (f i)^2 ≤ (m:ℝ)*b) :
    ∏ i, f i ≤ b^((m:ℝ)/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast hb, show (m:ℝ)/2*(↑(2:ℕ):ℝ) = m by push_cast; ring,
    Real.rpow_natCast, ← Finset.prod_pow]
  refine (amgm_fin_pow hm (fun i => f i ^2) (fun _ => sq_nonneg _)).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr (by linarith)) m

theorem mass_bound (hm : 0 < m) :
    d.mass ≤ d.R * (d.R^2*(1+d.energy))^((m:ℝ)/2) := by
  rw [d.mass_eq]
  have := d.energy_nonneg
  exact mul_le_mul_of_nonneg_left (prod_energy hm _ (by positivity) (d.sum_Q_sq hm).le) d.posR.le

theorem mass_linear (hm : 2 ≤ m) : d.mass ≤ d.R * (d.R^2*(1+d.energy)) := by
  have hn : 0 < m := by omega
  refine (d.mass_bound hn).trans (mul_le_mul_of_nonneg_left ?_ d.posR.le)
  have hr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have := d.energy_nonneg
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (by positivity) (d.energy_bound hn) zero_le_one (by linarith : 1 ≤ (m:ℝ)/2)

theorem square_shift (hm : 0 < m) {l : ℝ} (hl : l < 1)
    (ht : (1-l)*d.energy ≤ l) (z : ℂ) :
    ∑ i, ‖z + (z-1)*d.ε i‖^2 ≤ (m:ℝ)*(l + ‖z-(l:ℂ)‖^2/(1-l)) := by
  rw [d.sum_affine_sq hm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : (1-l)*‖z‖^2 + l*‖z-1‖^2 = (1-l)*l + ‖z-(l:ℂ)‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 1-l)]
  linarith only [he, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z-1‖)]

theorem deriv_bound (hm : 0 < m) {l : ℝ} (h₀ : 0 ≤ l) (hl : l < 1)
    (ht : (1-l)*d.energy ≤ l) (z : ℂ) :
    ‖d.P.derivative.eval z‖ ≤ ((m:ℝ)+1)*(l+‖z-(l:ℂ)‖^2/(1-l))^((m:ℝ)/2) := by
  simp only [d.derivative,eval_mul,eval_C,eval_prod,eval_add,eval_X,eval_sub,eval_one,norm_mul,
    norm_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add]
  rw [Complex.norm_of_nonneg (by positivity)]
  have hp := sub_pos.mpr hl
  exact mul_le_mul_of_nonneg_left (prod_energy hm _ (by positivity) (d.square_shift hm hl ht z))
    (by positivity)

end
end Borcea.Offset
