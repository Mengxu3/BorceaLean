import Borcea.Step9

/-! # Centering identities and an exponential product bound

The variance and product estimates in the finite-degree argument
only require these three elementary facts. -/

namespace Borcea
open scoped BigOperators

theorem centered_norm_shift12 {m : ℕ} (d : Fin m → ℂ) (a : ℂ)
    (hs : ∑ j, d j = 0) :
    (∑ j, ‖d j+a‖^2) = (∑ j, ‖d j‖^2)+(m:ℝ)*‖a‖^2 := by
  have hr : (∑ j, (d j).re) = 0 := by simpa using congrArg Complex.re hs
  have hi : (∑ j, (d j).im) = 0 := by simpa using congrArg Complex.im hs
  have hp (j : Fin m) : ‖d j+a‖^2 = ‖d j‖^2+2*a.re*(d j).re+2*a.im*(d j).im+‖a‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  simp_rw [hp]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hr, hi, nsmul_eq_mul]

theorem mean_centered_sum12 {m : ℕ} (x : Fin m → ℂ) (lam : ℂ)
    (hs : ∑ j, x j = (m:ℂ)*lam) : ∑ j, (x j-lam) = 0 := by
  simp [Finset.sum_sub_distrib, hs, nsmul_eq_mul]

theorem finite_product_exp12 {ι : Type*} (I : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ I, f i‖ ≤ Real.exp (∑ i ∈ I, (‖f i‖-1)) := by
  rw [norm_prod,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => by linarith [Real.add_one_le_exp (‖f i‖-1)])

end Borcea
