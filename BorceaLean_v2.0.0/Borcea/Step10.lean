import Borcea.Step9

open scoped BigOperators
open Polynomial MeasureTheory Set

namespace Borcea
noncomputable section

/-! Quantitative local estimates for the moving-endpoint lemma.

Use the sum of the local logarithms of the factors, NOT the principal
logarithm of their product. The endpoint limit theorem itself is not
asserted here. The estimates are uniform in the number of factors. -/

def logResidual10 (z : ℂ) : ℂ := Complex.log (1-z) + z + z^2 / 2

def logResidualD10 (z : ℂ) : ℂ := -z^2 / (1-z)

def logResidualDD10 (z : ℂ) : ℂ := -(2*z) / (1-z) - z^2 / (1-z)^2

theorem one_sub_slit10 {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    (1-z) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hr := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem one_sub_norm_lower10 (z : ℂ) : 1 - ‖z‖ ≤ ‖1-z‖ := by
  have h := norm_add_le ((1 : ℂ)-z) z
  have he : (1 : ℂ)-z+z=1 := by ring
  rw [he, norm_one] at h
  linarith

theorem logResidual_zero10 : logResidual10 0 = 0 := by
  simp [logResidual10]

theorem logResidual_hasDeriv10 {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    HasDerivAt logResidual10 (logResidualD10 z) z := by
  have hid := hasDerivAt_id' z
  have hl := (hid.const_sub (1 : ℂ)).clog (one_sub_slit10 hz)
  have hp := (hid.pow 2).div_const (2 : ℂ)
  have hd := (hl.add hid).add hp
  have hn := Complex.slitPlane_ne_zero (one_sub_slit10 hz)
  convert hd using 1 <;>
    first | rfl | (unfold logResidualD10; field_simp [hn] <;> ring)

theorem logResidualD_hasDeriv10 {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    HasDerivAt logResidualD10 (logResidualDD10 z) z := by
  have hid := hasDerivAt_id' z
  have hn := Complex.slitPlane_ne_zero (one_sub_slit10 hz)
  have hd := ((hid.pow 2).neg).div (hid.const_sub (1 : ℂ)) hn
  change HasDerivAt (fun x : ℂ => -x^2 / (1-x))
    ((-((2 : ℂ) * z ^ (2 - 1) * 1) * (1-z) - (-z^2) * (-1)) / (1-z)^2) z at hd
  convert hd using 1 <;>
    first | rfl | (unfold logResidualDD10; field_simp [hn] <;> ring)

theorem logResidualD_bound10 {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖logResidualD10 z‖ ≤ 2 * ‖z‖^2 := by
  have hd := one_sub_norm_lower10 z
  have hp : (0 : ℝ) < ‖1-z‖ := by linarith
  unfold logResidualD10
  rw [norm_div, norm_neg, norm_pow]
  apply (div_le_iff₀ hp).2
  have hh := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2*‖1-z‖ by linarith)
    (sq_nonneg ‖z‖)
  linarith only [show ‖z‖^2 ≤ ‖z‖^2*(2*‖1-z‖) by simpa using hh]

theorem logResidualDD_bound10 {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖logResidualDD10 z‖ ≤ 6 * ‖z‖ := by
  have hd := one_sub_norm_lower10 z
  have hp : (0 : ℝ) < ‖1-z‖ := by linarith
  have hb : (1/2 : ℝ) ≤ ‖1-z‖ := by linarith
  have hb2 : (1/4 : ℝ) ≤ ‖1-z‖^2 := by nlinarith [sq_nonneg (‖1-z‖-1/2)]
  have h1 : ‖-(2*z)/(1-z)‖ ≤ 4*‖z‖ := by
    rw [norm_div, norm_neg, norm_mul]
    have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [htwo]
    exact (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ ‖1-z‖-1/2 by linarith)])
  have h2 : ‖z^2/(1-z)^2‖ ≤ 4*‖z‖^2 := by
    rw [norm_div, norm_pow, norm_pow]
    apply (div_le_iff₀ (pow_pos hp 2)).2
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (show 0 ≤ ‖1-z‖^2-1/4 by linarith)]
  calc
    ‖logResidualDD10 z‖ ≤ ‖-(2*z)/(1-z)‖ + ‖z^2/(1-z)^2‖ := norm_sub_le _ _
    _ ≤ 4*‖z‖ + 4*‖z‖^2 := add_le_add h1 h2
    _ ≤ 6*‖z‖ := by nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ 1/2-‖z‖ by linarith)]

-- The complex mean-value inequality on the closed ball of radius ‖z‖.
theorem logResidual_bound10 {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖logResidual10 z‖ ≤ 2 * ‖z‖^3 := by
  let s := Metric.closedBall (0 : ℂ) ‖z‖
  have hmem : ∀ t ∈ s, ‖t‖ ≤ ‖z‖ := by
    intro t ht
    simpa [s, Metric.mem_closedBall, dist_eq_norm] using ht
  have h0 : (0 : ℂ) ∈ s := by simp [s, Metric.mem_closedBall, norm_nonneg]
  have hzmem : z ∈ s := by simp [s, Metric.mem_closedBall, dist_eq_norm]
  have hd : ∀ t ∈ s, HasDerivWithinAt logResidual10 (logResidualD10 t) s t :=
    fun t ht => (logResidual_hasDeriv10 ((hmem t ht).trans hz)).hasDerivWithinAt
  have hb : ∀ t ∈ s, ‖logResidualD10 t‖ ≤ 2*‖z‖^2 := by
    intro t ht
    apply (logResidualD_bound10 ((hmem t ht).trans hz)).trans
    gcongr <;> exact hmem t ht
  have hc : Convex ℝ s := convex_closedBall _ _
  have hh := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 hzmem
  simp only [logResidual_zero10, sub_zero] at hh
  calc
    ‖logResidual10 z‖ ≤ (2*‖z‖^2)*‖z‖ := hh
    _ = _ := by ring

-- General triangular arrays of complex numbers, independent of their origin.
def arrayF10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ) : ℂ := ∏ j, (1-(x:ℂ)*q j)
def arrayA10 {m : ℕ} (q : Fin m → ℂ) : ℂ := ∑ j, q j
def arrayB10 {m : ℕ} (q : Fin m → ℂ) : ℂ := ∑ j, (q j)^2
def arrayS10 {m : ℕ} (q : Fin m → ℂ) : ℝ := ∑ j, ‖q j‖^2
def arrayLog10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ j, Complex.log (1-(x:ℂ)*q j)
def arrayR10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ j, logResidual10 ((x:ℂ)*q j)

theorem arrayS_nonneg10 {m : ℕ} (q : Fin m → ℂ) : 0 ≤ arrayS10 q :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem arrayB_norm10 {m : ℕ} (q : Fin m → ℂ) : ‖arrayB10 q‖ ≤ arrayS10 q := by
  unfold arrayB10 arrayS10
  calc
    ‖∑ j, (q j)^2‖ ≤ ∑ j, ‖(q j)^2‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_pow]

theorem factor_small10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hx : |x| ≤ 1/2) (j : Fin m) :
    ‖(x:ℂ)*q j‖ ≤ 1/2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |x| * ‖q j‖ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (hq j) (abs_nonneg _)
    _ ≤ _ := by simpa using hx

theorem arrayLog_exp10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hx : |x| ≤ 1/2) :
    Complex.exp (arrayLog10 q x) = arrayF10 q x := by
  unfold arrayLog10 arrayF10
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  exact Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_slit10 (factor_small10 q x hq hx j)))

theorem arrayLog_expansion10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ) :
    arrayLog10 q x = -(x:ℂ)*arrayA10 q - ((x:ℂ)^2/2)*arrayB10 q + arrayR10 q x := by
  unfold arrayLog10 arrayA10 arrayB10 arrayR10
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold logResidual10
  ring

theorem arrayR_bound10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hx : |x| ≤ 1/2) :
    ‖arrayR10 q x‖ ≤ 2*|x| ^3*arrayS10 q := by
  unfold arrayR10 arrayS10
  calc
    ‖∑ j, logResidual10 ((x:ℂ)*q j)‖ ≤ ∑ j, ‖logResidual10 ((x:ℂ)*q j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, 2*|x| ^3*‖q j‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := logResidual_bound10 (factor_small10 q x hq hx j)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at h
      apply h.trans
      have hpow : ‖q j‖^3 ≤ ‖q j‖^2 := by
        calc
          ‖q j‖^3 = ‖q j‖^2*‖q j‖ := by ring
          _ ≤ ‖q j‖^2*1 := mul_le_mul_of_nonneg_left (hq j) (sq_nonneg _)
          _ = _ := mul_one _
      calc
        2*(|x| ^3*‖q j‖^3) = (2*|x| ^3)*‖q j‖^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [Finset.mul_sum]

theorem arrayF_expansion10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hx : |x| ≤ 1/2) :
    arrayF10 q x = Complex.exp (-(x:ℂ)*arrayA10 q - ((x:ℂ)^2/2)*arrayB10 q + arrayR10 q x) := by
  rw [← arrayLog_expansion10, arrayLog_exp10 q x hq hx]

-- Logarithmic envelope used for Gaussian and exponential domination.
theorem arrayF_norm_envelope10 {m : ℕ} (q : Fin m → ℂ) (x : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hx : |x| ≤ 1/2) :
    ‖arrayF10 q x‖ ≤ Real.exp (-x*(arrayA10 q).re - x^2/2*(arrayB10 q).re + 2*|x| ^3*arrayS10 q) := by
  rw [arrayF_expansion10 q x hq hx, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hr := (le_abs_self (arrayR10 q x).re).trans (Complex.abs_re_le_norm (arrayR10 q x))
  have hb := arrayR_bound10 q x hq hx
  have hc : ((x:ℂ)^2/2) = ((x^2/2:ℝ):ℂ) := by push_cast; ring
  rw [hc]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  linarith only [hr, hb]

-- First branch of the endpoint lemma: if Re A ≥ a k and S ≤ C k,
-- a sufficiently small positive interval is dominated by exp(-a k x/2).
theorem arrayF_linear_domination10 {m : ℕ} (q : Fin m → ℂ) (x a C k : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1/2)
    (ha : a*k ≤ (arrayA10 q).re) (hS : arrayS10 q ≤ C*k)
    (hsmall : 3*C*x ≤ a) (hk : 0 ≤ k) :
    ‖arrayF10 q x‖ ≤ Real.exp (-a*k*x/2) := by
  have habs : |x| = x := abs_of_nonneg hx0
  have he := arrayF_norm_envelope10 q x hq (by simpa [habs] using hx)
  rw [habs] at he
  apply he.trans
  apply Real.exp_le_exp.mpr
  have hBr : -(arrayB10 q).re ≤ arrayS10 q := by
    have h1 := Complex.abs_re_le_norm (arrayB10 q)
    have h2 := arrayB_norm10 q
    have h3 : -(arrayB10 q).re ≤ |(arrayB10 q).re| := by
      simpa only [abs_neg] using le_abs_self (-(arrayB10 q).re)
    linarith
  have hlin := mul_le_mul_of_nonneg_left ha hx0
  have hquad := mul_le_mul_of_nonneg_left hBr (show 0 ≤ x^2/2 by positivity)
  have hcube := mul_le_mul_of_nonneg_right (show 2*x ≤ 1 by linarith) (mul_nonneg (sq_nonneg x) (arrayS_nonneg10 q))
  have hS' := mul_le_mul_of_nonneg_left hS (show 0 ≤ 3/2*x^2 by positivity)
  have hsmall' := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hk hx0)
  nlinarith only [hlin, hquad, hcube, hS', hsmall']

-- Second branch: Re A ≥ -1 and Re B ≥ b k.
-- On a small enough interval the cubic remainder is absorbed in the Gaussian.
theorem arrayF_gaussian_domination10 {m : ℕ} (q : Fin m → ℂ) (x b C k : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1/2)
    (ha : -1 ≤ (arrayA10 q).re) (hB : b*k ≤ (arrayB10 q).re)
    (hS : arrayS10 q ≤ C*k) (hsmall : 8*C*x ≤ b) (hk : 0 ≤ k) :
    ‖arrayF10 q x‖ ≤ Real.exp (x-b*k*x^2/4) := by
  have habs : |x| = x := abs_of_nonneg hx0
  have he := arrayF_norm_envelope10 q x hq (by simpa [habs] using hx)
  rw [habs] at he
  apply he.trans
  apply Real.exp_le_exp.mpr
  have hlin := mul_le_mul_of_nonneg_left ha hx0
  have hquad := mul_le_mul_of_nonneg_left hB (show 0 ≤ x^2/2 by positivity)
  have hcube := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*x^3 by positivity)
  have hsmall' := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hk (sq_nonneg x))
  nlinarith only [hlin, hquad, hcube, hsmall']

-- Transfer the generic estimates to the already verified reciprocal product.
theorem endpointF_as_array10 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) (x : ℝ) :
    endpointF9 h w x = arrayF10 (reciprocal8 h w) x := rfl

theorem endpointF_log_expansion10 {m : ℕ} (h : ℝ) (w : Fin m → ℂ) (x : ℝ)
    (hex : ∀ j, 1 < ‖(h:ℂ)-w j‖) (hx : |x| ≤ 1/2) :
    endpointF9 h w x = Complex.exp (-(x:ℂ)*arrayA10 (reciprocal8 h w) -
      ((x:ℂ)^2/2)*arrayB10 (reciprocal8 h w) + arrayR10 (reciprocal8 h w) x) ∧
    ‖arrayR10 (reciprocal8 h w) x‖ ≤ 2*|x| ^3*arrayS10 (reciprocal8 h w) := by
  have hq : ∀ j, ‖reciprocal8 h w j‖ ≤ 1 := fun j => (reciprocal_norm_lt_one8 h w hex j).le
  exact ⟨arrayF_expansion10 _ x hq hx, arrayR_bound10 _ x hq hx⟩

end
end Borcea

#print axioms Borcea.one_sub_slit10
#print axioms Borcea.one_sub_norm_lower10
#print axioms Borcea.logResidual_zero10
#print axioms Borcea.logResidual_hasDeriv10
#print axioms Borcea.logResidualD_hasDeriv10
#print axioms Borcea.logResidualD_bound10
#print axioms Borcea.logResidualDD_bound10
#print axioms Borcea.logResidual_bound10
#print axioms Borcea.arrayS_nonneg10
#print axioms Borcea.arrayB_norm10
#print axioms Borcea.factor_small10
#print axioms Borcea.arrayLog_exp10
#print axioms Borcea.arrayLog_expansion10
#print axioms Borcea.arrayR_bound10
#print axioms Borcea.arrayF_expansion10
#print axioms Borcea.arrayF_norm_envelope10
#print axioms Borcea.arrayF_linear_domination10
#print axioms Borcea.arrayF_gaussian_domination10
#print axioms Borcea.endpointF_as_array10
#print axioms Borcea.endpointF_log_expansion10
