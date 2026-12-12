import Borcea.Primitive

/-!
# A comparison uniform in the degree

The integration by parts in §8 of the paper. Both the coefficient and
kernel are written as sums, absorbing the factor m in the paper's formula.
The shift t is unrestricted except for t*c ≤ 1. In particular t=0 and
t=1/a apply. Only the short first interval needs nonvanishing.
-/

open scoped BigOperators
open Polynomial MeasureTheory Set
namespace Borcea
noncomputable section
variable {m : ℕ} {a c h z : ℝ} {w y : Fin m → ℂ}

/-- Negative logarithmic derivative times the affine prefactor,
plus its correction. -/
def partsD (a : ℝ) (w : Fin m → ℂ) (t x : ℝ) : ℂ :=
  t + (1 - (t : ℂ) * x) * ∑ i, reciprocal8 a w i / (1 - (x : ℂ) * reciprocal8 a w i)

/-- Sum of absolute values after subtracting the coefficient at h. -/
def partsK (a : ℝ) (w : Fin m → ℂ) (t h x : ℝ) : ℝ :=
  ∑ i, ‖reciprocal8 a w i * (reciprocal8 a w i - t)‖ /
    (‖1 - (x : ℂ) * reciprocal8 a w i‖ * ‖1 - (h : ℂ) * reciprocal8 a w i‖)

theorem parts_factor_ne (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (i : Fin m) :
    1 - (x : ℂ) * reciprocal8 a w i ≠ 0 := by
  have hh : ‖(x : ℂ) * reciprocal8 a w i‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hx]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hx (primitive_reciprocal_le hd i)) hx'
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hh
  exact lt_irrefl _ hh

private theorem linear_deriv (x : ℝ) (q : ℂ) :
    HasDerivAt (fun v : ℝ => 1 - (v : ℂ)*q) (-q) x := by
  simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const q).const_sub (1 : ℂ)

theorem parts_deriv (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖)
    (t : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt (fun v : ℝ => (1-(t:ℂ)*v)*endpointF9 a w v)
      (-(partsD a w t x * endpointF9 a w x)) x := by
  let q := reciprocal8 a w
  let f (i : Fin m) (v : ℝ) : ℂ := 1-(v:ℂ)*q i
  have hp := HasDerivAt.finset_prod (u := Finset.univ) (f := f) (f' := fun i => -q i)
    (fun i _ => linear_deriv x (q i))
  have he : (∏ i, f i) = endpointF9 a w := by
    funext v
    simp [Finset.prod_apply, f, q, endpointF9]
  have hs : (∑ i, (∏ j ∈ Finset.univ.erase i, f j x) • -q i) =
      -((∑ i, q i / f i x) * endpointF9 a w x) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hg : endpointF9 a w x = (∏ j ∈ Finset.univ.erase i, f j x)* f i x :=
      (Finset.prod_erase_mul _ (fun j => f j x) hi).symm
    have hn : f i x ≠ 0 := parts_factor_ne hd hx hx' i
    rw [hg, smul_eq_mul]
    field_simp [hn]
  rw [he, hs] at hp
  have hl : HasDerivAt (fun v : ℝ => 1-(t:ℂ)*v) (-(t:ℂ)) x := by
    simpa only [mul_comm] using (linear_deriv x (t:ℂ))
  convert hl.mul hp using 1
  dsimp [partsD, f, q]
  ring

theorem parts_difference (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (t : ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hh : 0 ≤ h) (hh' : h < 1) :
    ‖partsD a w t x - partsD a w t h‖ ≤ |x-h| * partsK a w t h x := by
  let q := reciprocal8 a w
  have he : partsD a w t x - partsD a w t h =
      ((x-h:ℝ):ℂ) * ∑ i, q i * (q i - t) /
        ((1 - (x:ℂ)*q i) * (1 - (h:ℂ)*q i)) := by
    unfold partsD
    rw [add_sub_add_left_eq_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sub]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [q]
    have h1 := parts_factor_ne hd hx hx' i
    have h2 := parts_factor_ne hd hh hh' i
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ h1 h2]
    congr 1
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  simp only [partsK, norm_div, norm_mul, q, le_refl]

private theorem partsD_cont (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (t : ℝ)
    (hc' : c < 1) : ContinuousOn (partsD a w t) (Icc 0 c) := by
  unfold partsD
  refine continuousOn_const.add (ContinuousOn.mul (by fun_prop) ?_)
  apply continuousOn_finset_sum
  intro i hi
  exact continuousOn_const.div (by fun_prop) (fun _ hx => parts_factor_ne hd hx.1 (hx.2.trans_lt hc') i)

private theorem partsK_cont (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (t : ℝ)
    (hc' : c < 1) (hh : 0 ≤ h) (hh' : h < 1) :
    ContinuousOn (partsK a w t h) (Icc 0 c) := by
  unfold partsK
  apply continuousOn_finset_sum
  intro i hi
  refine continuousOn_const.div (by fun_prop) ?_
  intro x hx
  exact mul_ne_zero (norm_ne_zero_iff.mpr (parts_factor_ne hd hx.1 (hx.2.trans_lt hc') i))
    (norm_ne_zero_iff.mpr (parts_factor_ne hd hh hh' i))
/-- Complex integration by parts, before taking any absolute values. -/
theorem parts_identity (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (t h : ℝ)
    (hc : 0 ≤ c) (hc' : c < 1) :
    (1:ℂ) = (1 - (t:ℂ)*c) * endpointF9 a w c +
      (∫ x in (0:ℝ)..c, (partsD a w t x - partsD a w t h)*endpointF9 a w x) +
      partsD a w t h * ∫ x in (0:ℝ)..c, endpointF9 a w x := by
  let L := endpointF9 a w
  let D := partsD a w t
  have hL : Continuous L := endpointF_continuous9 a w
  have hi : IntervalIntegrable (fun x => D x * L x) volume 0 c :=
    ContinuousOn.intervalIntegrable_of_Icc hc
      ((partsD_cont hd t hc').mul hL.continuousOn)
  have hj : IntervalIntegrable (fun x => D h * L x) volume 0 c :=
    (continuous_const.mul hL).intervalIntegrable 0 c
  have hftc : (∫ x in (0:ℝ)..c, -(D x * L x)) = (1-(t:ℂ)*c)*L c - (1-(t:ℂ)*0)*L 0 := by
    have hder : ∀ x ∈ uIcc 0 c, HasDerivAt (fun x : ℝ => (1-(t:ℂ)*x)*L x) (-(D x * L x)) x := by
      rw [uIcc_of_le hc]
      exact fun _ hx => parts_deriv hd t hx.1 (hx.2.trans_lt hc')
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi.neg
  rw [intervalIntegral.integral_neg, show L 0 = 1 from endpointF_zero9 a w] at hftc
  simp_rw [sub_mul (partsD a w t _) (partsD a w t h)]
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul]
  change 1 = (1-(t:ℂ)*c)*L c + ((∫ x in (0:ℝ)..c, D x * L x) -
    D h * (∫ x in (0:ℝ)..c, L x)) + D h * (∫ x in (0:ℝ)..c, L x)
  linear_combination hftc

/-- The integration estimate of §8. Only [0,c] uses a logarithmic derivative.
The endpoint a-z may reach or pass one. -/
theorem parts_comparison (hf : CriticalFactorization (a:ℂ) y w)
    (hd : ∀ j, 1 ≤ ‖(a:ℂ)-w j‖) (t : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hh : 0 ≤ h) (hh' : h < 1) (ht : t*c ≤ 1) (hz : c ≤ a-z) :
    1 ≤ (1-t*c)*‖endpointF9 a w c‖ +
      (∫ x in (0:ℝ)..c, |x-h| * partsK a w t h x * ‖endpointF9 a w x‖) +
      ‖partsD a w t h‖ * ((∫ x in c..(a-z), ‖endpointF9 a w x‖) +
        endpointPi9 a w * ‖(targetPolynomial (a:ℂ) y).eval (z:ℂ)‖ / ((m:ℝ)+1)) := by
  let L := endpointF9 a w
  let D := partsD a w t
  let E := fun x => (D x - D h)*L x
  have hL : Continuous L := endpointF_continuous9 a w
  have he : ‖∫ x in (0:ℝ)..c, E x‖ ≤
      ∫ x in (0:ℝ)..c, |x-h| * partsK a w t h x * ‖L x‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le hc
    · filter_upwards with x hx
      dsimp only [E]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (parts_difference hd t hx.1.le
        (hx.2.trans_lt hc') hh hh') (norm_nonneg _)
    · apply ContinuousOn.intervalIntegrable_of_Icc hc
      exact (ContinuousOn.mul (by fun_prop) (partsK_cont hd t hc' hh hh')).mul hL.norm.continuousOn
  have htail : ‖∫ x in (0:ℝ)..c, L x‖ ≤
      (∫ x in c..(a-z), ‖L x‖) + ‖∫ x in (0:ℝ)..(a-z), L x‖ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hL.intervalIntegrable (μ := volume) 0 c) (hL.intervalIntegrable c (a-z))
    rw [eq_sub_of_add_eq hadd, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add_left
      (intervalIntegral.norm_integral_le_integral_norm hz) _)
  have heq : ‖(1 - (t:ℂ)*c)*L c‖ = (1-t*c)*‖L c‖ := by
    rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr ht)]
  rw [← primitive_norm hf hd z, mul_div_cancel_left₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
  calc
    1 = ‖(1-(t:ℂ)*c)*L c + (∫ x in (0:ℝ)..c, E x) + D h*(∫ x in (0:ℝ)..c, L x)‖ := by
      rw [← show (1:ℂ) = _ from parts_identity hd t h hc hc', norm_one]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_add_le _ _).trans (add_le_add heq.le he)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left htail (norm_nonneg _)
end
end Borcea
