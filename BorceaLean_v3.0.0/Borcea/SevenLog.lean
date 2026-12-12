import Borcea.SevenLogTable
import Borcea.LogDisk

/-! # A disk for the logarithm depending only on the reciprocal mean

For each reciprocal q, subtract q/(1-x²) from q/(1-xq). The remainder
is x/(1-x²) times q(q-x)/(1-xq), with the second factor in the unit disk.
The integrated center and radius therefore have elementary logarithmic
expressions.
-/
namespace Borcea.Seven
open Real Set MeasureTheory
variable {m : ℕ} {x y : ℝ}

private theorem factor {q : ℂ} (hq : ‖q‖ ≤ 1) (hx : 0 ≤ x) (hx' : x < 1)
    (hne : 1-(x:ℂ)*q ≠ 0) :
    ‖q/(1-(x:ℂ)*q) - q*((1/(1-x^2):ℝ):ℂ)‖ ≤ x/(1-x^2) := by
  have hp : 0 < 1-x^2 := by nlinarith
  have hq' : ‖q‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg q) hq 2
  have hb : ‖q-(x:ℂ)‖ ≤ ‖1-(x:ℂ)*q‖ := by
    have h : ‖1-(x:ℂ)*q‖^2-‖q-(x:ℂ)‖^2 = (1-x^2)*(1-‖q‖^2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    exact le_of_sq_le_sq (sub_nonneg.mp (h.symm ▸ mul_nonneg hp.le (sub_nonneg.mpr hq')))
      (norm_nonneg _)
  have ha : ‖(q-(x:ℂ))/(1-(x:ℂ)*q)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
    exact hb
  have he : q/(1-(x:ℂ)*q) - q*((1/(1-x^2):ℝ):ℂ) =
      ((x/(1-x^2):ℝ):ℂ)*q*((q-(x:ℂ))/(1-(x:ℂ)*q)) := by
    have h0 : 1-(x:ℂ)^2 ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr hp.ne'
    push_cast
    have hne' : 1-q*(x:ℂ) ≠ 0 := by rwa [mul_comm]
    field_simp [hne,h0,hne']
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_of_nonneg (div_nonneg hx hp.le)]
  exact (mul_le_of_le_one_right (by positivity) ha).trans
    (mul_le_of_le_one_right (by positivity) hq)

private theorem derivative_disk (r : Residual m) (hx : 0 ≤ x) (hx' : x < 1) :
    ‖partsD r.a r.w 0 x -
      (m:ℂ)*primitiveMean r.a r.w*((1/(1-x^2):ℝ):ℂ)‖ ≤ (m:ℝ)*(x/(1-x^2)) := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
  rw [primitiveMean,mul_div_cancel₀ _ hm]
  simp only [partsD,Complex.ofReal_zero,zero_mul,sub_zero,one_mul,zero_add]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      factor (primitive_reciprocal_le r.closed i) hx hx' (parts_factor_ne r.closed hx hx' i)

theorem scalar_integrals (hy : 0 ≤ y) (hy' : y < 1) :
    (∫ x in (0:ℝ)..y, 1/(1-x^2)) = log ((1+y)/(1-y))/2 ∧
    (∫ x in (0:ℝ)..y, x/(1-x^2)) = -log (1-y^2)/2 := by
  have hp (x : ℝ) (hx : x ∈ Icc 0 y) : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hd : ∀ x ∈ uIcc 0 y, HasDerivAt
      (fun t => (log (1+t)-log (1-t))/2) (1/(1-x^2)) x := by
    rw [uIcc_of_le hy]
    intro x hx
    have hl : 0 < 1+x := by linarith [hx.1]
    have hr : 0 < 1-x := by linarith [hx.2]
    have hs := hp x hx
    have d := hasDerivAt_id' x
    convert (((d.const_add 1).log hl.ne').sub ((d.const_sub 1).log hr.ne')).div_const 2 using 1
    field_simp
    ring
  have hd' : ∀ x ∈ uIcc 0 y, HasDerivAt
      (fun t => -log (1-t^2)/2) (x/(1-x^2)) x := by
    rw [uIcc_of_le hy]
    intro x hx
    have hs := hp x hx
    convert ((((hasDerivAt_id' x).pow 2).const_sub 1).log hs.ne').neg.div_const 2 using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (ContinuousOn.intervalIntegrable_of_Icc hy
        (ContinuousOn.div continuousOn_const (by fun_prop) (fun t ht => (hp t ht).ne'))),
      log_div (by positivity) (sub_pos.mpr hy').ne']
    simp
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
      (ContinuousOn.intervalIntegrable_of_Icc hy
        (ContinuousOn.div continuousOn_id (by fun_prop) (fun t ht => (hp t ht).ne')))]
    simp

theorem disk (r : Residual m) (hy : 0 ≤ y) (hy' : y < 1) :
    ‖primitiveLog r.a r.w y + (m:ℂ)*primitiveMean r.a r.w*
      ((log ((1+y)/(1-y))/2:ℝ):ℂ)‖ ≤ (m:ℝ)*(-log (1-y^2)/2) := by
  obtain ⟨hc,hr⟩ := scalar_integrals hy hy'
  rw [← hc,← hr,← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hp (x : ℝ) (hx : x ∈ Icc 0 y) : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  apply primitiveLog_disk r.closed hy hy'
  · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div continuousOn_const (by fun_prop) hp))
  · exact continuousOn_const.mul (ContinuousOn.div continuousOn_id (by fun_prop) hp)
  · exact fun _ hx => derivative_disk r hx.1 (hx.2.trans_lt hy')

theorem log_disk (r : Residual m) {j : ℕ} (hj : j ≤ 90) (hj5 : j % 5 = 0) :
    ∃ a : ℝ, Central.val (arcLo j) ≤ a ∧ a ≤ Central.val (arcHi j) ∧
    ‖primitiveLog r.a r.w ((j:ℝ)/100) + (m:ℂ)*primitiveMean r.a r.w*(a:ℂ)‖ ≤
      (m:ℝ)*Central.val (radHi j) := by
  obtain ⟨hl,hh,hr⟩ := log_bounds hj hj5
  have hy : (j:ℝ)/100 < 1 := by linarith only [show (j:ℝ) ≤ 90 by exact_mod_cast hj]
  exact ⟨_,hl,hh,(disk r (by positivity) hy).trans
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))⟩

end Borcea.Seven
