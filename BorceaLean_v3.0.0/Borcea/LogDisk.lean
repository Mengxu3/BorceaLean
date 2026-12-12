import Borcea.Resolvent
import Borcea.Weighted

/-!
# Logarithms continued from the selected zero

Each factor stays in the open right half-plane. Summing the individual
logarithms keeps track of the phase even if the product crosses a branch cut.
-/
open scoped BigOperators
open MeasureTheory Set
namespace Borcea
noncomputable section
variable {m : ℕ} {a y x : ℝ} {w : Fin m → ℂ}

def primitiveLog (a : ℝ) (w : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ j, Complex.log (1-(x:ℂ)*reciprocal8 a w j)

theorem primitiveLog_exp (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hx : 0 ≤ x) (hx' : x < 1) :
    Complex.exp (primitiveLog a w x) = endpointF9 a w x := by
  rw [primitiveLog, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ => Complex.exp_log (parts_factor_ne hd hx hx' j)

private theorem log_one_deriv (q : ℂ) (hq : ‖q‖ ≤ 1) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt (fun u : ℝ => Complex.log (1-(u:ℂ)*q)) (-(q/(1-(x:ℂ)*q))) x := by
  have he : 1-(x:ℂ)*q ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr (((x:ℂ)*q).re_le_norm.trans_lt (by
      rw [norm_mul, Complex.norm_of_nonneg hx]
      exact (mul_le_of_le_one_right hx hq).trans_lt hx'))
  have h : HasDerivAt (fun z : ℂ => 1-z*q) (-q) (x:ℂ) := by
    simpa using ((hasDerivAt_id' (x:ℂ)).mul_const q).const_sub (1:ℂ)
  simpa only [neg_div] using (h.clog he).comp_ofReal

theorem primitiveLog_deriv (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt (primitiveLog a w) (-(partsD a w 0 x)) x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j (u : ℝ) => Complex.log (1-(u:ℂ)*reciprocal8 a w j))
    (A' := fun j => -(reciprocal8 a w j/(1-(x:ℂ)*reciprocal8 a w j)))
    (fun j _ => log_one_deriv _ (primitive_reciprocal_le hd j) hx hx')
  simpa [primitiveLog, partsD, Finset.sum_neg_distrib] using h

theorem partsD_integrable (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hy : 0 ≤ y) (hy' : y < 1) :
    IntervalIntegrable (partsD a w 0) volume 0 y := by
  apply ContinuousOn.intervalIntegrable_of_Icc hy
  unfold partsD
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_mul, zero_add]
  apply continuousOn_finset_sum
  intro i _
  exact continuousOn_const.div (by fun_prop) (fun _ hx => parts_factor_ne hd hx.1 (hx.2.trans_lt hy') i)

theorem primitiveLog_integral (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hy : 0 ≤ y) (hy' : y < 1) :
    primitiveLog a w y = -(∫ x in (0:ℝ)..y, partsD a w 0 x) := by
  have hdv : ∀ x ∈ uIcc 0 y, HasDerivAt (primitiveLog a w) (-(partsD a w 0 x)) x := by
    rw [uIcc_of_le hy]
    exact fun _ h => primitiveLog_deriv hd h.1 (h.2.trans_lt hy')
  have h : (∫ x in (0:ℝ)..y, -(partsD a w 0 x)) = primitiveLog a w y - primitiveLog a w 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdv (partsD_integrable hd hy hy').neg
  rw [intervalIntegral.integral_neg, show primitiveLog a w 0 = 0 by simp [primitiveLog], sub_zero] at h
  exact h.symm

/-- Integrate any pointwise disk containing the sum of the resolvents. -/
theorem primitiveLog_disk (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hy : 0 ≤ y) (hy' : y < 1)
    (C : ℝ → ℂ) (R : ℝ → ℝ) (hc : ContinuousOn C (Icc 0 y)) (hr : ContinuousOn R (Icc 0 y))
    (bound : ∀ x ∈ Icc 0 y, ‖partsD a w 0 x - C x‖ ≤ R x) :
    ‖primitiveLog a w y + (∫ x in (0:ℝ)..y, C x)‖ ≤ ∫ x in (0:ℝ)..y, R x := by
  have h : ‖∫ x in (0:ℝ)..y, partsD a w 0 x - C x‖ ≤ ∫ x in (0:ℝ)..y, R x := by
    apply intervalIntegral.norm_integral_le_of_norm_le hy
    · exact Filter.Eventually.of_forall fun x hx => bound _ ⟨hx.1.le, hx.2⟩
    · exact hr.intervalIntegrable_of_Icc hy
  rw [intervalIntegral.integral_sub (partsD_integrable hd hy hy') (hc.intervalIntegrable_of_Icc hy)] at h
  rw [primitiveLog_integral hd hy hy', neg_add_eq_sub, norm_sub_rev]
  exact h

/-- The disk arising from the distances of the critical points to zero. -/
theorem primitiveLog_weighted (hm : 0 < m) (ha : 1 < a)
    (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hw : (∑ i, ‖w i‖) ≤ (m:ℝ))
    (hy : 0 ≤ y) (hy' : y < 1) :
    ‖primitiveLog a w y + (∫ x in (0:ℝ)..y,
      ((m:ℂ)*((a:ℂ)*primitiveMean a w-(x:ℂ)^2))/(((a:ℂ)-x)*(1-(x:ℂ)^2)))‖ ≤
        ∫ x in (0:ℝ)..y, (m:ℝ)*x/((a-x)*(1-x^2)) := by
  have hb (x : ℝ) (hx : x ∈ Icc 0 y) : 0 < (a-x)*(1-x^2) :=
    mul_pos (sub_pos.mpr (hx.2.trans_lt (hy'.trans ha))) (by nlinarith [hx.1,hx.2])
  apply primitiveLog_disk hd hy hy'
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    simpa using Complex.ofReal_ne_zero.mpr (hb x hx).ne'
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => (hb x hx).ne')
  · exact fun x hx => weighted_disk hm ha hd hw hx.1 (hx.2.trans_lt hy')

theorem primitiveMean_norm (hm : 0 < m) (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) :
    ‖primitiveMean a w‖ ≤ 1 := by
  rw [primitiveMean, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => primitive_reciprocal_le hd i

/-- Common denominator of the disk from the mean. -/
def meanDen (μ : ℂ) (x : ℝ) := (1-x^2)*(1-2*x*μ.re+x^2)

theorem meanDen_pos {μ : ℂ} (hu : ‖μ‖ ≤ 1) (hx : 0 ≤ x) (hx' : x < 1) :
    0 < meanDen μ x := by
  apply mul_pos (by nlinarith : 0 < 1-x^2)
  nlinarith [mul_le_mul_of_nonneg_left (μ.re_le_norm.trans hu) hx, sq_pos_of_pos (sub_pos.mpr hx')]

/-- Center and radius for the sum of m terms. -/
def meanCenter (m : ℕ) (μ : ℂ) (x : ℝ) : ℂ :=
  (m:ℂ)*((1-(x:ℂ)^2)*(μ-x)+((x*(1-‖μ‖^2):ℝ):ℂ))/(meanDen μ x : ℂ)

def meanRadius (m : ℕ) (μ : ℂ) (x : ℝ) : ℝ :=
  (m:ℝ)*(x*(1-‖μ‖^2))/meanDen μ x

theorem partsD_mean_disk (hm : 0 < m) (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖)
    (hx : 0 ≤ x) (hx' : x < 1) :
    ‖partsD a w 0 x - meanCenter m (primitiveMean a w) x‖ ≤ meanRadius m (primitiveMean a w) x := by
  let q := reciprocal8 a w
  let v := fun i => q i / (1-(x:ℂ)*q i)
  let μ := primitiveMean a w
  let V := partsD a w 0 x / (m:ℂ)
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs : ∑ i, q i = (m:ℂ)*μ := (mul_div_cancel₀ _ hm').symm
  have ht : ∑ i, v i = (m:ℂ)*V := by
    rw [show (m:ℂ)*V = partsD a w 0 x from mul_div_cancel₀ _ hm']
    simp [partsD, v, q]
  have hv (i : Fin m) : v i = q i * (1+(x:ℂ)*v i) := by
    have hne : 1-(x:ℂ)*q i ≠ 0 := parts_factor_ne hd hx hx' i
    have hvp : v i * (1-(x:ℂ)*q i) = q i := div_mul_cancel₀ _ hne
    linear_combination hvp
  have h := resolvent_disk hm hx hx' (primitive_reciprocal_le hd) hs hv ht
  have hp := meanDen_pos (primitiveMean_norm hm hd) hx hx'
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  let T := (1-(x:ℂ)^2)*(μ-(x:ℂ))+((x*(1-‖μ‖^2):ℝ):ℂ)
  have he : partsD a w 0 x - meanCenter m μ x =
      (m:ℂ)*((meanDen μ x:ℂ)*V - T)/(meanDen μ x:ℂ) := by
    have he' : partsD a w 0 x = (m:ℂ)*V := (mul_div_cancel₀ _ hm').symm
    rw [he', meanCenter]
    dsimp only [T]
    have hb : (meanDen μ x:ℂ) ≠ 0 := hn
    field_simp
  rw [he, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg hp.le]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)) hp.le

/-- The first integrated disk of Section 6, before evaluating its scalar integrals. -/
theorem primitiveLog_mean (hm : 0 < m) (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖)
    (hy : 0 ≤ y) (hy' : y < 1) :
    ‖primitiveLog a w y + (∫ x in (0:ℝ)..y, meanCenter m (primitiveMean a w) x)‖ ≤
      ∫ x in (0:ℝ)..y, meanRadius m (primitiveMean a w) x := by
  have hp (x : ℝ) (hx : x ∈ Icc 0 y) :=
    meanDen_pos (primitiveMean_norm hm hd) hx.1 (hx.2.trans_lt hy')
  apply primitiveLog_disk hd hy hy'
  · unfold meanCenter
    refine ContinuousOn.div (by fun_prop) (by unfold meanDen; fun_prop) ?_
    exact fun x hx => Complex.ofReal_ne_zero.mpr (hp x hx).ne'
  · unfold meanRadius
    refine ContinuousOn.div (by fun_prop) (by unfold meanDen; fun_prop) ?_
    exact fun x hx => (hp x hx).ne'
  · exact fun _ hx => partsD_mean_disk hm hd hx.1 (hx.2.trans_lt hy')

end
end Borcea
