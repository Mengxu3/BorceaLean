import Borcea.Remaining

/-! # A small-translation quadratic bound

For translations at most .06, splitting the shifted radius at 1/2
suffices. Below 1/2 use an affine minorant of the exponential.
Above it use the ordinary bound for a square root.
-/

namespace Borcea.Translation
noncomputable section

theorem log_slope {v : ℝ} (hv : v ≤ 12/100) :
    -Real.log (1-v) ≤ v + 57/100*v^2 := by
  let f (t : ℝ) := Real.log (1-t*v) + t*v + 57/100*(t*v)^2
  let g (t : ℝ) := -v/(1-t*v) + v + 57/100*(2*(t*v)*v)
  have ht' {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : t*v ≤ 12/100 := by
    linarith only [mul_le_mul_of_nonneg_left hv ht.1, ht.2]
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have hp : 1-t*v ≠ 0 := by linarith [ht' ht]
    have d := (hasDerivAt_id' t).mul_const v
    have a := (((d.const_sub 1).log hp).add d).add ((d.pow 2).const_mul (57/100))
    simpa [f, g] using a
  have hc : ContinuousOn f (Set.Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have htv := ht' (Set.Ioo_subset_Icc_self ht)
  have h : 0 ≤ g t := by
    have hp : 0 < 1-t*v := by linarith
    have hq : 0 ≤ 14 - 114*(t*v) := by linarith
    unfold g
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [mul_nonneg (mul_nonneg ht.1.le (sq_nonneg v)) hq]
  rw [he] at h
  simp [f] at h
  linarith

private theorem small_sqrt {w h s : ℝ} (hw₀ : -(6/100) ≤ w) (hw : w ≤ 1/2)
    (hp : 0 < h) (hh : h ≤ 112/100) (hs : 0 ≤ s) (hs' : s ≤ (6/100)^2) :
    h * Real.sqrt (w^2+s) ≤ Real.exp (h*w-1) := by
  have ht : -(8/100) ≤ h*w := by linarith [mul_le_mul_of_nonneg_left hw₀ hp.le]
  have ht' : h*w ≤ 56/100 := by linarith [mul_le_mul_of_nonneg_left hw hp.le]
  have hsq : h^2*s ≤ 5/1000 := by
    have he : h^2 ≤ (112/100)^2 := by gcongr
    linarith [mul_le_mul he hs' hs (by norm_num)]
  calc
    _ ≤ 3/4 * (h*w+1/4) := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [hsq, ht', ht,
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ht)]
    _ ≤ Real.exp (-(1/4)) * Real.exp (h*w-3/4) := by
      exact mul_le_mul (by linarith [Real.add_one_le_exp (-(1/4))])
        (by linarith [Real.add_one_le_exp (h*w-3/4)]) (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem large_sqrt {w h s : ℝ} (hw : 1/2 ≤ w) (hp : 0 < h) (hs : 0 ≤ s) :
    h * Real.sqrt (w^2+s) ≤ Real.exp (h*w-1+2*s) := by
  have hwp : 0 < w := by linarith
  have hsq : Real.sqrt (w^2+s) ≤ w*(1+2*s) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hx : 1 ≤ 4*w^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hx hs, sq_nonneg (w*s)]
  rw [Real.exp_add]
  refine (mul_le_mul_of_nonneg_left hsq hp.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (by linarith [Real.add_one_le_exp (h*w-1)])
    (by linarith [Real.add_one_le_exp (2*s)]) (by positivity) (Real.exp_pos _).le

theorem quadratic {v w s : ℝ} (hv₀ : -(12/100) ≤ v) (hv : v ≤ 12/100)
    (hw : -(6/100) ≤ w) (hs : 0 ≤ s) (hs' : s ≤ (6/100)^2) :
    Real.sqrt (w^2+s) ≤ Real.exp ((1-v)*w - 1 + 2*s + v + 57/100*v^2) := by
  have hp : 0 < 1-v := by linarith
  have hh : 1-v ≤ 112/100 := by linarith
  have he : (1-v) * Real.sqrt (w^2+s) ≤ Real.exp ((1-v)*w-1+2*s) := by
    rcases le_total w (1/2) with h|h
    · exact (small_sqrt hw h hp hh hs hs').trans (Real.exp_le_exp.mpr (by linarith))
    · exact large_sqrt h hp hs
  apply le_of_mul_le_mul_left _ hp
  refine he.trans ?_
  conv => rhs; lhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [log_slope hv]

end
end Borcea.Translation
