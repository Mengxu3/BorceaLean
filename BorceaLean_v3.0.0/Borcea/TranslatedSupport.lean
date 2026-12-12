import Borcea.TranslatedDirections
import Borcea.TranslatedScalar

/-! # Summing the two affine majorants

The exponential form includes zero distances and removes any need for
a convention about the logarithm at zero.
-/

namespace Borcea
noncomputable section

def DoubleSupport (z x y X C t L u v : ℝ) : Prop :=
  ∀ R d f : ℝ, 0 ≤ R → d^2+f^2 = 1 →
    Real.sqrt ((R-z*d)^2 + z^2*f^2) ≤ Real.exp ((t-x*d-y*f)*R+L+u*d+v*f) ∧
    Real.sqrt ((R-z*d)^2 + z^2*f^2) ≤ Real.exp ((t-X-(x*d+y*f)/2)*R+L+u*d+v*f+C)

namespace Translation
variable {z x y X C t L u v : ℝ}

private theorem support_unit (hs : DoubleSupport z x y X C t L u v)
    (b e : ℂ) (he : ‖e‖ = 1) (hb : (‖b‖:ℂ)*e = b) :
    ‖(z:ℂ)-b‖ ≤ Real.exp (t*‖b‖ - (x*b.re+y*b.im) + L + u*e.re+v*e.im - excess x y X C b) := by
  have hu : e.re^2+e.im^2=1 := by
    have h := dot_self7 e
    rw [dot7, he] at h
    linarith
  have hr : ‖b‖ * e.re = b.re := by simpa using congrArg Complex.re hb
  have hi : ‖b‖ * e.im = b.im := by simpa using congrArg Complex.im hb
  have heq : Real.sqrt ((‖b‖-z*e.re)^2 + z^2*e.im^2) = ‖(z:ℂ)-b‖ := by
    have h : (‖b‖-z*e.re)^2 + z^2*e.im^2 = ‖(z:ℂ)-b‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, ← hr, ← hi]
      have hz := congrArg (fun a : ℝ => a * (z^2-‖b‖^2)) hu
      dsimp only at hz
      linarith only [hz]
    rw [h, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨h₀,h₁⟩ := hs ‖b‖ e.re e.im (norm_nonneg _) hu
  rw [heq] at h₀ h₁
  unfold excess
  rcases le_total (X*‖b‖-(x*b.re+y*b.im)/2-C) 0 with h|h
  · rw [max_eq_left h, ← hr, ← hi]
    exact h₀.trans_eq (congrArg Real.exp (by ring))
  · rw [max_eq_right h, ← hr, ← hi]
    exact h₁.trans_eq (congrArg Real.exp (by ring))

private theorem lower_direction (u v : ℝ) (e : ℂ) (he : ‖e‖ ≤ 1) :
    ∃ f : ℂ, ‖f‖ = 1 ∧ u*f.re+v*f.im ≤ u*e.re+v*e.im := by
  by_cases h : e = 0
  · subst e
    rcases le_total u 0 with hu|hu
    · exact ⟨1, norm_one, by simpa using hu⟩
    · exact ⟨-1, by simp, by simp [hu]⟩
  have hn : ‖unitDirection7 e‖ = 1 := unitDirection_norm7 h
  have hz : (‖e‖:ℂ) * unitDirection7 e = e :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
  have hr : ‖e‖ * (unitDirection7 e).re = e.re := by simpa using congrArg Complex.re hz
  have hi : ‖e‖ * (unitDirection7 e).im = e.im := by simpa using congrArg Complex.im hz
  rcases le_total (u*(unitDirection7 e).re + v*(unitDirection7 e).im) 0 with h'|h'
  · refine ⟨_, hn, ?_⟩
    rw [← hr, ← hi]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) h']
  · refine ⟨-unitDirection7 e, by rw [norm_neg, hn], ?_⟩
    rw [Complex.neg_re, Complex.neg_im, ← hr, ← hi]
    linarith only [h', mul_nonneg (norm_nonneg e) h']


/-- Product of the paired supports for any list of roots with chosen
directions, allowing coordinates rotated about the median. -/
theorem support_product {m : ℕ} (b e : Fin m → ℂ)
    (he : ∀ i, b i ≠ 0 → e i = unitDirection7 (b i))
    (hb : ∀ i, ‖e i‖ ≤ 1) (hs : DoubleSupport z x y X C t L u v) :
    (∏ i, ‖(z:ℂ)-b i‖) ≤ Real.exp (t*(∑ i, ‖b i‖) -
      (x*(∑ i, b i).re+y*(∑ i, b i).im)+m*L+u*(∑ i, e i).re+v*(∑ i, e i).im -
      ∑ i, excess x y X C (b i)) := by
  let A := fun i => t*‖b i‖ - (x*(b i).re + y*(b i).im) + L +
    u*(e i).re + v*(e i).im - excess x y X C (b i)
  have h (i : Fin m) : ‖(z:ℂ)-b i‖ ≤ Real.exp (A i) := by
    by_cases h : b i = 0
    · obtain ⟨f,hf,hl⟩ := lower_direction u v (e i) (hb i)
      refine (support_unit hs (b i) f hf (by simp [h])).trans (Real.exp_le_exp.mpr ?_)
      dsimp [A]
      linarith only [hl]
    · refine support_unit hs _ _ ?_ ?_
      · rw [he i h, unitDirection_norm7 h]
      · rw [he i h, unitDirection7, mul_div_cancel₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  dsimp only [A]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Complex.re_sum, ← Complex.im_sum]

theorem support {m : ℕ} (r : Residual m) (hs : DoubleSupport z x y X C t L u v) :
    (∏ i, ‖(z:ℂ)-r.y i‖) ≤
      Real.exp (t*((m:ℝ)+1-r.a) - (x*(∑ i, r.y i).re+y*(∑ i, r.y i).im) +
        m*L - u - ∑ i, excess x y X C (r.y i)) := by
  obtain ⟨e, he, hb, heq⟩ := r.directions
  have hbudget : (∑ i, ‖r.y i‖) = (m:ℝ)+1-r.a := by
    have h' := r.budget
    simp only [totalBudget, otherBudget, sub_zero, Complex.norm_of_nonneg r.pos.le] at h'
    linarith
  simpa only [hbudget,heq,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,
    neg_zero,mul_zero,add_zero,mul_neg,mul_one,sub_eq_add_neg] using support_product r.y e he hb hs

end Translation
end
end Borcea
