import Borcea.LogDisk
import Borcea.Kernel
import Borcea.Remaining

/-! # Chord estimates on the central mesh

The real part of the continued logarithm suffices. The difference
estimate for the resolvent already proved for integration by parts
gives the concavity needed here without differentiating twice.
-/

open Set
namespace Borcea.Central
noncomputable section

variable {m : ℕ} (r : Residual m) {x u y : ℝ}

def g (x : ℝ) : ℝ := -(primitiveLog r.a r.w x).re / (m:ℝ)

theorem g_norm (hx : 0 ≤ x) (hx' : x < 1) :
    ‖endpointF9 r.a r.w x‖ = Real.exp (-(m:ℝ)*g r x) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  rw [← primitiveLog_exp r.closed hx hx', Complex.norm_exp, g, neg_div, neg_mul_neg,
    mul_div_cancel₀ _ hm.ne']

theorem g_bound (hx : 0 ≤ x) (hx' : x < 1) {b : ℝ} :
    ‖endpointF9 r.a r.w x‖ ≤ Real.exp (-(m:ℝ)*b) ↔ b ≤ g r x := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  rw [g_norm r hx hx', Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hm]

theorem g_deriv (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt (g r) ((partsD r.a r.w 0 x).re/(m:ℝ)) x := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (primitiveLog_deriv r.closed hx hx')
  simpa [g, Function.comp_def] using hd.neg.div_const (m:ℝ)

theorem factor_lower {q : ℂ} (hq : ‖q‖ ≤ 1) (hx : 0 ≤ x) :
    1-x ≤ ‖1-(x:ℂ)*q‖ := by
  have h := norm_sub_norm_le (1:ℂ) ((x:ℂ)*q)
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hx] at h
  linarith only [h, mul_le_of_le_one_right hx hq]

theorem kernel_upper (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ y) (hy : y < 1) :
    partsK r.a r.w 0 x u ≤ (m:ℝ)/(1-y)^2 := by
  have h₀ := hx.trans hxu
  have hp := sub_pos.mpr hy
  unfold partsK
  refine (Finset.sum_le_sum (g := fun _ => 1/(1-y)^2) ?_).trans_eq ?_
  · intro j _
    have hq := primitive_reciprocal_le r.closed j
    have he : (1-y)^2 ≤ ‖1-(u:ℂ)*reciprocal8 r.a r.w j‖ *
        ‖1-(x:ℂ)*reciprocal8 r.a r.w j‖ := by
      rw [sq]
      exact mul_le_mul (le_trans (by linarith) (factor_lower hq h₀))
        (le_trans (by linarith) (factor_lower hq hx)) hp.le (norm_nonneg _)
    rw [Complex.ofReal_zero, sub_zero, norm_mul]
    exact div_le_div₀ zero_le_one (by simpa using mul_le_mul hq hq (norm_nonneg _) zero_le_one)
      (by positivity) he
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem g_concave (hy : y < 1) :
    ConcaveOn ℝ (Icc 0 y) (fun t => g r t - (1/(2*(1-y)^2))*t^2) := by
  let K := 1/(2*(1-y)^2)
  let F := fun t => g r t - K*t^2
  have h (t : ℝ) (ht : t ∈ Icc 0 y) :
      HasDerivAt F ((partsD r.a r.w 0 t).re/(m:ℝ) - 2*K*t) t := by
    have hd := (g_deriv r ht.1 (ht.2.trans_lt hy)).sub (((hasDerivAt_id' t).pow 2).const_mul K)
    unfold F
    convert hd using 1
    ring
  change ConcaveOn ℝ (Icc 0 y) F
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro a ha b hb hab
  have ha' := interior_subset ha
  have hb' := interior_subset hb
  rw [(h _ ha').deriv, (h _ hb').deriv]
  have hd := parts_difference r.closed 0 hb'.1 (hb'.2.trans_lt hy) ha'.1 (ha'.2.trans_lt hy)
  have h₁ := (Complex.re_le_norm _).trans (hd.trans (mul_le_mul_of_nonneg_left
    (kernel_upper r ha'.1 hab hb'.2 hy) (abs_nonneg _)))
  rw [Complex.sub_re, abs_of_nonneg (sub_nonneg.mpr hab)] at h₁
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have he : (m:ℝ)/(1-y)^2 = (m:ℝ)*2*K := by unfold K; field_simp [sub_pos.mpr hy]
  rw [he] at h₁
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sub, mul_div_cancel₀ _ hm.ne', mul_sub, mul_div_cancel₀ _ hm.ne']
  linarith only [h₁]

theorem chord (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ y) (hy : y < 1) :
    (y-u)*g r x+(u-x)*g r y ≤ (y-x)*(g r u + (1/(2*(1-y)^2))*(u-x)*(y-u)) := by
  rcases eq_or_lt_of_le (hxu.trans hu) with h|h
  · have e := le_antisymm hxu (hu.trans_eq h.symm)
    rw [← h, ← e]; ring_nf; exact le_rfl
  have hp := sub_pos.mpr h
  have he : (y-u)/(y-x) + (u-x)/(y-x) = 1 := by
    rw [← add_div, div_eq_iff hp.ne']; ring
  have hc := (g_concave r hy).2 (show x ∈ Icc 0 y from ⟨hx,h.le⟩)
    (show y ∈ Icc 0 y from ⟨hx.trans h.le,le_rfl⟩)
    (div_nonneg (sub_nonneg.mpr hu) hp.le) (div_nonneg (sub_nonneg.mpr hxu) hp.le) he
  simp only [smul_eq_mul] at hc
  rw [show (y-u)/(y-x)*x+(u-x)/(y-x)*y=u by field_simp; ring,
    div_mul_eq_mul_div, div_mul_eq_mul_div (u-x), ← add_div, div_le_iff₀ hp] at hc
  linarith only [hc]


theorem chord_correction (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ y) (hy : y < 1)
    {k : ℝ} (hl : k*x^2 ≤ g r x) (hr : k*y^2 ≤ g r y) :
    k*u^2 - max 0 (1/(2*(1-y)^2)-k)*(y-x)^2/4 ≤ g r u := by
  rcases eq_or_lt_of_le (hxu.trans hu) with h|h
  · rw [← h, ← le_antisymm hxu (hu.trans_eq h.symm)]
    simpa using hl
  let K := 1/(2*(1-y)^2)
  have h₁ : k*u^2-(K-k)*(u-x)*(y-u) ≤ g r u := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    unfold K
    linarith only [chord r hx hxu hu hy, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hxu)]
  have h₂ : (u-x)*(y-u) ≤ (y-x)^2/4 := by nlinarith [sq_nonneg (x+y-2*u)]
  have h₃ := mul_le_mul (le_max_right 0 (K-k)) h₂
    (mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hu)) (le_max_left _ _)
  change k*u^2 - max 0 (K-k)*(y-x)^2/4 ≤ g r u
  linarith only [h₁,h₃]

theorem chord_ratio (hx : 0 < x) (hxu : x ≤ u) (hu : u ≤ y) (hy : y < 1)
    {k : ℝ} (hl : k*x^2 ≤ g r x) (hr : k*y^2 ≤ g r y) :
    (k - max 0 (1/(2*(1-y)^2)-k)*(y-x)^2/(4*x^2))*u^2 ≤ g r u := by
  refine le_trans ?_ (chord_correction r hx.le hxu hu hy hl hr)
  let D := max 0 (1/(2*(1-y)^2)-k)*(y-x)^2
  have hD : 0 ≤ D := mul_nonneg (le_max_left _ _) (sq_nonneg _)
  change (k-D/(4*x^2))*u^2 ≤ k*u^2-D/4
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxu 2) hD]

theorem chord_lower (h : x < y) (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ y) (hy : y < 1)
    {l b : ℝ} (hl : l ≤ g r x) (hr : b ≤ g r y) :
    ((y-u)*l+(u-x)*b)/(y-x) - (y-x)^2/(8*(1-y)^2) ≤ g r u := by
  have hp := sub_pos.mpr h
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  refine le_trans ?_ ((chord r hx hxu hu hy).trans ?_)
  · exact add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hxu))
  rw [mul_comm (g r u + _) (y-x)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply add_le_add_left
  field_simp [sub_pos.mpr hy]
  nlinarith [sq_nonneg (x+y-2*u)]

end
end Borcea.Central
