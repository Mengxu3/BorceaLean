import Borcea.Core

/-!
# Rational enclosures for cosine in half-turns

Successive monotonicity arguments give global fourth and sixth order
bounds, with no restriction on the sign of cosine. The constants are
rounded outward using the certified endpoints 3.1415 and 3.1416.
-/
open Real
namespace Borcea.Small
noncomputable section

private theorem from_deriv {f g : ℝ → ℝ}
    (h : ∀ x, HasDerivAt f (g x) x) (h0 : f 0 = 0)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
      (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hg t (interior_subset ht))
  exact h0.ge.trans (hm (Set.left_mem_Ici) (Set.mem_Ici.mpr hx) hx)

theorem sin_cubic {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  apply sub_nonneg.mp
  refine from_deriv (f := fun t => sin t - (t-t^3/6)) (g := fun t => cos t - (1-t^2/2))
    ?_ (by norm_num) (fun _ _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos) hx
  intro t
  convert (hasDerivAt_sin t).fun_sub
    ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)) using 1
  norm_num
  ring

theorem cos_quartic {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1-x^2/2 + x^4/24 := by
  apply sub_nonneg.mp
  refine from_deriv (f := fun t => 1-t^2/2+t^4/24-cos t)
    (g := fun t => sin t - (t-t^3/6)) ?_ (by norm_num)
    (fun t ht => sub_nonneg.mpr (sin_cubic ht)) hx
  intro t
  convert ((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
    ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (hasDerivAt_cos t) using 1
  norm_num
  ring

theorem sin_quintic {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x^3/6 + x^5/120 := by
  apply sub_nonneg.mp
  refine from_deriv (f := fun t => t-t^3/6+t^5/120-sin t)
    (g := fun t => 1-t^2/2+t^4/24-cos t) ?_ (by norm_num)
    (fun t ht => sub_nonneg.mpr (cos_quartic ht)) hx
  intro t
  convert (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
    ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (hasDerivAt_sin t) using 1
  norm_num
  ring

theorem cos_sextic {x : ℝ} (hx : 0 ≤ x) :
    1-x^2/2 + x^4/24 - x^6/720 ≤ cos x := by
  apply sub_nonneg.mp
  refine from_deriv (f := fun t => cos t - (1-t^2/2+t^4/24-t^6/720))
    (g := fun t => t-t^3/6+t^5/120-sin t) ?_ (by norm_num)
    (fun t ht => sub_nonneg.mpr (sin_quintic ht)) hx
  intro t
  convert (hasDerivAt_cos t).fun_sub
    (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720)) using 1
  norm_num
  ring

private theorem pi_coefficients :
    493/100 ≤ π^2/2 ∧ π^2/2 ≤ 494/100 ∧ 405/100 ≤ π^4/24 ∧
    π^4/24 ≤ 406/100 ∧ π^6/720 ≤ 134/100 := by
  have hl (n : ℕ) : (3.1415:ℝ)^n ≤ π^n :=
    pow_le_pow_left₀ (by norm_num) pi_gt_d4.le n
  have hu (n : ℕ) : π^n ≤ (3.1416:ℝ)^n :=
    pow_le_pow_left₀ pi_pos.le pi_lt_d4.le n
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hl 2]
  · linarith only [hu 2]
  · linarith only [hl 4]
  · linarith only [hu 4]
  · linarith only [hu 6]

theorem cos_lower_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - (494/100)*x^2 + (405/100)*x^4 - (134/100)*x^6 ≤ cos (π*x) := by
  obtain ⟨_,h₂,h₄,_,h₆⟩ := pi_coefficients
  refine le_trans ?_ (cos_sextic (mul_nonneg pi_pos.le hx))
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg x),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_right h₆ (show 0 ≤ x^6 by positivity)]

theorem cos_upper_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cos (π*x) ≤ 1 - (493/100)*x^2 + (406/100)*x^4 := by
  obtain ⟨h₂,_,_,h₄,_⟩ := pi_coefficients
  refine le_trans (cos_quartic (mul_nonneg pi_pos.le hx)) ?_
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg x),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ x^4 by positivity)]

theorem cos_lower {x : ℝ} (hx : 0 ≤ x) (_hu : x ≤ 3/4) :
    1 - (494/100)*x^2 + (405/100)*x^4 - (134/100)*x^6 ≤ cos (π*x) :=
  cos_lower_nonneg hx

theorem cos_upper {x : ℝ} (hx : 0 ≤ x) (_hu : x ≤ 3/4) :
    cos (π*x) ≤ 1 - (493/100)*x^2 + (406/100)*x^4 :=
  cos_upper_nonneg hx

end
end Borcea.Small
