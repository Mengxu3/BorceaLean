import Borcea.ExRadBoundary

/-! For fixed critical radius the two real-axis endpoints have elementary bounds. -/
namespace Borcea.Exterior
open Real Set
noncomputable section

private theorem exp_minus {x : ℝ} (hx : 0 ≤ x) :
    1-x ≤ exp (-x-x^2/2) := by
  let f : ℝ → ℝ := fun t => (1-t)*exp (t+t^2/2)
  have h : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro t _
    have hd : HasDerivAt f (-t^2*exp (t+t^2/2)) t := by
      unfold f
      convert ((hasDerivAt_id' t).const_sub 1).mul
        (((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2)).exp) using 1
      try simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
      ring
    rw [hd.deriv,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have hh := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [f, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, exp_zero, mul_one] at hh
  rw [show -x-x^2/2 = -(x+x^2/2) by ring, exp_neg,← one_div, le_div_iff₀ (exp_pos _)]
  exact hh

theorem left_bound {p v a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y)
    (he : p = y/a) (hv : 1+p ≤ a*v) (R : ℝ) (hR : 0 ≤ R) :
    1-y/(a+R) ≤ exp (p*(v*R-(1+p/2))) := by
  let x := y/(a+R)
  have hx : 0 ≤ x := by unfold x; positivity
  have h₁ : p*a = y := (eq_div_iff ha.ne').mp he
  have h₂ : x*(a+R) = y := div_mul_cancel₀ _ (by positivity)
  have h₃ : (p-x)*a = x*R := by linarith
  have hd : 0 ≤ p-x := nonneg_of_mul_nonneg_left (by rw [h₃]; positivity) ha
  have hp := hx.trans (sub_nonneg.mp hd)
  have hh : (p-x)*(1+p) ≤ p*R*v := by
    calc
      _ ≤ (p-x)*(a*v) := mul_le_mul_of_nonneg_left hv hd
      _ = x*R*v := by rw [← mul_assoc,h₃]
      _ ≤ p*R*v := by
        have hpos : 0 ≤ v := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a*v) ha
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_nonneg.mp hd) hR) hpos
  exact (exp_minus hx).trans (exp_le_exp.mpr (by linarith only [hh,sq_nonneg (p-x)]))

private theorem turn {b c y a : ℝ} (ha : 1 < a) (hya : y ≤ a)
    (hc : c ≤ 3/2) (hb : 0 ≤ b)
    (hend : y-1 ≤ exp (b*(a-1)-c)) :
    ∀ d ∈ Icc 1 a, y-d ≤ d*exp (b*(a-d)-c) := by
  let f (d : ℝ) := y-d-d*exp (b*(a-d)-c)
  obtain ⟨d,hd,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le)
    (show ContinuousOn f (Icc 1 a) by unfold f; fun_prop)
  have ht : f d ≤ 0 := by
    rcases hd.1.eq_or_lt with h|h
    · subst d
      simpa only [f,mul_one,one_mul,sub_nonpos] using hend
    rcases hd.2.eq_or_lt with h'|h'
    · subst d
      unfold f
      exact sub_nonpos.mpr ((sub_nonpos.mpr hya).trans (by positivity))
    let E := exp (b*(a-d)-c)
    have he : 0 < E := exp_pos _
    have hmax := hm.isLocalMax (Icc_mem_nhds h h')
    have hder : HasDerivAt f (-1-E+b*d*E) d := by
      unfold f E
      convert ((hasDerivAt_id' d).const_sub y).sub ((hasDerivAt_id' d).mul
        ((((hasDerivAt_id' d).const_sub a).const_mul b).sub_const c).exp) using 1
      try simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
      ring
    have hz := hmax.hasDerivAt_eq_zero hder
    by_contra! hbad
    change 0 < y-d-d*E at hbad
    have hu : 1+E ≤ b*(a-d) := by
      linarith only [hz,mul_le_mul_of_nonneg_left (show d*E ≤ a-d by linarith) hb]
    have hx : b*(a-d)-c+1 ≤ E := add_one_le_exp _
    linarith
  intro D hD
  exact sub_nonpos.mp ((hm hD).trans ht)

theorem right_bound {a p v y : ℝ} (ha : 2 ≤ a) (hy : y ≤ a) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hv : 0 ≤ v) (hend : y-1 ≤ exp (p*(v*(a-1)-(1+p/2))))
    (R : ℝ) (hr : 0 ≤ R) (hr' : R ≤ a-1) :
    y/(a-R)-1 ≤ exp (p*(v*R-(1+p/2))) := by
  have hh : y-1 ≤ exp (p*v*(a-1)-p*(1+p/2)) := by
    convert hend using 2
    ring
  have H := turn (by linarith : 1 < a) hy (by nlinarith : p*(1+p/2) ≤ 3/2)
    (mul_nonneg h₀ hv) hh (a-R) (by constructor <;> linarith)
  rw [show p*v*(a-(a-R))-p*(1+p/2) = p*(v*R-(1+p/2)) by ring] at H
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < a-R)]
  linarith only [H]

end
end Borcea.Exterior
