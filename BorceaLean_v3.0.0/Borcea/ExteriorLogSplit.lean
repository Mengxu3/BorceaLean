import Borcea.ExteriorLogScalar

/-!
# One and two interval estimates for the exterior integral

The reciprocal tangent with denominator A gives a primitive with
derivative x times a square divided by (1+x)(1-tx). We choose A as
the weighted average of that denominator on each interval.
-/

namespace Borcea.Exterior
noncomputable section
open Real Set

variable {t x y l r A : ℝ}

theorem b_eq (hx : 0 ≤ x) (hx' : t*x < 1) :
    b t x = (log (1+x)-log (1-t*x))/(1+t) := by
  have hp := sub_pos.mpr hx'
  unfold b k
  rw [show 1+x/(1-t*x)*(1+t)=(1+x)/(1-t*x) by simp only [div_eq_mul_inv]; linear_combination -(mul_inv_cancel₀ hp.ne'),
    Real.log_div (by positivity) hp.ne']

private def prim (t x : ℝ) := -log (1-t*x)/t - (log (1+x)-log (1-t*x))/(1+t)
private def moment (t x : ℝ) := x^2/2+(1-t)*x^3/3-t*x^4/4

private theorem prim_deriv (ht : 0 < t) (hx : 0 ≤ x) (hx' : t*x < 1) :
    HasDerivAt (prim t) (x/((1+x)*(1-t*x))) x := by
  have h₁ := sub_pos.mpr hx'
  have h₂ : 0 < 1+x := by positivity
  have h₃ : 0 < 1+t := by positivity
  have hd := (((hasDerivAt_id' x).const_mul t).const_sub 1).log h₁.ne'
  have he := ((hasDerivAt_id' x).const_add 1).log h₂.ne'
  unfold prim
  convert (hd.neg.div_const t).sub ((he.sub hd).div_const (1+t)) using 1
  dsimp
  field_simp [h₁.ne']
  simp only [div_eq_mul_inv]
  linear_combination -(mul_inv_cancel₀ h₁.ne')

private theorem moment_deriv (t x : ℝ) : HasDerivAt (moment t) (x*((1+x)*(1-t*x))) x := by
  have h := hasDerivAt_id' x
  unfold moment
  convert (((h.pow 2).div_const 2).add (((h.pow 3).const_mul (1-t)).div_const 3)).sub
    (((h.pow 4).const_mul t).div_const 4) using 1
  norm_num
  ring

private theorem tangent (ht : 0 < t) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : t*r < 1)
    (ha : 0 < A) (hm : moment t r - moment t l = A*(r^2-l^2)/2) :
    (r^2-l^2)/(2*A) ≤ base t r - base t l := by
  rcases eq_or_lt_of_le hlr with he|he
  · simp [he]
  let f (x : ℝ) := A^2*prim t x-A*x^2+moment t x
  let g (x : ℝ) := A^2*(x/((1+x)*(1-t*x)))-A*(2*x)+x*((1+x)*(1-t*x))
  have hg (x : ℝ) (hx : x ∈ Icc l r) : HasDerivAt f (g x) x := by
    have hp := prim_deriv ht (hl.trans hx.1)
      ((mul_le_mul_of_nonneg_left hx.2 ht.le).trans_lt hr)
    have hd := ((hp.const_mul (A^2)).sub
      (((hasDerivAt_id' x).pow 2).const_mul A)).add (moment_deriv t x)
    unfold f g
    convert hd using 1
    norm_num
  have hc : ContinuousOn f (Icc l r) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he'⟩ := exists_hasDerivAt_eq_slope f g he hc
    (fun x hx => hg x (Ioo_subset_Icc_self hx))
  have hx0 := hl.trans hx.1.le
  have hx1 := (mul_le_mul_of_nonneg_left hx.2.le ht.le).trans_lt hr
  have h₀ : 0 ≤ g x := by
    let D := (1+x)*(1-t*x)
    have hD : 0 < D := mul_pos (by positivity) (sub_pos.mpr hx1)
    change 0 ≤ A^2*(x/D)-A*(2*x)+x*D
    apply (mul_le_mul_iff_left₀ hD).mp
    rw [zero_mul,add_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ hD.ne']
    linarith only [mul_nonneg hx0 (sq_nonneg (A-D))]
  rw [he',le_div_iff₀ (sub_pos.mpr he),zero_mul] at h₀
  have h1 : t*l < 1 := (mul_le_mul_of_nonneg_left hlr ht.le).trans_lt hr
  rw [base, base, b_eq (hl.trans hlr) hr, b_eq hl h1]
  change (r^2-l^2)/(2*A) ≤ prim t r - prim t l
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ ha).mp
  dsimp [f] at h₀
  linarith only [h₀,hm]

theorem jensen (ht : 0 < t) (hy : 0 ≤ y) (hy' : t*y < 1) :
    y^2/(2+4*(1-t)*y/3-t*y^2) ≤ base t y := by
  let A := 1+2*(1-t)*y/3-t*y^2/2
  have hA : 0 < A := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hy'.le hy]
  have h := tangent ht le_rfl hy hy' hA (by unfold moment A; ring)
  rw [show base t 0 = 0 by simp [base,b,k],sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero] at h
  rwa [show 2+4*(1-t)*y/3-t*y^2 = 2*A by unfold A;ring]

theorem splitlog (ht : 0 < t) (hy : 0 ≤ y) (hy' : t*y < 1) :
    3*y^2/(24+8*(1-t)*y-3*t*y^2) + 27*y^2/(72+56*(1-t)*y-45*t*y^2) ≤ base t y := by
  let A := 1+(1-t)*y/3-t*y^2/8
  let B := 1+7*(1-t)*y/9-5*t*y^2/8
  have hA : 0 < A := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hy'.le hy]
  have hB : 0 < B := by dsimp [B]; nlinarith [mul_le_mul_of_nonneg_right hy'.le hy]
  have hm : 0 ≤ y/2 := by positivity
  have hl := tangent ht le_rfl hm (by linarith : t*(y/2)<1) hA (by unfold moment A; ring)
  have hu := tangent ht hm (by linarith : y/2 ≤ y) hy' hB (by unfold moment B; ring)
  rw [show base t 0 = 0 by simp [base,b,k]] at hl
  rw [show 24+8*(1-t)*y-3*t*y^2 = 24*A by unfold A;ring,
    show 72+56*(1-t)*y-45*t*y^2 = 72*B by unfold B;ring,
    show 3*y^2/(24*A) = ((y/2)^2 - 0^2)/(2*A) by ring,
    show 27*y^2/(72*B) = (y^2 - (y/2)^2)/(2*B) by ring]
  linarith only [hl,hu]


/-- Simultaneous monotonicity for b and the correction used in v. -/
private theorem diff_deriv {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (h : t*x < 1) :
    HasDerivAt (fun z => b t z - z/(1+z))
      (1/((1+x)*(1-t*x)) - 1/(1+x)^2) x := by
  have h₁ := sub_pos.mpr h
  have h₂ : 0 < 1+x := by positivity
  have h₃ : 0 < 1+t := by positivity
  have hp : 0 < 1+x/(1-t*x)*(1+t) := by positivity
  have h₄ := hasDerivAt_id' x
  have ha := h₄.div ((h₄.const_mul t).const_sub 1) h₁.ne'
  have hb := (((ha.mul_const (1+t)).const_add 1).log hp.ne').div_const (1+t)
  have hc := h₄.div (h₄.const_add 1) h₂.ne'
  unfold b k
  convert hb.sub hc using 1
  dsimp
  rw [show 1+x/(1-t*x)*(1+t)=(1+x)/(1-t*x) by simp only [div_eq_mul_inv]; linear_combination -(mul_inv_cancel₀ h₁.ne')]
  field_simp [h₁.ne']
  ring

theorem b_mono {t T y Y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T)
    (hy : 0 ≤ y) (hy' : y ≤ Y) (h : T*Y < 1) :
    b t y ≤ b T Y ∧ b t y-y/(1+y) ≤ b T Y-Y/(1+Y) := by
  have hT := ht.trans ht'
  have hY := hy.trans hy'
  have hp (x : ℝ) (hx : x ≤ Y) : T*x < 1 :=
    (mul_le_mul_of_nonneg_left hx hT).trans_lt h
  let f := fun (t x : ℝ) => b t x - x/(1+x)
  have h₁ : f t y ≤ f T y := by
    rcases eq_or_lt_of_le hy with hy|hy
    · simp [f,← hy,b,k]
    let g := fun (t x : ℝ) => 1/((1+x)*(1-t*x)) - 1/(1+x)^2
    have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) y) :
        HasDerivAt (fun x => f T x - f t x) (g T x - g t x) x :=
      (diff_deriv hT hx.1 (hp x (hx.2.trans hy'))).sub (diff_deriv ht hx.1
        ((mul_le_mul_of_nonneg_right ht' hx.1).trans_lt (hp x (hx.2.trans hy'))))
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hy
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
    have hx₀ := hx.1.le
    have h₀ : 0 ≤ g T x - g t x := by
      apply sub_nonneg.mpr
      apply sub_le_sub _ le_rfl
      exact one_div_le_one_div_of_le (mul_pos (by positivity)
        (sub_pos.mpr (hp x (hx.2.le.trans hy'))))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_right ht' hx₀) _) (by positivity))
    rw [he,le_div_iff₀ (sub_pos.mpr hy),zero_mul] at h₀
    have h₀' (t : ℝ) : f t 0 = 0 := by simp [f,b,k]
    simp only [h₀',sub_zero] at h₀
    exact sub_nonneg.mp h₀
  have h₂ : f T y ≤ f T Y := by
    rcases eq_or_lt_of_le hy' with hy'|hy'
    · rw [hy']
    have hd (x : ℝ) (hx : x ∈ Icc y Y) := diff_deriv hT (hy.trans hx.1) (hp x hx.2)
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (f T) _ hy'
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
    have hx₀ := hy.trans hx.1.le
    have h₀ : 0 ≤ 1/((1+x)*(1-T*x)) - 1/(1+x)^2 := by
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (mul_pos (by positivity) (sub_pos.mpr (hp x hx.2.le)))
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    rw [he,le_div_iff₀ (sub_pos.mpr hy'),zero_mul] at h₀
    exact sub_nonneg.mp h₀
  have h₃ := h₁.trans h₂
  have h₄ : y/(1+y) ≤ Y/(1+Y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hy']
  unfold f at h₃
  exact ⟨by linarith only [h₃,h₄],h₃⟩

end
end Borcea.Exterior
