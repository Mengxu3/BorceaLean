import Borcea.Remaining
import Borcea.ExteriorLogScalar

/-! From one logarithmic inequality to the full product. -/

namespace Borcea.Exterior
noncomputable section
open Real

namespace Log

variable {r t d ω D K y A C : ℝ}

/-- Combine the radial and directional penalties using a common
coefficient. -/
theorem weighted (ht : 0 < t) (hr : r ≤ 1) (hw : 0 ≤ r+ω) (hd : 0 < d)
    (hd' : d ≤ D) (hg : r*(D-d) ≤ D*(1-r)+t*D*(r+ω)) (hk : 0 ≤ K)
    {B U V : ℝ} (hb : B = log (1+K*D)/D) (hu : U = K/(1+K*D)^2)
    (hv : V = t*(B-K/(1+K*D))) (hv' : V ≤ 2*U)
    (hc : C ≤ 2*B-K) (hc' : C ≤ U-V) :
    r*(log (1+K*d)/d) - K/(1+K*d)^2*(r+ω) ≤ B-C*(1+ω) := by
  let x := (1+K*D)/(1+K*d)
  have hD := hd.trans_le hd'
  have hp : 0 < 1+K*D := by positivity
  have hp' : 0 < 1+K*d := by positivity
  have hx : 1 ≤ x := by unfold x; rw [le_div_iff₀ hp']; nlinarith
  have h0 : 0 ≤ U := by rw [hu]; positivity
  have he : K/(1+K*d)^2 = U*x^2 := by unfold x; rw [hu]; field_simp
  have hw' : C ≤ K/(1+K*d)^2 - V*x := by
    rw [he]
    linarith only [hc', mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hv'),
      mul_nonneg h0 (sq_nonneg (x-1))]
  have hh := secant ht hr hw hd hd' hg hk (show x = _ from rfl)
  rw [← hb] at hh
  have hs : t*(r+ω)*x*(B-K/(1+K*D)) = (r+ω)*x*V := by rw [hv]; ring
  rw [hs] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hw' hw,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hr)]

private theorem shifted (q : ℂ) (K : ℝ) (hk : 0 ≤ K) :
    ‖1 - (K:ℂ)*q‖ ≤ exp (log (1+K*‖q‖) - K/(1+K*‖q‖)^2*(‖q‖+q.re)) := by
  have hp : 0 < 1+K*‖q‖ := by positivity
  have hsq : ‖1 - (K:ℂ)*q‖^2 = (1+K*‖q‖)^2 - 2*K*(‖q‖+q.re) := by
    suffices ‖1 - (K:ℂ)*q‖^2 = 1 - 2*K*q.re + K^2*‖q‖^2 by rw [this]; ring
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  apply le_of_sq_le_sq _ (exp_pos _).le
  let z := -(K/(1+K*‖q‖)^2*(‖q‖+q.re))
  rw [hsq, sub_eq_add_neg (log _), exp_add, exp_log hp, mul_pow, sq (exp _), ← exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (z+z)) (sq_nonneg _))
  apply le_of_eq
  unfold z
  field_simp
  ring

private theorem shifted_penalty (q : ℂ) (ht : 0 < t) (ht' : t ≤ 1/2) (hq : ‖q‖ ≤ 1)
    (ha : 0 ≤ A) (he : ‖q-(t:ℂ)‖ = A*‖q‖) (hk : 0 ≤ k t y)
    (hv : v t y ≤ 2*u t y)
    (hc : C ≤ 2*b t y-k t y) (hc' : C ≤ u t y-v t y) :
    ‖1 - (k t y:ℂ)*(q-(t:ℂ))‖ ≤ exp (A*(b t y-C)-C*(q.re-t)) := by
  let d := ‖q-(t:ℂ)‖
  rcases eq_or_lt_of_le (norm_nonneg (q-(t:ℂ))) with h|h
  · have hh := sub_eq_zero.mp (norm_eq_zero.mp h.symm)
    rw [hh,Complex.norm_of_nonneg ht.le,sub_self,norm_zero] at he
    have hA : A = 0 := (mul_eq_zero.mp he.symm).resolve_right ht.ne'
    simp [hh,hA]
  have hd : 0 < d := h
  let ω := ‖q‖*(q.re-t)/d
  have hw : 0 ≤ ‖q‖+ω := by
    have h0 := (abs_le.mp (Complex.abs_re_le_norm (q-(t:ℂ)))).1
    simp only [Complex.sub_re,Complex.ofReal_re] at h0
    have hh : -‖q‖ ≤ ω := by
      unfold ω
      rw [le_div_iff₀ hd]
      change -d ≤ q.re-t at h0
      linarith only [mul_le_mul_of_nonneg_left h0 (norm_nonneg q)]
    linarith
  have h₁ : d ≤ 1+t := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_of_nonneg ht.le]
    exact add_le_add_right hq t
  have h₂ : t-‖q‖ ≤ d := by
    have hl := norm_sub_norm_le (t:ℂ) q
    rwa [Complex.norm_of_nonneg ht.le,norm_sub_rev] at hl
  have h₃ : 2*t*d*ω = ‖q‖*(‖q‖^2-t^2-d^2) := by
    have hh : d^2 = ‖q‖^2-2*t*q.re+t^2 := by
      unfold d
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    unfold ω
    rw [hh]
    field_simp
    ring
  have hg := geometric ht ht' (norm_nonneg q) hq hd h₂ hw h₃
  have hw' := weighted ht hq hw hd h₁ hg hk (B := b t y) (U := u t y)
    (V := v t y) rfl rfl rfl hv hc hc'
  have h₄ : A*ω = q.re-t := by
    unfold ω
    rw [← mul_div_assoc, ← mul_assoc, ← he]
    exact mul_div_cancel_left₀ _ hd.ne'
  have h₅ : A*‖q‖ = d := he.symm
  refine (shifted _ _ hk).trans (exp_le_exp.mpr ?_)
  simp only [Complex.sub_re,Complex.ofReal_re]
  have h₆ := mul_le_mul_of_nonneg_left hw' ha
  rw [mul_sub,← mul_assoc,h₅,mul_div_cancel₀ _ hd.ne'] at h₆
  rw [mul_left_comm A (_ / _) (‖q‖+ω), mul_add A ‖q‖ ω, h₅, h₄, mul_sub A,
    mul_left_comm A C, mul_add A 1 ω, h₄] at h₆
  change log (1 + k t y*d) - k t y/(1+k t y*d)^2*(d+(q.re-t)) ≤ _
  linarith only [h₆]

theorem penalty (q : ℂ) (ht : 0 < t) (ht' : t ≤ 1/2) (hq : ‖q‖ ≤ 1)
    (ha : 0 ≤ A) (he : ‖q-(t:ℂ)‖ = A*‖q‖) (hy : 0 ≤ y) (hy' : 0 < 1-t*y)
    (hv : v t y ≤ 2*u t y)
    (hc : C ≤ 2*b t y-k t y) (hc' : C ≤ u t y-v t y) :
    ‖1 - (y:ℂ)*q‖ ≤ exp (log (1-t*y) + A*(b t y-C)-C*(q.re-t)) := by
  have hk : 0 ≤ k t y := div_nonneg hy hy'.le
  have hf : 1-(y:ℂ)*q = ((1-t*y:ℝ):ℂ)*(1-(k t y:ℂ)*(q-(t:ℂ))) := by
    have heq : ((1-t*y:ℝ):ℂ)*(k t y:ℂ) = (y:ℂ) := by
      rw [← Complex.ofReal_mul, k, mul_div_cancel₀ _ hy'.ne']
    rw [mul_sub, mul_one, ← mul_assoc, heq]
    push_cast
    ring
  rw [hf, norm_mul, Complex.norm_of_nonneg hy'.le, add_sub_assoc, exp_add, exp_log hy']
  exact mul_le_mul_of_nonneg_left (shifted_penalty q ht ht' hq ha he hk hv hc hc') hy'.le

end Log
end
end Borcea.Exterior


namespace Borcea.Exterior
open Real

variable {m : ℕ} (r : Residual m) {y : ℝ}

theorem crude (hy : 0 ≤ y) (hy' : y ≤ r.a) :
    ‖endpointF9 r.a r.w y‖ ≤ exp (-((m:ℝ)/r.a) *
      ((r.a*(primitiveMean r.a r.w).re)*y*(1-(1/r.a)*y)/(1+y))) := by
  have hp := r.pos
  refine (radial_second r.positive_degree hp r.closed r.sum_norm hy hy').trans_eq ?_
  congr 1
  field_simp

private theorem shifted_norm (j : Fin m) :
    ‖reciprocal8 r.a r.w j - ((1/r.a:ℝ):ℂ)‖ =
      (1/r.a * ‖r.w j‖)*‖reciprocal8 r.a r.w j‖ := by
  have ht : 0 ≤ 1/r.a := one_div_nonneg.mpr r.pos.le
  have he : ((1/r.a:ℝ):ℂ)*(r.a:ℂ) = 1 := by
    rw [← Complex.ofReal_mul,one_div_mul_cancel r.pos.ne', Complex.ofReal_one]
  rw [norm_sub_rev, show ((1/r.a:ℝ):ℂ) - reciprocal8 r.a r.w j =
    ((1/r.a:ℝ):ℂ)*(1-(r.a:ℂ)*reciprocal8 r.a r.w j) by
      rw [mul_sub,mul_one,← mul_assoc,he,one_mul]]
  rw [norm_mul,Complex.norm_of_nonneg ht,primitive_far_factor r.closed,mul_assoc]

theorem mylog (ha : 2 ≤ r.a) (hy : 0 ≤ y) (hy' : y < r.a)
    (hv : v (1/r.a) y ≤ 2*u (1/r.a) y) :
    ‖endpointF9 r.a r.w y‖ ≤ Real.exp (-((m:ℝ)/r.a) *
      lower (1/r.a) (r.a*(primitiveMean r.a r.w).re) y) := by
  have hp := r.pos
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
  let t := 1/r.a
  let C := min (2*b t y-k t y) (u t y-v t y)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ha
  have ht1 : 0 < 1-t*y := by
    rw [show t*y=y/r.a by unfold t;ring]
    exact sub_pos.mpr ((div_lt_one hp).mpr hy')
  have hh : 0 ≤ k t y := div_nonneg hy ht1.le
  have hb : C ≤ b t y := by
    have h : b t y ≤ k t y := by
      rw [b,div_le_iff₀ (by positivity)]
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + k t y*(1+t) by positivity)]
    exact le_trans (min_le_left _ _) (by linarith)
  have hf (j : Fin m) :
      ‖1-(y:ℂ)*reciprocal8 r.a r.w j‖ ≤
      exp (log (1-t*y)+(t*(b t y-C))*‖r.w j‖-C*((reciprocal8 r.a r.w j).re-t)) := by
    rw [mul_right_comm t]
    exact Log.penalty _ ht ht' (primitive_reciprocal_le r.closed j)
      (by positivity) (shifted_norm r j) hy ht1 hv (min_le_left _ _) (min_le_right _ _)
  rw [endpointF9,norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hf j)).trans ?_
  rw [← Real.exp_sum,Real.exp_le_exp,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  have he : (∑ j, (reciprocal8 r.a r.w j).re) =
      (primitiveMean r.a r.w).re*(m:ℝ) := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum, div_mul_cancel₀ _ hm]
  rw [he]
  refine (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left r.sum_norm
    (mul_nonneg ht.le (sub_nonneg.mpr hb)))) le_rfl).trans_eq ?_
  unfold C t lower base
  field_simp
  ring

end Borcea.Exterior
