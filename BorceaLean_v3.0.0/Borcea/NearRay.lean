import Borcea.Coverage
import Borcea.Radial
import Borcea.Kernel

/-!
# Exponential majorants on a short segment

This treats the two unbounded regions in §9 that use the origin
as the translated endpoint, k=0 and b=1. The remaining branch
uses a different endpoint and a Gaussian estimate.
-/
open Real MeasureTheory Set
namespace Borcea.Residual
noncomputable section
variable {m : ℕ} (r : Residual m)

theorem origin_product :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval 0‖ ≤
      r.a * exp (1-r.a) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have hs : r.a + ∑ i, ‖r.y i‖ = (m:ℝ)+1 := by
    simpa only [totalBudget,otherBudget,sub_zero,Complex.norm_of_nonneg r.pos.le] using r.budget
  have hh : (∑ i, ‖r.y i‖)/(m:ℝ) ≤ exp ((1-r.a)/m) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_add_one hm.ne', div_le_div_iff_of_pos_right hm]
    linarith
  have he := (amgm_fin_pow r.positive_degree (fun i => ‖r.y i‖) (fun i => norm_nonneg _)).trans
    (pow_le_pow_left₀ (by positivity) hh m)
  rw [← exp_nat_mul, mul_div_cancel₀ _ hm.ne'] at he
  refine (mul_le_of_le_one_left (norm_nonneg _) (primitive_product_le r.closed)).trans ?_
  simp only [target_eval_product9,zero_sub,norm_mul,norm_neg,norm_prod,Complex.norm_of_nonneg r.pos.le]
  exact mul_le_mul_of_nonneg_left he r.pos.le

private theorem origin_exp {a : ℝ} (hu : a ≤ 9/25) :
    9/10*(a*exp (1-a)) ≤ 71/100 := by
  have h : a ≤ 9/25 * exp (a-9/25) := by
    linarith only [hu,add_one_le_exp (a-9/25)]
  have he : exp (16/25) ≤ (1/(1-8/25))^2 := by
    rw [show (16:ℝ)/25=8/25+8/25 by norm_num,exp_add,← sq]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)) _
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (1-a)).le
  rw [mul_assoc, ← exp_add, show a-9/25+(1-a)=16/25 by ring] at hh
  linarith only [hh,he]

theorem origin_remainder (ha : r.a ≤ 9/25) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10) :
    ‖partsD r.a r.w 0 0‖ * (endpointPi9 r.a r.w *
      ‖(targetPolynomial (r.a:ℂ) r.y).eval 0‖ / ((m:ℝ)+1)) ≤ 71/100 := by
  have hd := partsD_bound r.positive_degree r.closed (h := 0) le_rfl zero_lt_one
    (t := 0) le_rfl (by norm_num)
  simp only [zero_mul,sub_zero,zero_div,add_zero,one_mul,zero_add] at hd
  have hb : ‖partsD r.a r.w 0 0‖ ≤ ((m:ℝ)+1)*(9/10) :=
    hd.trans (mul_le_mul (by linarith) hu (norm_nonneg _) (by positivity))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hn : 0 ≤ endpointPi9 r.a r.w := Finset.prod_nonneg (fun j _ => norm_nonneg _)
  have h := mul_le_mul hb r.origin_product (by positivity) (by positivity)
  refine h.trans ?_
  rw [mul_assoc, mul_comm (71/100:ℝ)]
  exact mul_le_mul_of_nonneg_left (origin_exp ha) (by positivity)

private theorem integral_decay {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (∫ x in (0:ℝ)..a, x * exp (-c*x)) ≤ 1/c^2 := by
  let g (x : ℝ) := -(1+c*x)*exp (-c*x)/c^2
  have hd (x : ℝ) : HasDerivAt g (x*exp (-c*x)) x := by
    have h := ((((hasDerivAt_id' x).const_mul c).const_add 1).neg.mul
      ((hasDerivAt_id' x).const_mul (-c)).exp).div_const (c^2)
    unfold g
    convert h using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hh : Continuous (fun x : ℝ => x*exp (-c*x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hh.intervalIntegrable _ _)]
  have hg : g a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le) (sq_nonneg _)
  have he : g 0 = -(1/c^2) := by simp [g,neg_div]
  rw [he]
  linarith

private theorem decay_six : exp (-6) ≤ 1/100 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem decay_large {s : ℝ} (hs : 256 ≤ s) : s*exp (-s/20) ≤ 1/20 := by
  have he : (2:ℝ)^12 ≤ exp 12 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (add_one_le_exp 1) 12
    rw [← exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul he (add_one_le_exp (s/20-12)) (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith

theorem ray_kernel (ha : r.a ≤ 9/25) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ r.a) :
    partsK r.a r.w 0 0 x ≤ 8/5*(m:ℝ) := by
  have h := partsK_zero r.positive_degree r.closed hx (by linarith) le_rfl zero_lt_one
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one] at h
  have hq : 1+x*(primitiveMean r.a r.w).re ≤ 8/5*(1-x^2) := by
    have he := mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm (primitiveMean r.a r.w)).trans hu) hx
    nlinarith
  refine h.trans ((div_le_iff₀ (by nlinarith : 0 < 1-x^2)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) m)]

private theorem ray_integral {a c e M : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (he : 0 ≤ e) (hm : 0 ≤ M) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 a, f x ≤ M * (x*exp (-c*x)+a*e)) :
    (∫ x in (0:ℝ)..a, f x) ≤ M*(1/c^2 + a^2*e) := by
  by_cases hi : IntervalIntegrable f volume 0 a
  · have hd : Continuous (fun x : ℝ => x*exp (-c*x)) := by fun_prop
    have hu := intervalIntegral.integral_mono_on ha hi
      ((continuous_const.mul (hd.add continuous_const)).intervalIntegrable _ _) hf
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hd.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc a, ← sq] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add (integral_decay ha hc) le_rfl) hm)
  · rw [intervalIntegral.integral_undef hi]
    positivity

theorem ray_comparison (ha : r.a ≤ 9/25) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    {c e : ℝ} (hc : 0 < c) (hc' : 9*(m:ℝ) ≤ c^2)
    (he : 0 ≤ e) (he' : (m:ℝ)*r.a^2*e ≤ 1/20)
    (hb : ‖endpointF9 r.a r.w r.a‖ ≤ exp (-6))
    (hf : ∀ x ∈ Icc 0 r.a, ‖endpointF9 r.a r.w x‖ ≤ exp (-c*x)+e) :
    r.IntegralEstimate := by
  have h₀ := r.pos
  have hi : (∫ x in (0:ℝ)..r.a, |x-0| * partsK r.a r.w 0 0 x*‖endpointF9 r.a r.w x‖)
      ≤ 8/5*(m:ℝ)*(1/c^2 + r.a^2*e) := by
    apply ray_integral h₀.le hc he (by positivity)
    intro x hx
    rw [sub_zero,abs_of_nonneg hx.1]
    have hk := r.ray_kernel ha hu hx.1 hx.2
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hk hx.1)
      (hf x hx) (norm_nonneg _) (mul_nonneg hx.1 (by positivity))
    exact hm.trans (by
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.2 he)
        (by positivity : (0:ℝ) ≤ 8/5*m)])
  have hh : (m:ℝ)*(1/c^2) ≤ 1/9 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hc']
  refine ⟨0,r.a,0,0,h₀.le,by linarith,le_rfl,zero_lt_one,by norm_num,by simp,?_⟩
  rw [zero_mul,sub_zero,one_mul,sub_zero,intervalIntegral.integral_same,zero_add,Complex.ofReal_zero]
  linarith only [r.origin_remainder ha hu, hb, decay_six,hi,hh,he']

/-- Excludes all u ≥ 2 when the squared scale is greater than four. -/
theorem near_ray (ha : r.a ≤ 9/25) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hs : 4 < (m:ℝ)*r.a^2) (hl : 2*r.a ≤ (primitiveMean r.a r.w).re) :
    r.IntegralEstimate := by
  let c := 3/2*(m:ℝ)*r.a
  have hp := r.pos
  have hm := r.positive_degree
  have hh (x : ℝ) (hx : x ∈ Icc 0 r.a) :
      ‖endpointF9 r.a r.w x‖ ≤ exp (-c*x) := by
    refine (radial_first hm r.closed hx.1).trans (exp_le_exp.mpr ?_)
    unfold c
    have hr : 3/2*r.a*x ≤ (primitiveMean r.a r.w).re*x - x^2/2 := by
      nlinarith [hx.1,hx.2]
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) m)]
  refine r.ray_comparison ha hu (c := c) (e := 0) (by unfold c; positivity)
    ?_ le_rfl (by norm_num) ?_ ?_
  · unfold c
    linarith only [mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α := ℝ) m)]
  · exact (hh _ ⟨hp.le,le_rfl⟩).trans (exp_le_exp.mpr (by unfold c; linarith only [hs]))
  · simpa only [add_zero] using hh

/-- Excludes u ≥ .55 when the squared scale is at least 256. -/
theorem near_ray_large (ha : r.a ≤ 9/25) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hs : 256 ≤ (m:ℝ)*r.a^2) (hl : 55/100*r.a ≤ (primitiveMean r.a r.w).re) :
    r.IntegralEstimate := by
  let c := 3/10*(m:ℝ)*r.a
  have hp := r.pos
  have hm := r.positive_degree
  have hh (x : ℝ) (h₁ : r.a/2 ≤ x) (h₂ : x ≤ r.a) :
      ‖endpointF9 r.a r.w x‖ ≤ exp (-((m:ℝ)*r.a^2)/20) := by
    refine (radial_first hm r.closed (by linarith)).trans (exp_le_exp.mpr ?_)
    have hb : r.a^2/20 ≤ (primitiveMean r.a r.w).re*x - x^2/2 := by
      nlinarith [mul_nonneg (show 0 ≤ x-r.a/2 by linarith) (sub_nonneg.mpr h₂)]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) m)]
  refine r.ray_comparison ha hu (c := c) (by unfold c; positivity)
    ?_ (exp_pos _).le (decay_large hs) ?_ ?_
  · unfold c
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α:=ℝ) m]
  · exact (hh r.a (by linarith) le_rfl).trans (exp_le_exp.mpr (by linarith only [hs]))
  · intro x hx
    rcases le_total (r.a/2) x with h|h
    · exact (hh x h hx.2).trans (le_add_of_nonneg_left (exp_pos _).le)
    refine (radial_first hm r.closed hx.1).trans
      ((exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le))
    unfold c
    have hr : 3/10*r.a*x ≤ (primitiveMean r.a r.w).re*x - x^2/2 := by nlinarith [hx.1]
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) m)]

end
end Borcea.Residual
