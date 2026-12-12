import Borcea.SevenSampleCode
import Borcea.SevenRegion
import Borcea.CentralKernelRound
import Borcea.Quadrature

/-! # Moving the projected integral to its true upper endpoint

The first bound uses modulus at most one throughout. For the second,
transport a sampled upper bound on the modulus to the fixed left
endpoint using the first derivative, then integrate the tangent bound.
-/
namespace Borcea.Seven.Region
open Borcea.Central Borcea.Central.Box Set MeasureTheory
noncomputable section

private theorem gap (s x : ℕ) :
    |val s-val x| = val ((s-x)+(x-s)) := by
  rcases le_total s x with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,abs_of_nonpos
      (sub_nonpos.mpr (show val s ≤ val x by unfold val;gcongr)),neg_sub]
    unfold val
    rw [Nat.cast_sub h,sub_div]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,abs_of_nonneg
      (sub_nonneg.mpr (show val x ≤ val s by unfold val;gcongr))]
    unfold val
    rw [Nat.cast_sub h,sub_div]

private theorem correction (m t h : ℕ) :
    val t * val h + m*(val t)^2/2 ≤ val ((2*t*h + m*t^2)/(2*S)+1) := by
  refine le_trans ?_ (vquo _ _ (by decide : 0 < 2*S))
  unfold val S
  push_cast
  exact le_of_eq (by ring)

variable {m : ℕ} {d : Region} {r : Residual m}

private def first (d : Region) (r : Residual m) (x : ℝ) :=
  (Complex.exp ((d.angle r:ℂ)*Complex.I)*iteratedDeriv 1 (endpointF9 r.a r.w) x).re

private theorem proj_derivative (d : Region) (r : Residual m) (x : ℝ) :
    HasDerivAt (d.proj r) (first d r x) x := by
  simpa only [iteratedDeriv_zero] using primitive_projection_deriv r.a r.w
    (Complex.exp ((d.angle r:ℂ)*Complex.I)) 0 x

private theorem first_bound (d : Region) (r : Residual m) (x : ℝ) (hx : x ∈ Icc 0 r.a) :
    ‖first d r x‖ ≤ (m:ℝ) := by
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Nat.descFactorial_one] using
    primitive_derivative_bound r.pos r.closed r.sum_norm hx.1 hx.2
      (show 1 ≤ m from r.positive_degree)

private theorem proj_norm (d : Region) (r : Residual m) (x : ℝ) :
    |d.proj r x| ≤ ‖endpointF9 r.a r.w x‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem transfer {s : ℕ} (hs : val s ≤ r.a) (u : Node) (hx : val u.X ≤ r.a)
    (hu : ‖endpointF9 r.a r.w (val u.X)‖ ≤ val (u.M d)) :
    -val (u.M d + m*((s-u.X)+(u.X-s))) ≤ d.proj r (val s) := by
  have he := (convex_Icc (0:ℝ) r.a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (proj_derivative d r x).hasDerivWithinAt) (first_bound d r)
    (show val u.X ∈ Icc 0 r.a from ⟨vnonneg _,hx⟩)
    (show val s ∈ Icc 0 r.a from ⟨vnonneg _,hs⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,gap] at he
  have h₁ := (abs_le.mp ((proj_norm d r _).trans hu)).1
  rw [vadd, show val (m*((s-u.X)+(u.X-s))) = m*val ((s-u.X)+(u.X-s)) by
    unfold val; rw [Nat.cast_mul,mul_div_assoc]]
  linarith only [(abs_le.mp he).1,h₁]

theorem move (hd : d.Fits r) {s : ℕ} {b : ℝ} (hs : val s ≤ b) (hb : b ≤ r.a)
    (ht : b ≤ val s+val (d.b-d.a)) (u : Node) (hx : val u.X ≤ r.a)
    (hu : ‖endpointF9 r.a r.w (val u.X)‖ ≤ val (u.M d)) :
    -val (d.loss s u) ≤ ∫ x in (val s)..b, d.proj r x := by
  let t := d.b-d.a
  let h := u.M d + m*((s-u.X)+(u.X-s))
  have h₀ := vnonneg s
  rw [loss,hd.M,vmin,neg_le]
  apply le_min <;> rw [← neg_le]
  · have hc : Continuous (d.proj r) := continuous_iff_continuousAt.mpr fun x =>
      (proj_derivative d r x).continuousAt
    have hf (x : ℝ) (hx : x ∈ Icc (val s) b) : -1 ≤ d.proj r x :=
      (abs_le.mp ((proj_norm d r x).trans (primitive_segment_norm r.positive_degree r.pos
        r.closed r.sum_norm (h₀.trans hx.1) (hx.2.trans hb)))).1
    have h₁ := intervalIntegral.integral_mono_on (μ := volume)
      hs intervalIntegrable_const (hc.intervalIntegrable _ _) hf
    rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
    linarith only [h₁,ht]
  · have hf (x : ℝ) (hx : x ∈ Icc (val s) (val s+(b-val s))) : -(m:ℝ) ≤ first d r x := by
      have he := first_bound d r x ⟨h₀.trans hx.1,hx.2.trans (by linarith only [hb])⟩
      rw [Real.norm_eq_abs] at he
      exact (abs_le.mp he).1
    have h₂ := quadrature_tail (val s) (sub_nonneg.mpr hs)
      (show b-val s ≤ val t by unfold t;linarith only [ht]) (Nat.cast_nonneg m)
      (proj_derivative d r) (transfer (hs.trans hb) u hx hu) hf
    rw [add_sub_cancel] at h₂
    refine le_trans (le_min (neg_nonpos.mpr (vnonneg _)) ?_) h₂
    change -val ((2*t*h+m*t^2)/(2*S)+1) ≤ val t*(-val h)-(m:ℝ)*val t^2/2
    linarith only [correction m t h]

end
end Borcea.Seven.Region
